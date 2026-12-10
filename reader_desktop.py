from __future__ import annotations

import ctypes
import json
import os
import re
import time
import tkinter as tk
from pathlib import Path
from tkinter import filedialog, messagebox
from tkinter import font as tkfont


APP_NAME = "山海 · 小说阅读器"
BOOK_PATH = Path(__file__).resolve().parent / "蛊真人.txt"
STATE_PATH = Path(os.environ.get("APPDATA", str(Path.home()))) / "ShanhaiReader" / "state.json"
MENU = ["目录", "夜间", "选择小说", "添加小说", "设置", "全屏"]
CHAPTER_RE = re.compile(r"^\s*第[〇零一二三四五六七八九十百千万亿\d]+[章节回卷话].*$")


def decode_text(data: bytes) -> str:
    for encoding in ("utf-8-sig", "gb18030", "big5"):
        try:
            return data.decode(encoding)
        except UnicodeDecodeError:
            pass
    return data.decode("gb18030", errors="replace")


def split_chapters(content: str):
    lines = content.lstrip("\ufeff").replace("\r", "").split("\n")
    heads = [(i, line.strip()) for i, line in enumerate(lines)
             if len(line.strip()) < 100 and CHAPTER_RE.match(line)]
    if not heads:
        return [("正文", "\n".join(lines).strip())]
    chapters = []
    if heads[0][0] > 0:
        intro = "\n".join(lines[:heads[0][0]]).strip()
        if intro:
            chapters.append(("前言", intro))
    for n, (line_no, title) in enumerate(heads):
        end = heads[n + 1][0] if n + 1 < len(heads) else len(lines)
        chapters.append((title, "\n".join(lines[line_no + 1:end]).strip()))
    return chapters


class EdgeScrollbar(tk.Canvas):
    """A narrow, low-contrast scrollbar that also works with Windows themes."""
    def __init__(self, parent, command, **kwargs):
        super().__init__(parent, width=12, highlightthickness=0, borderwidth=0, **kwargs)
        self.command = command
        self.first, self.last = 0.0, 1.0
        self.thumb_color = "#ddd9d0"
        self.drag_offset = None
        self.bind("<Configure>", lambda _e: self.draw())
        self.bind("<Button-1>", self.press)
        self.bind("<B1-Motion>", self.drag)
        self.bind("<ButtonRelease-1>", lambda _e: setattr(self, "drag_offset", None))

    def set(self, first, last):
        self.first, self.last = float(first), float(last)
        self.draw()

    def draw(self):
        self.delete("all")
        height = max(1, self.winfo_height())
        self.thumb_height = min(height, max(24, (self.last - self.first) * height))
        self.thumb_top = self.first / max(.0001, 1 - (self.last - self.first)) * (height - self.thumb_height)
        if self.last - self.first < .999:
            self.create_rectangle(2, self.thumb_top, 10, self.thumb_top + self.thumb_height,
                                  fill=self.thumb_color, outline="")

    def press(self, event):
        self.draw()
        if self.thumb_top <= event.y <= self.thumb_top + self.thumb_height:
            self.drag_offset = event.y - self.thumb_top
        else:
            self.drag_offset = self.thumb_height / 2
            self.drag(event)

    def drag(self, event):
        if self.drag_offset is None:
            return
        travel = max(1, self.winfo_height() - self.thumb_height)
        fraction = max(0, min(1, (event.y - self.drag_offset) / travel))
        self.command("moveto", fraction * (1 - (self.last - self.first)))


class XInputGamepad(ctypes.Structure):
    _fields_ = [("buttons", ctypes.c_ushort), ("left_trigger", ctypes.c_ubyte),
                ("right_trigger", ctypes.c_ubyte), ("lx", ctypes.c_short),
                ("ly", ctypes.c_short), ("rx", ctypes.c_short), ("ry", ctypes.c_short)]


class XInputState(ctypes.Structure):
    _fields_ = [("packet", ctypes.c_ulong), ("gamepad", XInputGamepad)]


class XInput:
    """Read an Xbox-compatible controller through Windows' built-in XInput API."""

    def __init__(self):
        self.dll = None
        if os.name == "nt":
            for name in ("xinput1_4", "xinput1_3", "xinput9_1_0"):
                try:
                    self.dll = ctypes.WinDLL(name)
                    break
                except OSError:
                    continue
        if self.dll:
            self.get_state = self.dll.XInputGetState
            self.get_state.argtypes = [ctypes.c_ulong, ctypes.POINTER(XInputState)]
            self.get_state.restype = ctypes.c_ulong

    def poll(self):
        if not self.dll:
            return None
        state = XInputState()
        for user in range(4):
            if self.get_state(user, ctypes.byref(state)) == 0:
                g = state.gamepad
                return g.buttons, g.left_trigger >= 35, g.right_trigger >= 35, g.lx, g.ly
        return None


class Reader:
    def __init__(self, root):
        self.root = root
        self.root.title(APP_NAME)
        self.root.geometry("1120x820")
        self.root.minsize(760, 560)
        self.root.configure(bg="#f5f2eb")
        self.books = []
        self.book = None
        self.chapters = []
        self.chapter_index = 0
        self.page_history = []
        self.menu_index = 0
        self.menu_visible = False
        self.hover_menu = False
        self.hover_suppressed = False
        self.menu_leave_since = None
        self.panel_active = False
        self.panel_focus = False
        self.panel_controls = []
        self.control_index = 0
        self.listing = None
        self.stick_direction = None
        self.stick_next = 0
        self.fullscreen = False
        self.pointer_last_position = None
        self.pointer_last_move = time.monotonic()
        self.hidden_cursors = {}
        self.night = False
        self.font_size = 25
        self.colors = {}
        self.state = self.read_state()
        self.night = self.state.get("night", False)
        self.font_size = 25
        self.books = self.state.get("books", [])
        self.controller = XInput()
        self.previous_buttons = 0
        self.start_pressed_at = None
        self.start_close_fired = False
        self.previous_triggers = (False, False)
        self.save_job = None
        self.make_ui()
        self.apply_theme()
        self.bind_keys()
        active_path = self.state.get("active_path")
        startup_path = Path(active_path) if active_path and Path(active_path).is_file() else BOOK_PATH
        self.open_book(startup_path, remember=True)
        self.poll_controller()
        self.poll_top_hover()
        self.poll_pointer()
        self.root.protocol("WM_DELETE_WINDOW", self.on_close)

    def read_state(self):
        try:
            return json.loads(STATE_PATH.read_text("utf-8"))
        except (OSError, ValueError):
            return {}

    def make_ui(self):
        self.root.grid_columnconfigure(1, weight=1)
        self.root.grid_rowconfigure(1, weight=1)
        # The entire menu is an overlay, hidden until START (or M).
        self.top = tk.Frame(self.root, padx=18, pady=10)
        self.sidebar = self.top
        self.brand = tk.Label(self.top, text="山海", font=("Microsoft YaHei UI", 14, "bold"))
        self.brand.pack(side="left", padx=(0, 20))
        self.menu_buttons = []
        for i, title in enumerate(MENU):
            b = tk.Button(self.top, text=title, relief="flat",
                          font=("Microsoft YaHei UI", 11), padx=14, pady=10,
                          command=lambda n=i: self.click_menu(n))
            b.pack(side="left", padx=3)
            self.menu_buttons.append(b)
        self.top_title = tk.Label(self.top, text="START 收起", font=("Microsoft YaHei UI", 9))
        self.top_title.pack(side="right", padx=8)
        self.panel = tk.Frame(self.root, padx=20, pady=15, relief="flat")
        # Metadata remains available without occupying the reading area.
        self.book_card = tk.Label(self.top)
        self.controller_label = tk.Label(self.top)
        self.content = tk.Frame(self.root, padx=44, pady=30)
        self.content.grid(row=0, column=0, rowspan=2, columnspan=2, sticky="nsew")
        self.content.grid_columnconfigure(0, weight=1)
        self.content.grid_rowconfigure(2, weight=1)
        self.book_label = tk.Label(self.content, text="本地书架", anchor="w",
                                   font=("Microsoft YaHei UI", 10))
        self.book_label.grid(row=0, column=0, sticky="ew", padx=20, pady=(5, 10))
        self.chapter_title = tk.Label(self.content, text="欢迎阅读", anchor="w",
                                      font=("Microsoft YaHei UI", 22))
        self.chapter_title.grid(row=1, column=0, sticky="ew", padx=20, pady=(0, 18))
        self.text_frame = tk.Frame(self.content)
        self.text_frame.grid(row=2, column=0, sticky="nsew", padx=20)
        self.text_frame.grid_columnconfigure(0, weight=1)
        self.text_frame.grid_rowconfigure(0, weight=1)
        self.text = tk.Text(self.text_frame, wrap="word", relief="flat", borderwidth=0,
                            padx=0, pady=8, font=("Microsoft YaHei UI", self.font_size),
                            spacing1=6, spacing2=12, spacing3=6, undo=False)
        self.text.place(x=0, y=0, relwidth=1, relheight=1)
        self.layout_job = None
        self.fitting_text = False
        self.fitted_view = None
        self.text_frame.bind("<Configure>", self.schedule_text_layout)
        self.scrollbar = EdgeScrollbar(self.root, command=self.text.yview)
        self.scrollbar.place(relx=1.0, y=0, relheight=1.0, anchor="ne")
        self.text.configure(yscrollcommand=self.on_scroll)
        self.progress = tk.Label(self.content, text="准备就绪", anchor="w",
                                 font=("Microsoft YaHei UI", 9))
        self.progress.grid(row=3, column=0, sticky="ew", padx=20, pady=(14, 0))
        self.text.bind("<MouseWheel>", self.queue_save)
        self.text.bind("<ButtonRelease-1>", self.queue_save)
        self.menu_panel("目录")

    def apply_theme(self):
        if self.night:
            c = {"bg": "#1b1d1a", "paper": "#222520", "ink": "#e0dbce", "muted": "#98988c",
                 "line": "#383c34", "soft": "#2d3129", "accent": "#c99c6b"}
        else:
            c = {"bg": "#f5f2eb", "paper": "#fbfaf6", "ink": "#292922", "muted": "#89877d",
                 "line": "#e7e2d7", "soft": "#eee8dc", "accent": "#a66e43"}
        self.colors = c
        self.root.configure(bg=c["bg"])
        for frame in (self.top, self.sidebar, self.content, self.text_frame, self.panel):
            frame.configure(bg=c["paper"] if frame in (self.top, self.sidebar) else c["bg"])
        for label in (self.brand, self.top_title, self.book_card,
                      self.book_label, self.chapter_title, self.progress, self.controller_label):
            label.configure(bg=c["paper"] if label in (self.brand, self.top_title,
                            self.book_card, self.controller_label) else c["bg"], fg=c["ink"])
        self.book_label.configure(fg=c["accent"])
        self.top_title.configure(fg=c["muted"])
        self.controller_label.configure(fg=c["muted"])
        self.text.configure(bg=c["bg"], fg=c["ink"], insertbackground=c["ink"],
                            selectbackground=c["accent"], font=("Microsoft YaHei UI", self.font_size))
        self.scrollbar.configure(bg=c["bg"])
        self.scrollbar.thumb_color = "#34382f" if self.night else "#ddd9d0"
        self.scrollbar.draw()
        self.book_card.configure(bg=c["soft"])
        for i, b in enumerate(self.menu_buttons):
            b.configure(bg=c["soft"] if i == self.menu_index else c["paper"], fg=c["ink"],
                        activebackground=c["soft"])
        self.root.after_idle(self.refresh_menu_panel)
        self.schedule_text_layout()

    def bind_keys(self):
        self.root.bind("<Next>", lambda _e: self.next_page())
        self.root.bind("<Prior>", lambda _e: self.prev_page())
        self.root.bind("<Right>", lambda _e: self.key_direction("right"))
        self.root.bind("<Left>", lambda _e: self.key_direction("left"))
        self.root.bind("<Escape>", self.escape)
        self.root.bind("<Up>", lambda _e: self.key_direction("up"))
        self.root.bind("<Down>", lambda _e: self.key_direction("down"))
        self.root.bind("<Return>", lambda _e: self.confirm_menu())
        self.root.bind("<m>", lambda _e: self.toggle_sidebar())
        self.root.bind("<F11>", lambda _e: self.toggle_fullscreen())
        self.root.bind("<Control-o>", lambda _e: self.add_book())
        self.root.bind("<Configure>", self.on_resize)
        self.root.bind("<ButtonRelease-1>", self.reading_click)
        # Override Text's built-in caret/scroll handling before its class bindings.
        for key, direction in (("Left", "left"), ("Right", "right"), ("Up", "up"), ("Down", "down")):
            self.text.bind(f"<{key}>", lambda _e, d=direction: self.key_direction(d))

    def schedule_text_layout(self, _event=None):
        if self.layout_job:
            self.root.after_cancel(self.layout_job)
        self.layout_job = self.root.after(25, self.fit_text_height)

    def fit_text_height(self):
        if self.fitting_text:
            return
        self.layout_job = None
        available = self.text_frame.winfo_height()
        if available < 60:
            return
        self.fitting_text = True
        try:
            linespace = tkfont.Font(font=self.text.cget("font")).metrics("linespace")
            # Equal spacing on paragraph and wrapped lines creates a uniform grid.
            # Each row occupies exactly the font height plus twelve pixels.
            self.text.configure(spacing1=6, spacing2=12, spacing3=6)
            self.row_height = linespace + 12
            self.rows_per_page = max(1, (available - 16) // self.row_height)
            page_height = self.rows_per_page * self.row_height + 16
            self.text.place_configure(y=(available - page_height) // 2,
                                      relheight=0, height=page_height)
            self.root.update_idletasks()
            start = self.text.index("@0,0 display linestart")
            self.text.yview(start)
            self.root.update_idletasks()
            self.fitted_view = self.text.yview()
            self.update_progress()
        finally:
            self.fitting_text = False

    def on_resize(self, event):
        if event.widget is self.root and hasattr(self, "text"):
            self.queue_save()

    def open_book(self, path, remember=False):
        path = Path(path)
        try:
            content = decode_text(path.read_bytes())
        except OSError as exc:
            if path == BOOK_PATH:
                self.text.configure(state="normal")
                self.text.insert("1.0", "请选择一个 TXT 文件，开始阅读。")
                self.text.configure(state="disabled")
                return
            messagebox.showerror("无法打开文件", str(exc), parent=self.root)
            return
        key = str(path.resolve()).lower()
        book = next((b for b in self.books if b.get("path", "").lower() == key), None)
        if book is None:
            book = {"path": key, "title": path.stem, "chapter": 0, "scroll": 0.0, "offset": 0}
            self.books.insert(0, book)
        book["path"] = key
        book["title"] = path.stem
        self.book = book
        self.chapters = split_chapters(content)
        self.chapter_index = min(book.get("chapter", 0), len(self.chapters) - 1)
        self.book_card.configure(text=f"{book['title']}\n{len(self.chapters):,} 个章节 · 进度自动保存")
        self.top_title.configure(text="START 收起")
        self.render_chapter(restore=remember)
        self.save_state()
        if remember:
            self.close_menu_panel()

    def render_chapter(self, restore=False):
        self.page_history = []
        if not self.chapters:
            return
        saved_scroll = float(self.book.get("scroll", 0)) if restore and self.book else 0
        saved_offset = max(0, int(self.book.get("offset", 0))) if restore and self.book else 0
        title, body = self.chapters[self.chapter_index]
        self.text.configure(state="normal")
        self.text.delete("1.0", "end")
        self.text.insert("1.0", body)
        self.content_end = self.text.index("end-1c")
        # Bottom runway lets the final paragraph align to the top without Tk
        # clamping the scroll position backwards. Never count it as book content.
        self.text.insert("end", "\n" * 120)
        self.text.configure(state="disabled")
        self.book_label.configure(text=self.book["title"] if self.book else "本地书架")
        self.chapter_title.configure(text=title)
        self.root.update_idletasks()
        self.fit_text_height()
        if restore and self.book:
            if saved_offset:
                self.text.yview(f"1.0 + {saved_offset} chars")
            else:
                self.text.yview_moveto(saved_scroll)
        else:
            self.text.yview_moveto(0)
        self.update_progress()
        self.refresh_menu_panel()

    def on_scroll(self, first, last):
        self.scrollbar.set(first, last)
        self.update_progress()
        self.queue_save()
        if not self.fitting_text and self.text.yview() != self.fitted_view:
            self.schedule_text_layout()

    def update_progress(self):
        if self.book and self.chapters:
            a, b = self.text.yview()
            total = (self.text.count("1.0", getattr(self, "content_end", "end-1c"), "displaylines") or (1,))[0]
            passed = (self.text.count("1.0", "@0,0", "displaylines") or (0,))[0]
            within = min(1.0, passed / max(1, total))
            pct = int((self.chapter_index + within) / len(self.chapters) * 100)
            self.progress.configure(text=f"第 {self.chapter_index + 1} / {len(self.chapters)} 章     ·     {pct}%")
            self.book["chapter"] = self.chapter_index
            self.book["scroll"] = a

    def queue_save(self, _event=None):
        if self.save_job:
            self.root.after_cancel(self.save_job)
        self.save_job = self.root.after(500, self.save_state)

    def save_state(self):
        self.save_job = None
        if self.book and self.chapters:
            self.book["chapter"] = self.chapter_index
            self.book["scroll"] = self.text.yview()[0]
            try:
                self.book["offset"] = max(0, int(self.text.count("1.0", "@0,0", "chars")[0]))
            except (tk.TclError, TypeError):
                pass
        self.state.update({"night": self.night, "font": self.font_size, "books": self.books,
                           "active_path": self.book.get("path") if self.book else None})
        try:
            STATE_PATH.parent.mkdir(parents=True, exist_ok=True)
            STATE_PATH.write_text(json.dumps(self.state, ensure_ascii=False, indent=2), "utf-8")
        except OSError:
            pass

    def next_page(self):
        if not self.chapters:
            return
        self.fit_text_height()
        tail = self.text.dlineinfo(f"{self.content_end} -1c")
        tail_visible = tail is not None and tail[1] >= 0 and tail[1] + max(
            tail[3], tkfont.Font(font=self.text.cget("font")).metrics("linespace")
        ) <= self.text.winfo_height() - 8
        if tail_visible:
            if self.chapter_index < len(self.chapters) - 1:
                self.chapter_index += 1
                self.render_chapter()
        else:
            start = self.text.index("@0,0 display linestart")
            last_line = self.text.index(f"@0,{self.text.winfo_height() - 9} display linestart")
            self.page_history.append(start)
            # Begin at the next display line: no repeated text and no skipped text.
            next_line = self.text.index(f"{last_line} +1 display lines display linestart")
            self.text.yview(next_line)
            self.fit_text_height()
        self.update_progress()
        self.save_state()

    def prev_page(self):
        if not self.chapters:
            return
        first, _last = self.text.yview()
        if first <= .001:
            if self.chapter_index > 0:
                self.chapter_index -= 1
                self.render_chapter()
                self.text.yview(f"{self.content_end} -1c")
                self.text.yview_scroll(-max(1, self.text.winfo_height() // tkfont.Font(font=self.text.cget("font")).metrics("linespace") - 2), "units")
                self.fit_text_height()
        else:
            if self.page_history:
                self.text.yview(self.page_history.pop())
            else:
                visible = max(1, (self.text.count("@0,0", f"@0,{self.text.winfo_height() - 9}", "displaylines") or (1,))[0])
                self.text.yview_scroll(-max(1, visible + 1), "units")
            self.fit_text_height()
        self.update_progress()
        self.save_state()

    def toggle_sidebar(self, show=None, hover=False):
        self.hover_menu = hover
        self.menu_visible = not self.menu_visible if show is None else bool(show)
        self.close_menu_panel()
        self.menu_leave_since = None
        if self.menu_visible:
            self.top.place(x=0, y=0, relwidth=1)
            self.top.lift()
            self.select_menu(self.menu_index)
        else:
            self.top.place_forget()
            self.text.focus_set()

    def escape(self, _event=None):
        if self.fullscreen:
            self.toggle_fullscreen()
        self.toggle_sidebar(False)
        return "break"

    def poll_top_hover(self):
        # Keep dropdowns open while the pointer is inside them so they remain usable.
        x = self.root.winfo_pointerx() - self.root.winfo_rootx()
        y = self.root.winfo_pointery() - self.root.winfo_rooty()
        inside = 0 <= x < self.root.winfo_width() and 0 <= y < self.root.winfo_height()
        top_zone = inside and y <= (self.top.winfo_height() if self.menu_visible else 14)
        in_panel = (inside and self.panel_active and self.panel.winfo_ismapped()
                    and self.panel.winfo_x() <= x < self.panel.winfo_x() + self.panel.winfo_width()
                    and self.panel.winfo_y() <= y < self.panel.winfo_y() + self.panel.winfo_height())
        if not top_zone:
            self.hover_suppressed = False
        if top_zone and not self.menu_visible and not self.hover_suppressed:
            self.toggle_sidebar(True, hover=True)
        if top_zone or in_panel:
            self.menu_leave_since = None
        elif self.menu_visible and self.hover_menu:
            if self.menu_leave_since is None:
                self.menu_leave_since = time.monotonic()
            elif time.monotonic() - self.menu_leave_since >= 0.25:
                self.toggle_sidebar(False)
        self.root.after(100, self.poll_top_hover)

    def close_menu_panel(self):
        """Close dropdown content only; never change the top menu's visibility."""
        self.panel_active = False
        self.panel_focus = False
        self.panel.place_forget()
        self.clear_panel()

    def click_menu(self, index):
        self.hover_menu = True
        self.menu_leave_since = None
        if self.panel_active and self.menu_index == index:
            self.close_menu_panel()
            return
        self.select_menu(index)
        self.activate_menu()

    def select_menu(self, index):
        self.menu_index = index % len(MENU)
        self.close_menu_panel()
        for i, button in enumerate(self.menu_buttons):
            button.configure(bg=self.colors.get("soft", "#eee8dc") if i == self.menu_index
                             else self.colors.get("paper", "#fbfaf6"))

    def toggle_fullscreen(self):
        self.fullscreen = not self.fullscreen
        self.root.attributes("-fullscreen", self.fullscreen)
        self.pointer_last_move = time.monotonic()
        self.restore_pointer()
        self.menu_buttons[MENU.index("全屏")].configure(text="退出全屏" if self.fullscreen else "全屏")

    def restore_pointer(self):
        for widget, cursor in self.hidden_cursors.items():
            try:
                widget.configure(cursor=cursor)
            except tk.TclError:
                pass
        self.hidden_cursors.clear()

    def hide_pointer(self):
        def visit(widget):
            self.hidden_cursors[widget] = widget.cget("cursor")
            widget.configure(cursor="none")
            for child in widget.winfo_children():
                visit(child)
        if not self.hidden_cursors:
            visit(self.root)

    def poll_pointer(self):
        position = (self.root.winfo_pointerx(), self.root.winfo_pointery())
        if position != self.pointer_last_position:
            self.pointer_last_position = position
            self.pointer_last_move = time.monotonic()
            self.restore_pointer()
        inside = (self.root.winfo_rootx() <= position[0] < self.root.winfo_rootx() + self.root.winfo_width()
                  and self.root.winfo_rooty() <= position[1] < self.root.winfo_rooty() + self.root.winfo_height())
        if self.fullscreen and inside and time.monotonic() - self.pointer_last_move >= 5:
            self.hide_pointer()
        elif not self.fullscreen or not inside:
            self.restore_pointer()
        self.root.after(100, self.poll_pointer)

    def reading_click(self, event):
        if not self.fullscreen:
            return
        # Menus and the scrollbar keep their own click behavior.
        widget = event.widget
        while widget is not self.root:
            if widget in (self.top, self.panel, self.scrollbar):
                return
            widget = getattr(widget, "master", self.root)
        x = event.x_root - self.root.winfo_rootx()
        width = self.root.winfo_width()
        if x < width * .25:
            self.prev_page()
        elif x >= width * .75:
            self.next_page()

    def key_direction(self, direction):
        if self.menu_visible:
            self.navigate(direction)
        elif direction == "right":
            self.next_page()
        elif direction == "left":
            self.prev_page()
        return "break"

    def navigate(self, direction):
        if not self.menu_visible:
            return
        if not self.panel_focus:
            if direction in ("left", "right"):
                self.select_menu(self.menu_index + (1 if direction == "right" else -1))
            elif direction == "down":
                if not self.panel_active:
                    self.activate_menu()
                if self.panel_active:
                    self.panel_focus = True
                    self.highlight_control()
            return
        if self.listing is not None:
            selected = self.listing.curselection()
            index = selected[0] if selected else 0
            if direction == "up" and index == 0:
                self.panel_focus = False
                return
            delta = {"up": -1, "down": 1, "left": -10, "right": 10}[direction]
            index = max(0, min(self.listing.size() - 1, index + delta))
            self.listing.selection_clear(0, "end")
            self.listing.selection_set(index)
            self.listing.see(index)
        elif self.panel_controls:
            if direction == "up":
                if self.control_index == 0:
                    self.panel_focus = False
                else:
                    self.control_index -= 1
                    self.highlight_control()
            elif direction == "down":
                self.control_index = min(len(self.panel_controls) - 1, self.control_index + 1)
                self.panel_focus = True
                self.highlight_control()
            else:
                self.control_index = (self.control_index + (-1 if direction == "left" else 1)) % len(self.panel_controls)
                self.highlight_control()
        elif direction == "up":
            self.panel_focus = False

    def highlight_control(self):
        for i, button in enumerate(self.panel_controls):
            button.configure(bg=self.colors["soft"] if i == self.control_index else self.colors["bg"])

    def confirm_menu(self):
        if not self.menu_visible:
            return
        if not self.panel_focus:
            if self.panel_active:
                self.close_menu_panel()
            else:
                self.activate_menu()
        elif self.listing is not None:
            selected = self.listing.curselection()
            if selected:
                self.jump_to(selected[0])
                self.toggle_sidebar(False)
        elif self.panel_controls:
            self.panel_controls[self.control_index].invoke()
        return "break"

    def clear_panel(self):
        self.listing = None
        self.panel_controls = []
        self.control_index = 0
        for child in self.panel.winfo_children():
            child.destroy()

    def menu_panel(self, name):
        self.clear_panel()
        c = self.colors or {"bg": "#f5f2eb", "ink": "#292922", "muted": "#89877d", "soft": "#eee8dc", "accent": "#a66e43"}
        if name == "目录":
            if not self.chapters:
                tk.Label(self.panel, text="先添加一本 TXT 小说。", anchor="w", bg=c["bg"], fg=c["muted"]).pack(fill="x", pady=8)
                return
            listing = tk.Listbox(self.panel, height=12, exportselection=False, relief="flat", borderwidth=0, activestyle="none",
                                 font=("Microsoft YaHei UI", 10), bg=c["bg"], fg=c["ink"],
                                 selectbackground=c["soft"], selectforeground=c["ink"])
            listing.pack(fill="both", expand=True)
            for title, _ in self.chapters:
                listing.insert("end", title)
            listing.selection_set(self.chapter_index)
            listing.see(self.chapter_index)
            self.listing = listing
            listing.bind("<Button-1>", lambda _e: setattr(self, "panel_focus", True))
            listing.bind("<Double-Button-1>", lambda _e: self.confirm_menu())
        elif name == "夜间":
            self.action_button("切换夜间 / 日间模式", self.toggle_night)
        elif name == "选择小说":
            for b in self.books:
                title = b.get("title", Path(b.get("path", "小说.txt")).stem)
                self.action_button("▤  " + title, lambda p=b.get("path"): self.open_book(p, remember=True))
            if not self.books:
                tk.Label(self.panel, text="书架还是空的。", bg=c["bg"], fg=c["muted"]).pack(anchor="w")
        elif name == "添加小说":
            self.action_button("＋  从电脑选择 TXT 文件", self.add_book)
            tk.Label(self.panel, text="TXT 文件仅在本机打开，阅读位置自动保存。", wraplength=280,
                     justify="left", bg=c["bg"], fg=c["muted"]).pack(anchor="w", pady=10)
        elif name == "设置":
            tk.Label(self.panel, text="操作提示", font=("Microsoft YaHei UI", 13, "bold"),
                     bg=c["bg"], fg=c["ink"]).pack(anchor="w", pady=(4, 12))
            tips = ("LT：上一页    RT：下一页\n"
                    "START：显示 / 收起顶部菜单\n"
                    "LB / RB：向左 / 向右选择菜单\n"
                    "左摇杆：上下左右选择    A：展开 / 收起 / 确认\n"
                    "向下进入章节列表，向上返回菜单；B 收起菜单\n"
                    "鼠标靠近顶部显示菜单，移开后隐藏\n"
                    "点击目录或设置：展开 / 收起面板\n"
                    "Esc：退出全屏    F11：切换全屏\n"
                    "键盘 ← / → 或 PageUp / PageDown：翻页\n"
                    "全屏：点击左侧四分之一上一页，右侧四分之一下页\n"
                    "全屏鼠标静止 5 秒隐藏，移动后显示\n"
                    "字体固定为 25，阅读位置自动保存")
            tk.Label(self.panel, text=tips, justify="left", anchor="nw",
                     font=("Microsoft YaHei UI", 10), wraplength=430,
                     bg=c["bg"], fg=c["muted"]).pack(fill="both", expand=True)

    def action_button(self, text, command):
        b = tk.Button(self.panel, text=text, anchor="w", relief="flat", padx=10, pady=9,
                      bg=self.colors.get("bg", "#f5f2eb"), fg=self.colors.get("ink", "#292922"),
                      activebackground=self.colors.get("soft", "#eee8dc"), command=command,
                      font=("Microsoft YaHei UI", 10), wraplength=280)
        b.pack(fill="x", pady=2)
        self.panel_controls.append(b)

    def refresh_menu_panel(self):
        if self.menu_visible and self.panel_active:
            self.menu_panel(MENU[self.menu_index])

    def jump_to(self, index):
        self.chapter_index = index
        self.book["chapter"] = index
        self.book["scroll"] = 0
        self.book["offset"] = 0
        self.render_chapter()
        self.save_state()

    def add_book(self):
        path = filedialog.askopenfilename(parent=self.root, title="选择 TXT 小说",
                                          filetypes=[("TXT 文本", "*.txt"), ("所有文件", "*.*")])
        if path:
            self.open_book(path, remember=False)

    def toggle_night(self):
        self.night = not self.night
        self.apply_theme()
        self.save_state()

    def activate_menu(self):
        name = MENU[self.menu_index]
        if name == "夜间":
            self.toggle_night()
        elif name == "全屏":
            self.toggle_fullscreen()
        elif name == "添加小说":
            self.add_book()
        else:
            self.menu_panel(name)
            self.panel_active = True
            self.panel_focus = False
            self.root.update_idletasks()
            self.panel.place(x=18, y=self.top.winfo_height(), width=480, height=340)
            self.panel.lift()
            self.highlight_control()

    def poll_controller(self):
        pad = self.controller.poll()
        if pad:
            buttons, left_trigger, right_trigger, lx, ly = pad
            # XInput masks: Start, Back, LB, RB, A, B.
            if self.menu_visible and buttons & 0x0100 and not self.previous_buttons & 0x0100:
                self.select_menu(self.menu_index - 1)
            if self.menu_visible and buttons & 0x0200 and not self.previous_buttons & 0x0200:
                self.select_menu(self.menu_index + 1)
            start_down = bool(buttons & 0x0010)
            now = time.monotonic()
            if start_down and not self.previous_buttons & 0x0010:
                self.start_pressed_at = now
                self.start_close_fired = False
            if start_down and self.start_pressed_at is not None and not self.start_close_fired and now - self.start_pressed_at >= 1.0:
                self.start_close_fired = True
                self.on_close()
                return
            if not start_down and self.previous_buttons & 0x0010:
                if not self.start_close_fired:
                    self.toggle_sidebar()
                self.start_pressed_at = None
            if buttons & 0x1000 and not self.previous_buttons & 0x1000:
                if self.menu_visible:
                    self.confirm_menu()
            if buttons & 0x2000 and not self.previous_buttons & 0x2000:
                self.toggle_sidebar(False)
            direction = None
            if max(abs(lx), abs(ly)) > 8000:
                direction = ("right" if lx > 0 else "left") if abs(lx) > abs(ly) else ("up" if ly > 0 else "down")
            now = time.monotonic()
            if direction and (direction != self.stick_direction or now >= self.stick_next):
                self.navigate(direction)
                self.stick_next = now + (0.20 if direction != self.stick_direction else 0.09)
            self.stick_direction = direction
            old_lt, old_rt = self.previous_triggers
            if left_trigger and not old_lt:
                self.hover_suppressed = True
                self.toggle_sidebar(False)
                self.prev_page()
            if right_trigger and not old_rt:
                self.hover_suppressed = True
                self.toggle_sidebar(False)
                self.next_page()
            self.previous_buttons = buttons
            self.previous_triggers = (left_trigger, right_trigger)
        else:
            self.stick_direction = None
            self.previous_buttons = 0
            self.previous_triggers = (False, False)
            self.start_pressed_at = None
        self.root.after(16, self.poll_controller)

    def on_close(self):
        self.save_state()
        self.root.destroy()


if __name__ == "__main__":
    window = tk.Tk()
    Reader(window)
    window.mainloop()

