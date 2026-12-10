@echo off
where pythonw.exe >nul 2>nul
if %errorlevel%==0 (
  start "" pythonw.exe "%~dp0reader_desktop.py"
) else (
  start "" python.exe "%~dp0reader_desktop.py"
)
