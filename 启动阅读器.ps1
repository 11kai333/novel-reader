$ErrorActionPreference = 'Stop'
$root = Split-Path -Parent $MyInvocation.MyCommand.Path
$python = Get-Command pythonw.exe -ErrorAction SilentlyContinue
if (-not $python) { $python = Get-Command python.exe -ErrorAction Stop }
Start-Process -FilePath $python.Source -ArgumentList @((Join-Path $root 'reader_desktop.py')) -WorkingDirectory $root -WindowStyle Hidden
