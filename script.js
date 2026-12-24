/* ============================================================
   Fruit Catch Friends
   All art, animation and sound are made with code in this file.
   ============================================================ */
(function () {
  'use strict';

  var TAU = Math.PI * 2;
  var OUTLINE = '#4A2B22';
  var MAX_LEVEL = 8;
  var START_HEARTS = 3;
  var BOUNCE_DUR = 0.32;
  var COMBO_X2 = 4;
  var COMBO_X3 = 8;
  var WIND_LEVEL = 2;
  var SLOW_LEVEL = 3;
  var SLOW_DUR = 4.0;
  var SLOW_FACTOR = 0.5;
  var SLOW_EVERY_MIN = 18;
  var SLOW_EVERY_MAX = 28;
  var GOLD_LEVEL = 1;
  var GOLD_SPEED = 0.48;
  var GOLD_EVERY_MIN = 16;
  var GOLD_EVERY_MAX = 26;
  var SHIELD_LEVEL = 4;
  var SHIELD_EVERY_MIN = 26;
  var SHIELD_EVERY_MAX = 38;
  var DBL_LEVEL = 2;
  var DBL_DUR = 3.0;
  var DBL_EVERY_MIN = 20;
  var DBL_EVERY_MAX = 30;
  var BOMB_LEVEL = 3;
  var MISSION_BONUS = 30;

  function clamp(v, a, b) { return v < a ? a : (v > b ? b : v); }
  function lerp(a, b, t) { return a + (b - a) * t; }
  function rand(a, b) { return a + Math.random() * (b - a); }
  function pick(arr) { return arr[(Math.random() * arr.length) | 0]; }
  function $(id) { return document.getElementById(id); }

  /* ---------- Page elements ---------- */
  var canvas = $('game');
  var ctx = canvas.getContext('2d', { alpha: false });
  var bgCanvas = document.createElement('canvas');
  var bgCtx = bgCanvas.getContext('2d', { alpha: false });

  var startScreen = $('startScreen');
  var pauseScreen = $('pauseScreen');
  var overScreen = $('overScreen');
  var scorePill = $('scorePill');
  var scoreVal = $('scoreVal');
  var comboPill = $('comboPill');
  var comboVal = $('comboVal');
  var slowPill = $('slowPill');
  var slowVal = $('slowVal');
  var dblPill = $('dblPill');
  var dblVal = $('dblVal');
  var missionLine = $('missionLine');
  var missionText = $('missionText');
  var missionDone = $('missionDone');
  var startCombo = $('startCombo');
  var startComboVal = $('startComboVal');
  var inviteBtn = $('inviteBtn');
  var inviteMsg = $('inviteMsg');
  var heartsEl = $('hearts');
  var heartEls = Array.prototype.slice.call(document.querySelectorAll('#hearts .heart'));
  var pauseBtn = $('pauseBtn');
  var muteBtn = $('muteBtn');
  var cheerEl = $('cheer');
  var playBtn = $('playBtn');
  var resumeBtn = $('resumeBtn');
  var restartBtn = $('restartBtn');
  var playAgainBtn = $('playAgainBtn');
  var homeBtn = $('homeBtn');
  var startBest = $('startBest');
  var startBestVal = $('startBestVal');
  var finalScoreEl = $('finalScore');
  var bestScoreEl = $('bestScore');
  var newBestEl = $('newBest');
  var overMsgEl = $('overMsg');

  var START = 'start', PLAYING = 'playing', PAUSED = 'paused', DYING = 'dying', OVER = 'over';
  var state = START;

  var reduceMotion = false;
  try {
    reduceMotion = !!(window.matchMedia && window.matchMedia('(prefers-reduced-motion: reduce)').matches);
  } catch (e) { reduceMotion = false; }

  /* ---------- Safe storage (it may be blocked in private mode) ---------- */
  function storageGet(key) {
    try { return window.localStorage.getItem(key); } catch (e) { return null; }
  }
  function storageSet(key, value) {
    try { window.localStorage.setItem(key, value); } catch (e) { /* ignore */ }
  }
  var BEST_KEY = 'fruitCatchFriends.best';
  var COMBO_KEY = 'fruitCatchFriends.bestCombo';
  var MISSION_KEY = 'fruitCatchFriends.mission';
  var MUTE_KEY = 'fruitCatchFriends.muted';
  var muted = storageGet(MUTE_KEY) === '1';

  /* ---------- Game data ---------- */
  var game = {
    score: 0,
    best: 0,
    hearts: START_HEARTS,
    level: 0,
    itemsSpawned: 0,
    bootsInRow: 0,
    starPity: 0,
    spawnTimer: 0.5,
    dyingTimer: 0,
    shakeTime: 0,
    shakeDuration: 0.38,
    shakeMag: 0,
    newBest: false,
    lastCheer: '',
    combo: 0,
    windTimer: 9,
    windTime: 0,
    windDur: 2.0,
    windDir: 1,
    slowTime: 0,
    slowDur: SLOW_DUR,
    slowTimer: 12,
    dblTime: 0,
    dblDur: DBL_DUR,
    dblTimer: 14,
    shield: false,
    goldTimer: 12,
    shieldTimer: 16,
    bestCombo: 0,
    mStars: 0,
    mFruits: 0,
    mBoots: 0
  };
  (function () {
    var saved = parseInt(storageGet(BEST_KEY) || '0', 10);
    game.best = (isFinite(saved) && saved > 0) ? saved : 0;
    var savedCombo = parseInt(storageGet(COMBO_KEY) || '0', 10);
    game.bestCombo = (isFinite(savedCombo) && savedCombo > 0) ? savedCombo : 0;
  })();

  var animal = {
    x: 0, targetX: 0, vx: 0,
    bounce: 0, happy: 0, hurt: 0, blink: 0, blinkTimer: 2.4,
    dragging: false, pointerId: null
  };
  var keys = { left: false, right: false };

  var items = [];
  var particles = [];
  var floaters = [];
  var MAX_PARTICLES = reduceMotion ? 60 : 130;

  /* ---------- Layout values (updated when the window changes size) ---------- */
  var W = 1, H = 1, dpr = 1;
  var S = 1;            // bear and basket scale
  var itemScale = 1;    // fruit scale
  var horizon = 0;
  var yB = 0;           // bear's feet line
  var rimBaseY = 0;     // top of the basket rim, before bounce
  var halfW = 68;       // space the bear needs on each side
  var time = 0;         // game clock
  var cloudTime = 0;    // cloud drift clock, moves faster in a wind gust

  var FRUIT_KINDS = ['apple', 'orange', 'strawberry', 'pear', 'plum'];
  var FRUIT_COLORS = {
    apple: ['#F24B4B', '#FFA6A6'],
    orange: ['#FF9A1F', '#FFD08A'],
    strawberry: ['#FF4F6D', '#FFB0BF'],
    pear: ['#B9D94A', '#E6F49C'],
    plum: ['#8D63C9', '#CDB4EE']
  };
  var FRUIT_MSGS = ['Great job!', 'Yummy!', 'Nice catch!', 'Sweet!', 'High five!', 'Super!', 'Well done!', 'Fruit-tastic!', 'So good!'];
  var STAR_MSGS = ['Shooting star!', 'Wow! 50 points!', 'Super star!', 'Sparkle magic!'];
  var BOOT_MSGS = ['Oops! Muddy boot!', 'Yuck! A boot!', 'Silly boot!'];
  var LEVEL_MSGS = ['A little faster now!', 'Zoom! A little faster!', 'Great catching! Faster now!', 'Wow! You are quick!', 'Super speedy!', 'Amazing! Faster again!', 'You are a fruit hero!', 'Top speed! Amazing!'];
  var BOMB_MSGS = ['Ouch! A bomb!', 'Boom! Watch out for bombs!', 'Hot bomb! Oops!'];
  var GOLD_MSGS = ['Golden fruit!', 'Shiny gold!', 'Gold fruit! Bonus!'];
  var MISSION_MSGS = ['Mission complete!', 'Daily mission done!', 'You did your mission!'];

  /* ============================================================
     SOUND (made with the Web Audio API)
     ============================================================ */
  var audioCtx = null;
  var masterGain = null;
  var MASTER_VOLUME = 0.5;

  function ensureAudio() {
    if (muted) return null;
    var AC = window.AudioContext || window.webkitAudioContext;
    if (!AC) return null;
    if (!audioCtx) {
      try {
        audioCtx = new AC();
        masterGain = audioCtx.createGain();
        masterGain.gain.value = MASTER_VOLUME;
        masterGain.connect(audioCtx.destination);
      } catch (e) {
        audioCtx = null;
        masterGain = null;
        return null;
      }
    }
    if (audioCtx.state === 'suspended' && audioCtx.resume) {
      try { audioCtx.resume(); } catch (e) { /* ignore */ }
    }
    return audioCtx;
  }

  function tone(freq, when, dur, type, vol, endFreq) {
    if (muted) return;
    var c = ensureAudio();
    if (!c) return;
    try {
      var t0 = c.currentTime + Math.max(0, when || 0);
      var osc = c.createOscillator();
      var g = c.createGain();
      osc.type = type || 'sine';
      osc.frequency.setValueAtTime(freq, t0);
      if (endFreq) osc.frequency.exponentialRampToValueAtTime(Math.max(20, endFreq), t0 + dur);
      g.gain.setValueAtTime(0.0001, t0);
      g.gain.exponentialRampToValueAtTime(Math.max(0.0002, vol), t0 + Math.min(0.02, dur * 0.3));
      g.gain.exponentialRampToValueAtTime(0.0001, t0 + dur);
      osc.connect(g);
      g.connect(masterGain);
      osc.start(t0);
      osc.stop(t0 + dur + 0.03);
      osc.onended = function () {
        try { osc.disconnect(); g.disconnect(); } catch (e) { /* ignore */ }
      };
    } catch (e) { /* ignore */ }
  }

  function playClick() { tone(620, 0, 0.07, 'sine', 0.16, 820); }
  function playStart() {
    [523.25, 659.25, 783.99, 1046.5].forEach(function (f, i) { tone(f, i * 0.085, 0.2, 'triangle', 0.17); });
  }
  function playCatchSound(step) {
    var lift = Math.pow(1.045, clamp(step || 0, 0, 14));
    var bases = [523.25, 587.33, 659.25, 698.46];
    var base = bases[(Math.random() * bases.length) | 0] * lift;
    tone(base, 0, 0.11, 'triangle', 0.22, base * 1.5);
    tone(base * 1.5, 0.055, 0.14, 'sine', 0.15, base * 2);
  }
  function playPowerSound() {
    [659.25, 880, 1108.73].forEach(function (f, i) { tone(f, i * 0.06, 0.18, 'triangle', 0.17, f * 1.1); });
  }
  function playBoomSound() {
    tone(160, 0, 0.22, 'sawtooth', 0.18, 60);
    tone(90, 0.02, 0.28, 'sine', 0.28, 45);
  }
  function playStarSound() {
    [783.99, 987.77, 1174.66, 1567.98].forEach(function (f, i) { tone(f, i * 0.065, 0.24, 'triangle', 0.19); });
    tone(2093, 0.26, 0.2, 'sine', 0.09);
  }
  function playSlowSound() {
    [1046.5, 987.77, 783.99, 587.33].forEach(function (f, i) { tone(f, i * 0.075, 0.26, 'sine', 0.18, f * 0.8); });
    tone(392, 0.3, 0.34, 'triangle', 0.13, 300);
  }
  function playBootSound() {
    tone(190, 0, 0.16, 'sine', 0.3, 95);
    tone(120, 0.02, 0.2, 'triangle', 0.15, 70);
  }
  function playLevelUp(delay) {
    var d = delay || 0;
    [523.25, 659.25, 783.99, 1046.5].forEach(function (f, i) { tone(f, d + i * 0.075, 0.22, 'triangle', 0.17); });
  }
  function playGameOverSound() {
    [659.25, 587.33, 523.25, 440, 392].forEach(function (f, i) { tone(f, 0.1 + i * 0.14, 0.32, 'triangle', 0.16); });
    tone(523.25, 0.86, 0.5, 'sine', 0.11);
    tone(659.25, 0.86, 0.5, 'sine', 0.07);
  }
  function updateMuteUi() {
    muteBtn.classList.toggle('muted', muted);
    muteBtn.setAttribute('aria-pressed', muted ? 'true' : 'false');
    muteBtn.setAttribute('aria-label', muted ? 'Turn sound on' : 'Mute sound');
    muteBtn.title = muted ? 'Sound off' : 'Sound on';
  }
  function toggleMute() {
    muted = !muted;
    storageSet(MUTE_KEY, muted ? '1' : '0');
    if (audioCtx && masterGain) {
      try { masterGain.gain.setTargetAtTime(muted ? 0 : MASTER_VOLUME, audioCtx.currentTime, 0.015); } catch (e) { /* ignore */ }
    }
    updateMuteUi();
    if (!muted) {
      ensureAudio();
      playClick();
    }
  }

  /* ============================================================
     SMALL DRAWING HELPERS
     ============================================================ */
  function ell(g, x, y, rx, ry, fill, stroke, lw) {
    g.beginPath();
    g.ellipse(x, y, rx, ry, 0, 0, TAU);
    if (fill) { g.fillStyle = fill; g.fill(); }
    if (stroke) { g.strokeStyle = stroke; g.lineWidth = lw || 4; g.stroke(); }
  }
  function rrPath(g, x, y, w, h, r) {
    var rad = Math.min(r, w / 2, h / 2);
    g.moveTo(x + rad, y);
    g.lineTo(x + w - rad, y);
    g.arcTo(x + w, y, x + w, y + rad, rad);
    g.lineTo(x + w, y + h - rad);
    g.arcTo(x + w, y + h, x + w - rad, y + h, rad);
    g.lineTo(x + rad, y + h);
    g.arcTo(x, y + h, x, y + h - rad, rad);
    g.lineTo(x, y + rad);
    g.arcTo(x, y, x + rad, y, rad);
    g.closePath();
  }
  function drawFourPoint(g, x, y, r, color, rot) {
    if (r <= 0.05) return;
    g.save();
    g.translate(x, y);
    if (rot) g.rotate(rot);
    var q = r * 0.26;
    g.fillStyle = color;
    g.beginPath();
    g.moveTo(0, -r);
    g.quadraticCurveTo(q, -q, r, 0);
    g.quadraticCurveTo(q, q, 0, r);
    g.quadraticCurveTo(-q, q, -r, 0);
    g.quadraticCurveTo(-q, -q, 0, -r);
    g.closePath();
    g.fill();
    g.restore();
  }

  /* ============================================================
     SIZE AND LAYOUT
     ============================================================ */
  function computeLayout() {
    horizon = H * 0.58;
    S = clamp(Math.min(W / 470, H / 600), 0.6, 1.16);
    itemScale = clamp(Math.min(W, H) / 520, 0.8, 1.08);
    yB = H - 14 * S;
    rimBaseY = yB - 84 * S;
    halfW = Math.min(68 * S, W * 0.42);
  }

  function resize() {
    W = Math.max(1, window.innerWidth);
    H = Math.max(1, window.innerHeight);
    var d = Math.min(window.devicePixelRatio || 1, 2);
    var MAX_PIXELS = 2300000; // keep the canvas light for cheap phones
    if (W * H * d * d > MAX_PIXELS) d = Math.sqrt(MAX_PIXELS / (W * H));
    dpr = Math.max(0.4, d);
    canvas.width = Math.max(1, Math.round(W * dpr));
    canvas.height = Math.max(1, Math.round(H * dpr));
    canvas.style.width = W + 'px';
    canvas.style.height = H + 'px';
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);

    bgCanvas.width = canvas.width;
    bgCanvas.height = canvas.height;
    bgCtx.setTransform(dpr, 0, 0, dpr, 0, 0);

    computeLayout();
    buildBackground();

    if (state === START || state === OVER) {
      animal.x = W / 2;
      animal.targetX = W / 2;
    }
    animal.x = clamp(animal.x, halfW, Math.max(halfW, W - halfW));
    animal.targetX = clamp(animal.targetX, halfW, Math.max(halfW, W - halfW));
    for (var i = 0; i < items.length; i++) {
      items[i].x = clamp(items[i].x, items[i].r + 6, Math.max(items[i].r + 6, W - items[i].r - 6));
    }
  }

  /* ============================================================
     SKY BACKDROP (pre-rendered so the game stays fast)
     ============================================================ */
  function mulberry32(a) {
    return function () {
      a |= 0; a = (a + 0x6D2B79F5) | 0;
      var t = Math.imul(a ^ (a >>> 15), 1 | a);
      t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
  }

  function drawBgTree(b, x, y, h, trunk, leaf, leafLight) {
    b.fillStyle = trunk || '#8B5E3C';
    b.beginPath(); rrPath(b, x - h * 0.06, y - h * 0.42, h * 0.12, h * 0.48, h * 0.05); b.fill();
    b.fillStyle = leaf || '#4FB44E';
    b.beginPath();
    b.arc(x, y - h * 0.66, h * 0.26, 0, TAU);
    b.arc(x - h * 0.2, y - h * 0.5, h * 0.19, 0, TAU);
    b.arc(x + h * 0.2, y - h * 0.5, h * 0.19, 0, TAU);
    b.fill();
    b.fillStyle = leafLight || '#74D26A';
    b.beginPath(); b.arc(x - h * 0.06, y - h * 0.74, h * 0.11, 0, TAU); b.fill();
  }

  function drawBgBush(b, x, y, r, c1, c2) {
    b.fillStyle = c1;
    b.beginPath();
    b.arc(x - r * 0.8, y, r * 0.72, 0, TAU);
    b.arc(x, y - r * 0.35, r, 0, TAU);
    b.arc(x + r * 0.85, y - r * 0.05, r * 0.68, 0, TAU);
    b.fill();
    b.fillStyle = c2;
    b.beginPath(); b.arc(x - r * 0.12, y - r * 0.58, r * 0.33, 0, TAU); b.fill();
  }

  function drawBgFlower(b, x, y, size, petal) {
    var fx = x + size * 0.25, fy = y - size * 2.7;
    b.strokeStyle = '#3D9B3D'; b.lineWidth = Math.max(1.4, size * 0.22); b.lineCap = 'round';
    b.beginPath(); b.moveTo(x, y); b.lineTo(fx, fy); b.stroke();
    b.fillStyle = petal;
    for (var k = 0; k < 5; k++) {
      var a = -Math.PI / 2 + k * TAU / 5;
      b.beginPath(); b.arc(fx + Math.cos(a) * size, fy + Math.sin(a) * size, size * 0.86, 0, TAU); b.fill();
    }
    b.fillStyle = '#FFD23F';
    b.beginPath(); b.arc(fx, fy, size * 0.72, 0, TAU); b.fill();
  }

  function drawBgTuft(b, x, y, h, color) {
    b.strokeStyle = color; b.lineWidth = Math.max(1.6, h * 0.17); b.lineCap = 'round';
    b.beginPath(); b.moveTo(x, y); b.quadraticCurveTo(x - h * 0.25, y - h * 0.6, x - h * 0.5, y - h); b.stroke();
    b.beginPath(); b.moveTo(x, y); b.lineTo(x + h * 0.08, y - h * 1.18); b.stroke();
    b.beginPath(); b.moveTo(x, y); b.quadraticCurveTo(x + h * 0.3, y - h * 0.55, x + h * 0.58, y - h * 0.9); b.stroke();
  }

  function drawBgSun(b, th) {
    var sun = (th && th.sun) || THEMES[0].sun;
    var r = clamp(Math.min(W, H) * 0.055, 22, 48);
    var sx = W * 0.80;
    var sy = Math.max(72, horizon * 0.27);
    var k;
    try {
      var glow = b.createRadialGradient(sx, sy, r * 0.5, sx, sy, r * 3.0);
      glow.addColorStop(0, sun.glow[0]);
      glow.addColorStop(0.5, sun.glow[1]);
      glow.addColorStop(1, sun.glow[2]);
      b.fillStyle = glow;
      b.beginPath(); b.arc(sx, sy, r * 3.0, 0, TAU); b.fill();
    } catch (e) { /* ignore */ }
    b.strokeStyle = sun.ray;
    b.lineWidth = r * 0.16; b.lineCap = 'round';
    for (k = 0; k < 12; k++) {
      var a = k * TAU / 12 + 0.2;
      b.beginPath();
      b.moveTo(sx + Math.cos(a) * r * 1.32, sy + Math.sin(a) * r * 1.32);
      b.lineTo(sx + Math.cos(a) * r * 1.62, sy + Math.sin(a) * r * 1.62);
      b.stroke();
    }
    b.fillStyle = sun.core;
    b.beginPath(); b.arc(sx, sy, r, 0, TAU); b.fill();
    b.fillStyle = sun.inner;
    b.beginPath(); b.arc(sx - r * 0.14, sy - r * 0.16, r * 0.72, 0, TAU); b.fill();
    b.strokeStyle = sun.ring; b.lineWidth = Math.max(2, r * 0.075);
    b.beginPath(); b.arc(sx, sy, r, 0, TAU); b.stroke();
    // smiling face
    var ink = sun.ink;
    b.fillStyle = ink;
    b.beginPath(); b.arc(sx - r * 0.28, sy - r * 0.1, r * 0.075, 0, TAU); b.fill();
    b.beginPath(); b.arc(sx + r * 0.28, sy - r * 0.1, r * 0.075, 0, TAU); b.fill();
    b.strokeStyle = ink; b.lineWidth = Math.max(2, r * 0.07); b.lineCap = 'round';
    b.beginPath(); b.arc(sx, sy + r * 0.08, r * 0.3, 0.18 * Math.PI, 0.82 * Math.PI); b.stroke();
    b.fillStyle = 'rgba(255,140,90,.4)';
    b.beginPath(); b.arc(sx - r * 0.48, sy + r * 0.14, r * 0.14, 0, TAU); b.fill();
    b.beginPath(); b.arc(sx + r * 0.48, sy + r * 0.14, r * 0.14, 0, TAU); b.fill();
  }

  function buildBackground() {
    var b = bgCtx;
    b.setTransform(dpr, 0, 0, dpr, 0, 0);
    var rng = mulberry32(20261221);
    var th = THEMES[themeIndex] || THEMES[0];
    var yH = horizon;

    // Sky gradient
    var sky = null;
    try {
      sky = b.createLinearGradient(0, 0, 0, yH * 1.08);
      sky.addColorStop(0, th.sky[0]);
      sky.addColorStop(0.45, th.sky[1]);
      sky.addColorStop(1, th.sky[2]);
    } catch (e) { sky = null; }
    b.fillStyle = sky || th.sky[1];
    b.fillRect(0, 0, W, H);

    // little stars on the night sky
    if (th.stars) {
      var srng = mulberry32(777);
      for (var si = 0; si < 46; si++) {
        var stx = srng() * W;
        var sty = srng() * yH * 0.82;
        var str = 0.7 + srng() * 1.7;
        b.fillStyle = 'rgba(255,252,220,' + (0.35 + srng() * 0.55).toFixed(2) + ')';
        b.beginPath(); b.arc(stx, sty, str, 0, TAU); b.fill();
      }
    }

    drawBgSun(b, th);

    // Rolling hills: four soft layers
    var farAmp = clamp(H * 0.065, 8, 72);
    var farBase = yH + H * 0.035;
    var fFar1 = TAU / (W * 0.95), fFar2 = TAU / (W * 0.51);
    var farY = function (x) { return farBase - farAmp * (0.62 * Math.sin(x * fFar1 + 0.8) + 0.38 * Math.sin(x * fFar2 + 2.1)); };

    var midAmp = clamp(H * 0.05, 7, 56);
    var midBase = yH + H * 0.13;
    var fMid1 = TAU / (W * 0.82), fMid2 = TAU / (W * 0.44);
    var midY = function (x) { return midBase - midAmp * (0.64 * Math.sin(x * fMid1 + 3.4) + 0.36 * Math.sin(x * fMid2 + 0.6)); };

    var nearAmp = clamp(H * 0.035, 5, 40);
    var nearBase = yH + H * 0.23;
    var fNear1 = TAU / (W * 0.71), fNear2 = TAU / (W * 0.36);
    var nearY = function (x) { return nearBase - nearAmp * (0.66 * Math.sin(x * fNear1 + 5.1) + 0.34 * Math.sin(x * fNear2 + 1.7)); };

    var frontAmp = clamp(H * 0.022, 4, 24);
    var frontBase = H * 0.875;
    var fFront1 = TAU / (W * 0.9), fFront2 = TAU / (W * 0.45);
    var frontY = function (x) { return frontBase - frontAmp * (0.65 * Math.sin(x * fFront1 + 1.2) + 0.35 * Math.sin(x * fFront2 + 4.0)); };

    function fillHill(yFn, color) {
      var step = Math.max(8, W / 90);
      b.beginPath();
      b.moveTo(-6, yFn(-6));
      for (var x = -6 + step; x < W + 6; x += step) b.lineTo(x, yFn(x));
      b.lineTo(W + 6, yFn(W + 6));
      b.lineTo(W + 6, H + 6);
      b.lineTo(-6, H + 6);
      b.closePath();
      b.fillStyle = color;
      b.fill();
    }

    fillHill(farY, th.far);
    // tiny pale bushes on the far hills
    for (var i = 0; i < 5; i++) {
      var fx = W * (0.08 + i * 0.21 + (rng() - 0.5) * 0.07);
      drawBgBush(b, fx, farY(fx) + H * 0.012, clamp(H * 0.016, 6, 15), th.bushFar[0], th.bushFar[1]);
    }

    fillHill(midY, th.mid);
    // little round trees on the middle hills
    var treeSpots = [0.10, 0.29, 0.63, 0.85];
    for (i = 0; i < treeSpots.length; i++) {
      var tx = W * (treeSpots[i] + (rng() - 0.5) * 0.035);
      var treeH = clamp(H * 0.075, 20, 56) * (0.9 + rng() * 0.25);
      drawBgTree(b, tx, midY(tx) + treeH * 0.12, treeH, th.trunk, th.tree[0], th.tree[1]);
    }

    fillHill(nearY, th.near);
    var bushSpots = [0.06, 0.22, 0.40, 0.73, 0.92];
    for (i = 0; i < bushSpots.length; i++) {
      var bx = W * (bushSpots[i] + (rng() - 0.5) * 0.03);
      drawBgBush(b, bx, nearY(bx) + clamp(H * 0.014, 5, 12), clamp(H * 0.03, 10, 25), th.bushNear[0], th.bushNear[1]);
    }

    fillHill(frontY, th.front);

    // Flowers and grass along the very bottom, behind the bear
    var flowerSpots = [0.04, 0.10, 0.17, 0.24, 0.76, 0.83, 0.90, 0.96];
    var flowerColors = th.flowers;
    for (i = 0; i < flowerSpots.length; i++) {
      var flx = W * flowerSpots[i] + (rng() - 0.5) * W * 0.025;
      var fly = H - (0.018 + rng() * 0.035) * H;
      drawBgFlower(b, flx, Math.min(H - 2, Math.max(frontY(flx) + 10, fly)), clamp(H * 0.009, 3.4, 8.5), flowerColors[i % flowerColors.length]);
    }
    var tuftColors = th.tuft;
    for (i = 0; i < 18; i++) {
      var tux = W * ((i + rng()) / 18);
      var tuy = H - rng() * H * 0.055 - 1;
      drawBgTuft(b, tux, tuy, clamp(H * (0.014 + rng() * 0.02), 6, 24), tuftColors[i % tuftColors.length]);
    }
  }

  /* ---------- Moving clouds (drawn above the sky, below the bear) ---------- */
  var CLOUDS = [
    { u: 0.05, v: 0.14, sc: 0.86, speed: 9 },
    { u: 0.27, v: 0.46, sc: 1.14, speed: 6 },
    { u: 0.48, v: 0.10, sc: 0.70, speed: 12 },
    { u: 0.66, v: 0.38, sc: 1.00, speed: 7 },
    { u: 0.84, v: 0.27, sc: 0.80, speed: 10 },
    { u: 1.03, v: 0.56, sc: 0.64, speed: 5 }
  ];

  function drawClouds(g) {
    var th = THEMES[themeIndex] || THEMES[0];
    var cs = clamp(Math.min(W, H) / 700, 0.68, 1.28);
    for (var i = 0; i < CLOUDS.length; i++) {
      var c = CLOUDS[i];
      var sc = c.sc * cs;
      var span = W + 340 * sc;
      var x = ((c.u * span + cloudTime * c.speed * cs) % span) - 170 * sc;
      var y = horizon * c.v;
      g.save();
      g.translate(x, y);
      g.scale(sc, sc);
      g.fillStyle = th.cloud;
      g.beginPath();
      g.arc(-46, 8, 22, 0, TAU);
      g.arc(-18, -6, 30, 0, TAU);
      g.arc(16, -14, 34, 0, TAU);
      g.arc(48, -2, 26, 0, TAU);
      g.arc(68, 10, 18, 0, TAU);
      rrPath(g, -64, 2, 148, 30, 15);
      g.fill();
      g.fillStyle = th.cloudShade;
      g.beginPath(); g.ellipse(4, 27, 62, 8, 0, 0, TAU); g.fill();
      g.fillStyle = th.cloudLight;
      g.beginPath(); g.arc(10, -24, 15, 0, TAU); g.fill();
      g.restore();
    }
  }

  /* ============================================================
     FRUIT, STAR AND BOOT ART (all drawn with canvas paths)
     ============================================================ */
  function drawAppleArt(g) {
    // leaf
    g.fillStyle = '#58B84A'; g.strokeStyle = OUTLINE; g.lineWidth = 3;
    g.beginPath(); g.ellipse(10, -20, 10, 5.5, -0.55, 0, TAU); g.fill(); g.stroke();
    // stem
    g.strokeStyle = '#6B4226'; g.lineWidth = 4.2; g.lineCap = 'round';
    g.beginPath(); g.moveTo(0, -12); g.quadraticCurveTo(1, -19, 3, -24); g.stroke();
    // apple body
    g.fillStyle = '#F24B4B'; g.strokeStyle = OUTLINE; g.lineWidth = 3.2;
    g.beginPath();
    g.moveTo(0, -13);
    g.bezierCurveTo(-6, -22, -21, -19, -21, -4);
    g.bezierCurveTo(-21, 10, -10, 22, 0, 22);
    g.bezierCurveTo(10, 22, 21, 10, 21, -4);
    g.bezierCurveTo(21, -19, 6, -22, 0, -13);
    g.closePath(); g.fill(); g.stroke();
    // highlights
    g.fillStyle = 'rgba(255,255,255,.4)';
    g.beginPath(); g.ellipse(-9, -5, 3.8, 7, -0.55, 0, TAU); g.fill();
    g.fillStyle = 'rgba(255,255,255,.55)';
    g.beginPath(); g.arc(-11.5, -11, 1.8, 0, TAU); g.fill();
  }

  function drawOrangeArt(g) {
    g.fillStyle = '#58B84A'; g.strokeStyle = OUTLINE; g.lineWidth = 3;
    g.beginPath(); g.ellipse(10, -19, 9.5, 5.2, -0.5, 0, TAU); g.fill(); g.stroke();
    g.strokeStyle = '#6B4226'; g.lineWidth = 4.2; g.lineCap = 'round';
    g.beginPath(); g.moveTo(0, -14); g.quadraticCurveTo(1, -20, 2, -24); g.stroke();
    // orange body
    g.fillStyle = '#FF9A1F'; g.strokeStyle = OUTLINE; g.lineWidth = 3.2;
    g.beginPath(); g.arc(0, 2, 20, 0, TAU); g.fill(); g.stroke();
    // peel dots
    g.fillStyle = 'rgba(205,105,0,.35)';
    var dots = [[8, 9, 1.6], [-6, 14, 1.4], [13, -1, 1.3], [-13, 3, 1.2], [3, -10, 1.2], [-2, -13, 1.0], [1, 17, 1.1]];
    for (var i = 0; i < dots.length; i++) { g.beginPath(); g.arc(dots[i][0], dots[i][1], dots[i][2], 0, TAU); g.fill(); }
    // highlights
    g.fillStyle = 'rgba(255,255,255,.42)';
    g.beginPath(); g.ellipse(-9, -5, 4, 7, -0.5, 0, TAU); g.fill();
    g.fillStyle = 'rgba(255,255,255,.6)';
    g.beginPath(); g.arc(-11.5, -11.5, 1.8, 0, TAU); g.fill();
  }

  function drawStrawberryArt(g) {
    // leafy cap behind the berry
    g.fillStyle = '#45A94B'; g.strokeStyle = OUTLINE; g.lineWidth = 2.8;
    g.beginPath(); g.ellipse(-11, -19, 11, 5.2, -0.3, 0, TAU); g.fill(); g.stroke();
    g.beginPath(); g.ellipse(11, -19, 11, 5.2, 0.3, 0, TAU); g.fill(); g.stroke();
    g.beginPath(); g.ellipse(0, -23, 6.5, 6, 0, 0, TAU); g.fill(); g.stroke();
    g.strokeStyle = '#3E8E3F'; g.lineWidth = 4; g.lineCap = 'round';
    g.beginPath(); g.moveTo(0, -25); g.lineTo(1, -31); g.stroke();
    // berry body
    g.fillStyle = '#FF4F6D'; g.strokeStyle = OUTLINE; g.lineWidth = 3.2;
    g.beginPath();
    g.moveTo(0, -18);
    g.bezierCurveTo(9, -22, 20, -16, 19, -6);
    g.bezierCurveTo(18, 6, 8, 17, 0, 23);
    g.bezierCurveTo(-8, 17, -18, 6, -19, -6);
    g.bezierCurveTo(-20, -16, -9, -22, 0, -18);
    g.closePath(); g.fill(); g.stroke();
    // seeds
    g.fillStyle = '#FFE27A';
    var seeds = [[-8, -7, 0.3], [6, -9, -0.3], [-1, -1, 0], [11, 2, -0.5], [-11, 4, 0.5], [-2, 9, 0.1], [5, 11, -0.2], [-14, -3, 0.4], [2, 16, 0]];
    for (var i = 0; i < seeds.length; i++) {
      g.beginPath(); g.ellipse(seeds[i][0], seeds[i][1], 1.5, 2.3, seeds[i][2], 0, TAU); g.fill();
    }
    // highlight
    g.fillStyle = 'rgba(255,255,255,.35)';
    g.beginPath(); g.ellipse(-9, -6, 3, 6, -0.5, 0, TAU); g.fill();
  }

  function drawPearArt(g) {
    // leaf and stem
    g.fillStyle = '#5DBB4A'; g.strokeStyle = OUTLINE; g.lineWidth = 3;
    g.beginPath(); g.ellipse(10, -24, 9, 4.5, -0.5, 0, TAU); g.fill(); g.stroke();
    g.strokeStyle = '#6B4226'; g.lineWidth = 4.2; g.lineCap = 'round';
    g.beginPath(); g.moveTo(0, -20); g.quadraticCurveTo(0, -25, 1, -28); g.stroke();
    // pear body
    g.fillStyle = '#B9D94A'; g.strokeStyle = OUTLINE; g.lineWidth = 3.2;
    g.beginPath();
    g.moveTo(0, -22);
    g.bezierCurveTo(8, -22, 10, -10, 11, -1);
    g.bezierCurveTo(23, 8, 18, 22, 0, 22);
    g.bezierCurveTo(-18, 22, -23, 8, -11, -1);
    g.bezierCurveTo(-10, -10, -8, -22, 0, -22);
    g.closePath(); g.fill(); g.stroke();
    // highlight and freckles
    g.fillStyle = 'rgba(255,255,255,.38)';
    g.beginPath(); g.ellipse(-7, 8, 3.6, 6, -0.45, 0, TAU); g.fill();
    g.fillStyle = 'rgba(110,95,20,.32)';
    var spots = [[6, 10, 1.2], [-2, 14, 1.1], [8, 2, 1.0], [2, 5, 1.0]];
    for (var i = 0; i < spots.length; i++) { g.beginPath(); g.arc(spots[i][0], spots[i][1], spots[i][2], 0, TAU); g.fill(); }
  }

  function drawPlumArt(g) {
    g.fillStyle = '#58B84A'; g.strokeStyle = OUTLINE; g.lineWidth = 3;
    g.beginPath(); g.ellipse(9, -20, 9.5, 5, -0.5, 0, TAU); g.fill(); g.stroke();
    g.strokeStyle = '#6B4226'; g.lineWidth = 4.2; g.lineCap = 'round';
    g.beginPath(); g.moveTo(0, -15); g.quadraticCurveTo(1, -20, 2, -24); g.stroke();
    // plum body
    g.fillStyle = '#8D63C9'; g.strokeStyle = OUTLINE; g.lineWidth = 3.2;
    g.beginPath(); g.ellipse(0, 2, 19.5, 20.5, 0, 0, TAU); g.fill(); g.stroke();
    // crease
    g.strokeStyle = 'rgba(65,38,105,.5)'; g.lineWidth = 2.4; g.lineCap = 'round';
    g.beginPath(); g.moveTo(0, -17); g.quadraticCurveTo(-6, 1, 1, 21); g.stroke();
    // highlights
    g.fillStyle = 'rgba(255,255,255,.32)';
    g.beginPath(); g.ellipse(-8, -3, 4, 7, -0.45, 0, TAU); g.fill();
    g.fillStyle = 'rgba(255,255,255,.5)';
    g.beginPath(); g.arc(-10.5, -9.5, 1.8, 0, TAU); g.fill();
  }

  function drawFruit(g, kind, x, y, R, rot) {
    g.save();
    g.translate(x, y);
    if (rot) g.rotate(rot);
    var k = R / 22;
    g.scale(k, k);
    g.lineJoin = 'round';
    g.lineCap = 'round';
    if (kind === 'orange') drawOrangeArt(g);
    else if (kind === 'strawberry') drawStrawberryArt(g);
    else if (kind === 'pear') drawPearArt(g);
    else if (kind === 'plum') drawPlumArt(g);
    else drawAppleArt(g);
    g.restore();
  }

  function starPath(g, cx, cy, outer, inner, points, rot) {
    g.beginPath();
    for (var i = 0; i < points * 2; i++) {
      var r = (i % 2 === 0) ? outer : inner;
      var a = rot - Math.PI / 2 + i * Math.PI / points;
      var x = cx + Math.cos(a) * r;
      var y = cy + Math.sin(a) * r;
      if (i === 0) g.moveTo(x, y); else g.lineTo(x, y);
    }
    g.closePath();
  }

  function drawStar(g, x, y, R, rot) {
    g.save();
    g.translate(x, y);
    if (rot) g.rotate(rot);
    // soft glow, drawn as two flat circles so it stays cheap
    g.fillStyle = 'rgba(255,224,90,.24)';
    g.beginPath(); g.arc(0, 0, R * 1.55, 0, TAU); g.fill();
    g.fillStyle = 'rgba(255,240,165,.34)';
    g.beginPath(); g.arc(0, 0, R * 1.22, 0, TAU); g.fill();
    // main star
    g.lineJoin = 'round';
    starPath(g, 0, 0, R * 1.05, R * 0.5, 5, 0);
    g.fillStyle = '#FFD23F'; g.fill();
    g.strokeStyle = '#B27700'; g.lineWidth = Math.max(2.2, R * 0.15); g.stroke();
    // inner shine
    starPath(g, 0, -R * 0.04, R * 0.64, R * 0.3, 5, 0);
    g.fillStyle = 'rgba(255,247,175,.8)'; g.fill();
    g.fillStyle = 'rgba(255,255,255,.85)';
    g.beginPath(); g.ellipse(-R * 0.27, -R * 0.35, R * 0.11, R * 0.19, -0.5, 0, TAU); g.fill();
    // twinkles
    drawFourPoint(g, R * 1.25, -R * 0.95, R * 0.24, '#FFF6B8', 0.2);
    drawFourPoint(g, -R * 1.28, R * 0.6, R * 0.17, '#FFFFFF', -0.2);
    g.restore();
  }

  function drawBootArt(g) {
    // sole
    g.fillStyle = '#3F3126'; g.strokeStyle = '#2B2018'; g.lineWidth = 3;
    g.beginPath(); rrPath(g, -23, 11, 53, 9, 4.5); g.fill(); g.stroke();
    // boot body
    g.fillStyle = '#8E6A48'; g.strokeStyle = '#35261A'; g.lineWidth = 3.2;
    g.beginPath();
    g.moveTo(-19, -23);
    g.quadraticCurveTo(-19, -29, -12, -29);
    g.lineTo(-1, -29);
    g.quadraticCurveTo(5, -29, 5, -22);
    g.lineTo(5, -5);
    g.quadraticCurveTo(5, -1, 10, -1);
    g.lineTo(19, -1);
    g.quadraticCurveTo(29, -1, 29, 9);
    g.lineTo(29, 13);
    g.quadraticCurveTo(29, 16, 25, 16);
    g.lineTo(-15, 16);
    g.quadraticCurveTo(-20, 16, -20, 11);
    g.closePath(); g.fill(); g.stroke();
    // cuff
    g.strokeStyle = '#6F5238'; g.lineWidth = 3; g.lineCap = 'round';
    g.beginPath(); g.moveTo(-16, -20); g.lineTo(3, -20); g.stroke();
    // mud splats
    g.fillStyle = '#B58B5E';
    var splats = [[-11, -11, 5.5], [7, 4, 4.5], [-10, 3, 3.5], [17, 11, 3], [3, -11, 2.6], [-15, -3, 2.2]];
    for (var i = 0; i < splats.length; i++) { g.beginPath(); g.arc(splats[i][0], splats[i][1], splats[i][2], 0, TAU); g.fill(); }
    // little shine
    g.strokeStyle = 'rgba(255,255,255,.25)'; g.lineWidth = 2.4;
    g.beginPath(); g.moveTo(-12, -15); g.lineTo(-12, -8); g.stroke();
    // muddy droplets
    g.fillStyle = '#A17C55';
    g.beginPath(); g.arc(-26, -8, 2.8, 0, TAU); g.fill();
    g.beginPath(); g.arc(33, 1, 2.3, 0, TAU); g.fill();
    g.beginPath(); g.arc(-3, -32, 2.2, 0, TAU); g.fill();
  }

  function drawBoot(g, x, y, R, rot) {
    g.save();
    g.translate(x, y);
    if (rot) g.rotate(rot);
    var k = R / 24;
    g.scale(k, k);
    g.lineJoin = 'round';
    g.lineCap = 'round';
    drawBootArt(g);
    g.restore();
  }

  function drawClockArt(g) {
    // soft blue glow
    g.fillStyle = 'rgba(79,195,247,.22)';
    g.beginPath(); g.arc(0, 0, 25, 0, TAU); g.fill();
    g.fillStyle = 'rgba(79,195,247,.3)';
    g.beginPath(); g.arc(0, 0, 19.5, 0, TAU); g.fill();
    // top crown
    g.fillStyle = '#1F72C8'; g.strokeStyle = '#124A86'; g.lineWidth = 2.6;
    g.beginPath(); rrPath(g, -5, -27, 10, 7, 2.5); g.fill(); g.stroke();
    // ring
    g.fillStyle = '#2E9BE6'; g.strokeStyle = '#124A86'; g.lineWidth = 3;
    g.beginPath(); g.arc(0, 0, 20, 0, TAU); g.fill(); g.stroke();
    // face
    g.fillStyle = '#F4FBFF'; g.strokeStyle = '#B8E3FA'; g.lineWidth = 2;
    g.beginPath(); g.arc(0, 0, 14.5, 0, TAU); g.fill(); g.stroke();
    // hour ticks
    g.fillStyle = '#5C9CC4';
    for (var i = 0; i < 12; i++) {
      var a = i * TAU / 12;
      g.beginPath(); g.arc(Math.cos(a) * 11.2, Math.sin(a) * 11.2, 1.1, 0, TAU); g.fill();
    }
    // hands
    g.strokeStyle = '#1F72C8'; g.lineWidth = 2.6;
    g.beginPath(); g.moveTo(0, 0); g.lineTo(-5.2, -4.4); g.stroke();
    g.lineWidth = 2.2;
    g.beginPath(); g.moveTo(0, 0); g.lineTo(7.4, -5.8); g.stroke();
    // center pin
    g.fillStyle = '#124A86';
    g.beginPath(); g.arc(0, 0, 2.1, 0, TAU); g.fill();
    // shine
    g.strokeStyle = 'rgba(255,255,255,.7)'; g.lineWidth = 2.2;
    g.beginPath(); g.arc(0, 0, 16.5, Math.PI * 1.05, Math.PI * 1.35); g.stroke();
  }

  function drawClock(g, x, y, R, rot) {
    g.save();
    g.translate(x, y);
    if (rot) g.rotate(rot);
    var k = R / 22;
    g.scale(k, k);
    g.lineJoin = 'round';
    g.lineCap = 'round';
    drawClockArt(g);
    g.restore();
  }

  function drawGoldArt(g) {
    // soft glow
    g.fillStyle = 'rgba(255,215,80,.28)';
    g.beginPath(); g.arc(0, 0, 28, 0, TAU); g.fill();
    g.fillStyle = 'rgba(255,240,160,.34)';
    g.beginPath(); g.arc(0, 0, 22, 0, TAU); g.fill();
    // leaf and stem
    g.fillStyle = '#58B84A'; g.strokeStyle = '#7A4A00'; g.lineWidth = 3;
    g.beginPath(); g.ellipse(10, -20, 10, 5.5, -0.55, 0, TAU); g.fill(); g.stroke();
    g.strokeStyle = '#8A5A12'; g.lineWidth = 4.2; g.lineCap = 'round';
    g.beginPath(); g.moveTo(0, -12); g.quadraticCurveTo(1, -19, 3, -24); g.stroke();
    // golden apple body
    g.fillStyle = '#FFC928'; g.strokeStyle = '#9A6200'; g.lineWidth = 3.2;
    g.beginPath();
    g.moveTo(0, -13);
    g.bezierCurveTo(-6, -22, -21, -19, -21, -4);
    g.bezierCurveTo(-21, 10, -10, 22, 0, 22);
    g.bezierCurveTo(10, 22, 21, 10, 21, -4);
    g.bezierCurveTo(21, -19, 6, -22, 0, -13);
    g.closePath(); g.fill(); g.stroke();
    // shine
    g.fillStyle = 'rgba(255,255,255,.55)';
    g.beginPath(); g.ellipse(-9, -5, 3.8, 7, -0.55, 0, TAU); g.fill();
    g.fillStyle = 'rgba(255,255,255,.8)';
    g.beginPath(); g.arc(-11.5, -11, 1.8, 0, TAU); g.fill();
    // twinkles
    drawFourPoint(g, 17, -15, 6.5, '#FFF6B8', 0.2);
    drawFourPoint(g, -18, 12, 4.5, '#FFFFFF', -0.3);
    drawFourPoint(g, 16, 13, 3.6, '#FFF6B8', 0.5);
  }

  function drawGold(g, x, y, R, rot) {
    g.save();
    g.translate(x, y);
    if (rot) g.rotate(rot);
    var k = R / 22;
    g.scale(k, k);
    g.lineJoin = 'round';
    g.lineCap = 'round';
    drawGoldArt(g);
    g.restore();
  }

  function drawShieldArt(g) {
    g.fillStyle = 'rgba(79,195,247,.24)';
    g.beginPath(); g.arc(0, 0, 26, 0, TAU); g.fill();
    g.fillStyle = 'rgba(79,195,247,.3)';
    g.beginPath(); g.arc(0, 0, 20, 0, TAU); g.fill();
    // outer shield
    g.fillStyle = '#4FC3F7'; g.strokeStyle = '#124A86'; g.lineWidth = 3;
    g.beginPath();
    g.moveTo(0, -21);
    g.lineTo(16, -15);
    g.quadraticCurveTo(17, 6, 0, 20);
    g.quadraticCurveTo(-17, 6, -16, -15);
    g.closePath(); g.fill(); g.stroke();
    // inner shield
    g.fillStyle = '#E8F8FF'; g.strokeStyle = '#8DD4F7'; g.lineWidth = 2;
    g.beginPath();
    g.moveTo(0, -15);
    g.lineTo(10.5, -11);
    g.quadraticCurveTo(11, 4, 0, 14);
    g.quadraticCurveTo(-11, 4, -10.5, -11);
    g.closePath(); g.fill(); g.stroke();
    // plus sign inside
    g.strokeStyle = '#1F72C8'; g.lineWidth = 4.4; g.lineCap = 'round';
    g.beginPath(); g.moveTo(0, -7); g.lineTo(0, 7); g.stroke();
    g.beginPath(); g.moveTo(-7, 0); g.lineTo(7, 0); g.stroke();
    // shine
    g.strokeStyle = 'rgba(255,255,255,.75)'; g.lineWidth = 2.2;
    g.beginPath(); g.arc(0, 0, 18, Math.PI * 1.08, Math.PI * 1.4); g.stroke();
  }

  function drawShield(g, x, y, R, rot) {
    g.save();
    g.translate(x, y);
    if (rot) g.rotate(rot);
    var k = R / 22;
    g.scale(k, k);
    g.lineJoin = 'round';
    g.lineCap = 'round';
    drawShieldArt(g);
    g.restore();
  }

  function drawDblArt(g) {
    g.fillStyle = 'rgba(190,120,240,.24)';
    g.beginPath(); g.arc(0, 0, 27, 0, TAU); g.fill();
    g.fillStyle = 'rgba(190,120,240,.28)';
    g.beginPath(); g.arc(0, 0, 21.5, 0, TAU); g.fill();
    // purple badge
    g.fillStyle = '#A55AD6'; g.strokeStyle = '#5B2A80'; g.lineWidth = 3;
    g.beginPath(); g.arc(0, 0, 19, 0, TAU); g.fill(); g.stroke();
    g.fillStyle = '#F0DCFF'; g.strokeStyle = '#C79AEA'; g.lineWidth = 2;
    g.beginPath(); g.arc(0, 0, 14, 0, TAU); g.fill(); g.stroke();
    // x2 text
    g.fillStyle = '#7A35A8';
    g.font = "900 15px 'Arial Rounded MT Bold', 'Trebuchet MS', 'Segoe UI', sans-serif";
    g.textAlign = 'center';
    g.textBaseline = 'middle';
    g.fillText('x2', 0, 1);
    // shine
    g.strokeStyle = 'rgba(255,255,255,.7)'; g.lineWidth = 2.2;
    g.beginPath(); g.arc(0, 0, 16.5, Math.PI * 1.05, Math.PI * 1.35); g.stroke();
  }

  function drawDbl(g, x, y, R, rot) {
    g.save();
    g.translate(x, y);
    if (rot) g.rotate(rot);
    var k = R / 22;
    g.scale(k, k);
    g.lineJoin = 'round';
    g.lineCap = 'round';
    drawDblArt(g);
    g.restore();
  }

  function drawBombArt(g) {
    // fuse
    g.strokeStyle = '#7A5A34'; g.lineWidth = 3.4; g.lineCap = 'round';
    g.beginPath(); g.moveTo(7, -12); g.quadraticCurveTo(11, -19, 15, -22); g.stroke();
    // spark
    drawFourPoint(g, 16, -24, 7, '#FFB300', 0.3);
    drawFourPoint(g, 16, -24, 4, '#FF7043', 0.3);
    // bomb body
    g.fillStyle = '#3B3B4A'; g.strokeStyle = '#1B1B26'; g.lineWidth = 3.2;
    g.beginPath(); g.arc(0, 5, 17.5, 0, TAU); g.fill(); g.stroke();
    // cap
    g.fillStyle = '#5A5A6E'; g.strokeStyle = '#1B1B26'; g.lineWidth = 2.6;
    g.beginPath(); rrPath(g, -6, -17, 12, 7, 2.5); g.fill(); g.stroke();
    // shine
    g.strokeStyle = 'rgba(255,255,255,.35)'; g.lineWidth = 3.2; g.lineCap = 'round';
    g.beginPath(); g.arc(0, 5, 12, Math.PI * 1.05, Math.PI * 1.38); g.stroke();
    // warning mark
    g.fillStyle = '#FF7043';
    g.beginPath(); g.arc(-9, 7, 2, 0, TAU); g.fill();
    g.beginPath(); g.arc(0, 12, 2, 0, TAU); g.fill();
    g.beginPath(); g.arc(9, 7, 2, 0, TAU); g.fill();
  }

  function drawBomb(g, x, y, R, rot) {
    g.save();
    g.translate(x, y);
    if (rot) g.rotate(rot);
    var k = R / 22;
    g.scale(k, k);
    g.lineJoin = 'round';
    g.lineCap = 'round';
    drawBombArt(g);
    g.restore();
  }

  function drawHeartIcon(g, cx, cy, size) {
    g.save();
    g.translate(cx, cy);
    var k = size / 48;
    g.scale(k, k);
    g.translate(-24, -22);
    g.beginPath();
    g.moveTo(24, 41);
    g.bezierCurveTo(11, 32, 3, 24, 3, 14);
    g.bezierCurveTo(3, 6, 9, 2, 15, 2);
    g.bezierCurveTo(20, 2, 23, 5, 24, 8);
    g.bezierCurveTo(25, 5, 28, 2, 33, 2);
    g.bezierCurveTo(39, 2, 45, 6, 45, 14);
    g.bezierCurveTo(45, 24, 37, 32, 24, 41);
    g.closePath();
    g.fillStyle = '#FF5A79'; g.fill();
    g.strokeStyle = '#A92745'; g.lineWidth = 2.8; g.lineJoin = 'round'; g.stroke();
    g.fillStyle = 'rgba(255,255,255,.55)';
    g.beginPath(); g.ellipse(14.5, 12, 5.5, 3.2, -0.55, 0, TAU); g.fill();
    g.restore();
  }

  /* ============================================================
     BEAR AND BASKET ART
     ============================================================ */
  var BEAR = {
    fur: '#EFA65F', light: '#FFE7C2', outline: '#5A3924', nose: '#40261A', mouth: '#6E3225',
    scarf: '#2BB3AA', scarfLight: '#82E3DA',
    basket: '#D28C46', rim: '#E7AA5F', inside: '#7C4B25'
  };

  /* ---------- Level themes (one new look every two levels) ---------- */
  var THEMES = [
    {
      sky: ['#38B2EB', '#7AD9FB', '#D6F5FF'],
      far: '#B4E68C', mid: '#8AD96A', near: '#6BC957', front: '#57BB48',
      bushFar: ['#A3DE7D', '#BDEC96'], tree: ['#4FB44E', '#74D26A'], trunk: '#8B5E3C',
      bushNear: ['#58BE4C', '#7AD66B'], tuft: ['#3EA63C', '#74CE66', '#46AD40'],
      flowers: ['#FFFFFF', '#FFD9E8', '#FFFFFF', '#FFE27A'],
      cloud: 'rgba(255,255,255,.94)', cloudShade: 'rgba(170,220,245,.32)', cloudLight: 'rgba(255,255,255,.8)',
      sun: { core: '#FFE25C', inner: '#FFEF9A', ray: 'rgba(255,235,120,.85)', ring: '#F2B93B', ink: '#B77A16',
        glow: ['rgba(255,243,170,.55)', 'rgba(255,238,150,.22)', 'rgba(255,238,150,0)'] },
      basket: ['#D28C46', '#E7AA5F', '#7C4B25'], stars: 0
    },
    {
      sky: ['#F27D5B', '#FCB36B', '#FFE6A8'],
      far: '#F0CE88', mid: '#D8BC63', near: '#B2AF50', front: '#93A645',
      bushFar: ['#E6C27C', '#F3D699'], tree: ['#B98B3C', '#D7A650'], trunk: '#7A4E2C',
      bushNear: ['#9C9A44', '#BDB554'], tuft: ['#7E8A38', '#A6A64A', '#8C983E'],
      flowers: ['#FFFFFF', '#FFE4C2', '#FFF2B8', '#FFC7A8'],
      cloud: 'rgba(255,236,214,.93)', cloudShade: 'rgba(200,120,90,.3)', cloudLight: 'rgba(255,248,235,.8)',
      sun: { core: '#FFB347', inner: '#FFD98A', ray: 'rgba(255,205,120,.8)', ring: '#E8862E', ink: '#9A4E12',
        glow: ['rgba(255,210,140,.6)', 'rgba(255,170,110,.26)', 'rgba(255,160,100,0)'] },
      basket: ['#B96F3A', '#D89255', '#5E3519'], stars: 0
    },
    {
      sky: ['#25A7C2', '#6FDCE0', '#D9FAF2'],
      far: '#A9E6C6', mid: '#7FD9B0', near: '#5FC69B', front: '#4CB088',
      bushFar: ['#97DDB9', '#BBEFD4'], tree: ['#2FA98B', '#59CFAF'], trunk: '#7A5540',
      bushNear: ['#45AE86', '#6DC9A6'], tuft: ['#2F9370', '#57B592', '#3A9F7A'],
      flowers: ['#FFFFFF', '#FFE6F2', '#FFF6C9', '#D9FFF2'],
      cloud: 'rgba(255,255,255,.94)', cloudShade: 'rgba(130,205,205,.32)', cloudLight: 'rgba(255,255,255,.82)',
      sun: { core: '#FFE870', inner: '#FFF5AE', ray: 'rgba(255,240,150,.82)', ring: '#E8B93A', ink: '#A56F18',
        glow: ['rgba(255,246,180,.5)', 'rgba(255,240,160,.2)', 'rgba(255,240,160,0)'] },
      basket: ['#2F9C8A', '#57BFAE', '#1C534A'], stars: 0
    },
    {
      sky: ['#131A44', '#2F3A82', '#6F63B8'],
      far: '#4E8E78', mid: '#3F7D6C', near: '#346C60', front: '#2B5C53',
      bushFar: ['#4A8674', '#5E9C86'], tree: ['#2E6B5E', '#41857A'], trunk: '#4A3328',
      bushNear: ['#2F6357', '#438071'], tuft: ['#2A5A4E', '#3A6E60', '#31655A'],
      flowers: ['#E8E6FF', '#C9C2F5', '#FFF3C4', '#B8D4FF'],
      cloud: 'rgba(222,226,255,.55)', cloudShade: 'rgba(60,70,140,.35)', cloudLight: 'rgba(240,242,255,.5)',
      sun: { core: '#F4F1D0', inner: '#FFFBE6', ray: 'rgba(230,230,255,.45)', ring: '#C9C39A', ink: '#8A8460',
        glow: ['rgba(240,240,255,.4)', 'rgba(200,205,255,.16)', 'rgba(200,205,255,0)'] },
      basket: ['#5A4FA8', '#7A6FC9', '#2B2360'], stars: 1
    }
  ];
  var themeIndex = 0;
  function applyTheme(idx) {
    idx = clamp(idx, 0, THEMES.length - 1);
    themeIndex = idx;
    var bc = THEMES[idx].basket;
    BEAR.basket = bc[0];
    BEAR.rim = bc[1];
    BEAR.inside = bc[2];
    if (W > 1 && H > 1) buildBackground();
  }

  function drawArm(g, x1, y1, x2, y2, cx, cy) {
    g.lineCap = 'round';
    g.strokeStyle = BEAR.outline; g.lineWidth = 26;
    g.beginPath(); g.moveTo(x1, y1); g.quadraticCurveTo(cx, cy, x2, y2); g.stroke();
    g.strokeStyle = BEAR.fur; g.lineWidth = 17.5;
    g.beginPath(); g.moveTo(x1, y1); g.quadraticCurveTo(cx, cy, x2, y2); g.stroke();
  }

  function drawBearBack(g, lean) {
    var B = BEAR, OUT = B.outline;
    g.lineJoin = 'round'; g.lineCap = 'round';

    // feet
    ell(g, -29, -11, 25, 14, B.fur, OUT, 4.2);
    ell(g, 29, -11, 25, 14, B.fur, OUT, 4.2);
    g.strokeStyle = 'rgba(90,57,36,.5)'; g.lineWidth = 2.2;
    g.beginPath(); g.moveTo(-38, -5); g.lineTo(-36, -1); g.stroke();
    g.beginPath(); g.moveTo(-29, -4); g.lineTo(-28, 0); g.stroke();
    g.beginPath(); g.moveTo(20, -5); g.lineTo(21, -1); g.stroke();
    g.beginPath(); g.moveTo(29, -4); g.lineTo(30, 0); g.stroke();

    // body and tummy
    ell(g, 0, -76, 58, 62, B.fur, OUT, 4.4);
    ell(g, 0, -68, 33, 37, B.light);

    // scarf around the neck
    g.fillStyle = B.scarf; g.strokeStyle = OUT; g.lineWidth = 4;
    g.beginPath(); g.ellipse(0, -111, 43, 13, 0, 0, TAU); g.fill(); g.stroke();
    g.strokeStyle = B.scarfLight; g.lineWidth = 3;
    g.beginPath(); g.ellipse(0, -111, 43, 13, 0, 0.22, 0.62); g.stroke();
    g.fillStyle = B.scarf; g.strokeStyle = OUT; g.lineWidth = 4;
    g.beginPath();
    g.moveTo(25, -114);
    g.quadraticCurveTo(46, -110, 46, -86);
    g.quadraticCurveTo(35, -89, 24, -99);
    g.closePath(); g.fill(); g.stroke();
    g.strokeStyle = B.scarfLight; g.lineWidth = 3; g.lineCap = 'round';
    g.beginPath(); g.moveTo(33, -104); g.lineTo(41, -93); g.stroke();

    // head (tilts a little when the bear moves)
    g.save();
    g.translate(0, -106); g.rotate(lean); g.translate(0, 106);

    // ears
    ell(g, -35, -176, 19, 19, B.fur, OUT, 4.2);
    ell(g, 35, -176, 19, 19, B.fur, OUT, 4.2);
    ell(g, -35, -176, 9.5, 9.5, '#FFB1A0');
    ell(g, 35, -176, 9.5, 9.5, '#FFB1A0');

    // head
    ell(g, 0, -151, 48, 45, B.fur, OUT, 4.4);
    // little tuft of fur
    g.strokeStyle = OUT; g.lineWidth = 3.8; g.lineCap = 'round';
    g.beginPath(); g.moveTo(-4, -195); g.quadraticCurveTo(-7, -201, -1, -200); g.quadraticCurveTo(5, -202, 4, -196); g.stroke();

    // cheeks
    g.fillStyle = 'rgba(255,120,130,.42)';
    g.beginPath(); g.ellipse(-32, -138, 9, 5.5, 0, 0, TAU); g.fill();
    g.beginPath(); g.ellipse(32, -138, 9, 5.5, 0, 0, TAU); g.fill();

    // muzzle
    ell(g, 0, -137, 27, 20, B.light);

    // nose
    g.fillStyle = B.nose;
    g.beginPath();
    g.moveTo(0, -148);
    g.quadraticCurveTo(9, -148, 9, -143);
    g.quadraticCurveTo(9, -138, 0, -134);
    g.quadraticCurveTo(-9, -138, -9, -143);
    g.quadraticCurveTo(-9, -148, 0, -148);
    g.closePath(); g.fill();
    g.fillStyle = 'rgba(255,255,255,.55)';
    g.beginPath(); g.ellipse(-3, -144, 2.4, 1.4, -0.3, 0, TAU); g.fill();

    // mouth
    if (animal.hurt > 0) {
      g.strokeStyle = OUT; g.lineWidth = 3.2; g.lineCap = 'round';
      g.beginPath(); g.moveTo(-9, -128); g.quadraticCurveTo(-4.5, -131.5, 0, -128.5); g.quadraticCurveTo(4.5, -131.5, 9, -128); g.stroke();
    } else if (animal.happy > 0) {
      g.fillStyle = B.mouth;
      g.beginPath(); g.moveTo(-12, -132); g.quadraticCurveTo(0, -110, 12, -132); g.quadraticCurveTo(0, -126, -12, -132); g.closePath(); g.fill();
      g.fillStyle = '#FF8C9B';
      g.beginPath(); g.ellipse(0, -122.5, 5.5, 3, 0, 0, TAU); g.fill();
    } else {
      g.strokeStyle = OUT; g.lineWidth = 3.4; g.lineCap = 'round';
      g.beginPath(); g.moveTo(0, -135); g.lineTo(0, -129); g.stroke();
      g.beginPath(); g.moveTo(-12, -129); g.quadraticCurveTo(-6, -121, 0, -129); g.quadraticCurveTo(6, -121, 12, -129); g.stroke();
    }

    // eyes
    if (animal.hurt > 0) {
      g.strokeStyle = OUT; g.lineWidth = 3.9; g.lineCap = 'round';
      g.beginPath(); g.moveTo(-25, -162); g.lineTo(-15, -157); g.lineTo(-25, -152); g.stroke();
      g.beginPath(); g.moveTo(25, -162); g.lineTo(15, -157); g.lineTo(25, -152); g.stroke();
    } else if (animal.happy > 0) {
      g.strokeStyle = OUT; g.lineWidth = 4.2; g.lineCap = 'round';
      g.beginPath(); g.arc(-18.5, -152.5, 7.5, Math.PI * 1.14, Math.PI * 1.86); g.stroke();
      g.beginPath(); g.arc(18.5, -152.5, 7.5, Math.PI * 1.14, Math.PI * 1.86); g.stroke();
    } else if (animal.blink > 0) {
      g.strokeStyle = OUT; g.lineWidth = 4; g.lineCap = 'round';
      g.beginPath(); g.moveTo(-25, -156); g.quadraticCurveTo(-18.5, -152.5, -12, -156); g.stroke();
      g.beginPath(); g.moveTo(12, -156); g.quadraticCurveTo(18.5, -152.5, 25, -156); g.stroke();
    } else {
      ell(g, -18.5, -157, 6.2, 7.6, '#342013');
      ell(g, 18.5, -157, 6.2, 7.6, '#342013');
      g.fillStyle = '#FFFFFF';
      g.beginPath(); g.arc(-20.7, -159.7, 2.35, 0, TAU); g.fill();
      g.beginPath(); g.arc(16.3, -159.7, 2.35, 0, TAU); g.fill();
      g.beginPath(); g.arc(-16.3, -154.2, 1.1, 0, TAU); g.fill();
      g.beginPath(); g.arc(20.7, -154.2, 1.1, 0, TAU); g.fill();
    }

    g.restore();

    // arms (the paws are drawn later, on top of the basket)
    drawArm(g, -44, -99, -56, -47, -66, -74);
    drawArm(g, 44, -99, 56, -47, 66, -74);
  }

  function drawBasket(g) {
    var B = BEAR, OUT = B.outline;
    g.lineJoin = 'round'; g.lineCap = 'round';

    // basket body
    g.beginPath();
    g.moveTo(-58, -82);
    g.lineTo(-47, -21);
    g.quadraticCurveTo(-45, -14, -37, -14);
    g.lineTo(37, -14);
    g.quadraticCurveTo(45, -14, 47, -21);
    g.lineTo(58, -82);
    g.closePath();
    g.fillStyle = B.basket; g.fill();

    // weave (clipped to the basket body)
    g.save();
    g.clip();
    g.fillStyle = 'rgba(120,72,32,.20)';
    for (var i = -4; i <= 4; i++) {
      g.beginPath();
      g.moveTo(i * 14 - 4, -86); g.lineTo(i * 14 + 4, -86);
      g.lineTo(i * 11 + 10, -10); g.lineTo(i * 11 + 2, -10);
      g.closePath(); g.fill();
    }
    g.lineWidth = 3;
    g.strokeStyle = 'rgba(110,66,30,.42)';
    for (var k = 0; k < 3; k++) {
      var yy = -67 + k * 14;
      g.beginPath(); g.moveTo(-70, yy); g.quadraticCurveTo(0, yy + 5, 70, yy); g.stroke();
    }
    g.lineWidth = 2.4;
    g.strokeStyle = 'rgba(255,228,176,.32)';
    for (var j = 0; j < 3; j++) {
      var y2 = -74 + j * 14;
      g.beginPath(); g.moveTo(-70, y2); g.quadraticCurveTo(0, y2 + 5, 70, y2); g.stroke();
    }
    g.restore();

    // body outline
    g.strokeStyle = OUT; g.lineWidth = 4.4; g.stroke();

    // dark opening, then the front rim band
    ell(g, 0, -86, 54, 6.5, B.inside, OUT, 4.2);
    g.fillStyle = B.rim; g.strokeStyle = OUT; g.lineWidth = 4.4;
    g.beginPath(); rrPath(g, -64, -85, 128, 14, 7); g.fill(); g.stroke();
    g.strokeStyle = 'rgba(255,238,196,.6)'; g.lineWidth = 3; g.lineCap = 'round';
    g.beginPath(); g.moveTo(-48, -80); g.lineTo(34, -80); g.stroke();
    // little stitches on the rim
    g.strokeStyle = 'rgba(115,68,30,.42)'; g.lineWidth = 2.4;
    var stitches = [-46, -28, -10, 8, 26, 44];
    for (var s = 0; s < stitches.length; s++) {
      g.beginPath(); g.moveTo(stitches[s], -83.5); g.lineTo(stitches[s], -73); g.stroke();
    }
  }

  function drawPaws(g) {
    ell(g, -57, -48, 12.8, 12.8, BEAR.fur, BEAR.outline, 4.2);
    ell(g, 57, -48, 12.8, 12.8, BEAR.fur, BEAR.outline, 4.2);
    g.strokeStyle = 'rgba(90,57,36,.5)'; g.lineWidth = 2.2; g.lineCap = 'round';
    g.beginPath(); g.moveTo(-62, -51); g.lineTo(-60, -45); g.stroke();
    g.beginPath(); g.moveTo(-53, -51); g.lineTo(-54, -45); g.stroke();
    g.beginPath(); g.moveTo(61, -51); g.lineTo(59, -45); g.stroke();
    g.beginPath(); g.moveTo(52, -51); g.lineTo(53, -45); g.stroke();
  }

  /* ============================================================
     PICTURE INSTRUCTIONS (small canvases in the start card)
     ============================================================ */
  function drawArrowButton(g, x, y, r, dir) {
    g.fillStyle = '#2F8FE8';
    g.beginPath(); g.arc(x, y, r, 0, TAU); g.fill();
    g.strokeStyle = 'rgba(255,255,255,.85)'; g.lineWidth = 3;
    g.beginPath(); g.arc(x, y, r - 2.8, 0, TAU); g.stroke();
    g.fillStyle = '#FFFFFF';
    g.beginPath();
    if (dir < 0) { g.moveTo(x - 8, y); g.lineTo(x + 7, y - 10); g.lineTo(x + 7, y + 10); }
    else { g.moveTo(x + 8, y); g.lineTo(x - 7, y - 10); g.lineTo(x - 7, y + 10); }
    g.closePath(); g.fill();
  }

  function renderHowIcons() {
    var icons = document.querySelectorAll('canvas.how-icon');
    var tints = { move: '#E6F4FF', fruit: '#FFF1E4', star: '#FFF7D6', boot: '#F5EFE8' };
    Array.prototype.forEach.call(icons, function (cv) {
      var g = cv.getContext('2d');
      if (!g) return;
      var size = cv.width; // 160
      var mid = size / 2;
      var kind = cv.getAttribute('data-icon');
      g.clearRect(0, 0, size, size);
      g.fillStyle = tints[kind] || '#EEF8FF';
      g.beginPath(); g.arc(mid, mid, size * 0.45, 0, TAU); g.fill();
      g.strokeStyle = 'rgba(255,255,255,.9)'; g.lineWidth = 4;
      g.beginPath(); g.arc(mid, mid, size * 0.41, 0, TAU); g.stroke();
      g.lineJoin = 'round'; g.lineCap = 'round';

      if (kind === 'move') {
        drawArrowButton(g, 33, 82, 23, -1);
        drawArrowButton(g, 127, 82, 23, 1);
        g.save(); g.translate(80, 131); g.scale(0.46, 0.46); drawBasket(g); g.restore();
      } else if (kind === 'fruit') {
        drawFruit(g, 'apple', 80, 85, 38, -0.06);
      } else if (kind === 'star') {
        drawStar(g, 80, 82, 36, -0.12);
      } else if (kind === 'boot') {
        drawHeartIcon(g, 121, 41, 32);
        drawBoot(g, 60, 92, 30, -0.06);
        // small minus badge over the heart
        g.fillStyle = '#FFFFFF'; g.strokeStyle = '#A92745'; g.lineWidth = 3.2;
        g.beginPath(); g.arc(131, 59, 12, 0, TAU); g.fill(); g.stroke();
        g.strokeStyle = '#D6335A'; g.lineWidth = 4; g.lineCap = 'round';
        g.beginPath(); g.moveTo(125.5, 59); g.lineTo(136.5, 59); g.stroke();
      }
    });
  }

  /* ============================================================
     SPARKLES, RINGS AND FLOATING POINTS
     ============================================================ */
  function addSparkles(x, y, count, colors, big) {
    var n = reduceMotion ? Math.max(4, Math.ceil(count * 0.5)) : count;
    for (var i = 0; i < n; i++) {
      if (particles.length >= MAX_PARTICLES) particles.shift();
      var a = rand(0, TAU);
      var sp = rand(60, (big ? 420 : 300) * 1) * itemScale;
      var life = rand(0.45, big ? 0.95 : 0.8);
      var isSpark = Math.random() < 0.68;
      particles.push({
        kind: isSpark ? 'spark' : 'dot',
        x: x + Math.cos(a) * rand(2, 10 * itemScale),
        y: y + Math.sin(a) * rand(0, 8 * itemScale),
        vx: Math.cos(a) * sp,
        vy: Math.sin(a) * sp - rand(40, big ? 200 : 130),
        gravity: rand(260, 520),
        life: life, maxLife: life,
        size: rand(3, (big ? 8.5 : 6.5) * 1) * itemScale,
        color: pick(colors),
        rot: rand(0, TAU), vr: rand(-6, 6)
      });
    }
  }

  function addRing(x, y, color, maxR, life) {
    if (particles.length >= MAX_PARTICLES) particles.shift();
    particles.push({
      kind: 'ring', x: x, y: y, vx: 0, vy: 0, gravity: 0,
      life: life, maxLife: life,
      size: Math.max(6, 8 * itemScale), maxSize: maxR,
      color: color, rot: 0, vr: 0
    });
  }

  function addDirt(x, y) {
    var n = reduceMotion ? 5 : 9;
    var dirtColors = ['#9B7752', '#B38A5D', '#7C5B3C'];
    for (var i = 0; i < n; i++) {
      if (particles.length >= MAX_PARTICLES) particles.shift();
      var a = rand(-Math.PI * 0.95, -Math.PI * 0.05);
      var sp = rand(80, 290) * itemScale;
      var life = rand(0.3, 0.55);
      particles.push({
        kind: 'dot',
        x: x + rand(-8, 8) * itemScale, y: y + rand(-4, 8) * itemScale,
        vx: Math.cos(a) * sp, vy: Math.sin(a) * sp - rand(20, 90),
        gravity: 720,
        life: life, maxLife: life,
        size: rand(2.5, 5.5) * itemScale,
        color: pick(dirtColors),
        rot: 0, vr: 0
      });
    }
  }

  function updateParticles(dt) {
    for (var i = particles.length - 1; i >= 0; i--) {
      var p = particles[i];
      p.life -= dt;
      if (p.life <= 0) { particles.splice(i, 1); continue; }
      if (p.kind !== 'ring') {
        p.vy += p.gravity * dt;
        p.vx *= Math.max(0, 1 - 1.2 * dt);
        p.x += p.vx * dt;
        p.y += p.vy * dt;
        p.rot += p.vr * dt;
      }
    }
  }

  function drawParticles(g, sx, sy) {
    for (var i = 0; i < particles.length; i++) {
      var p = particles[i];
      var t = clamp(p.life / p.maxLife, 0, 1);
      if (p.kind === 'ring') {
        var age = 1 - t;
        var r = p.size + (p.maxSize - p.size) * (1 - Math.pow(1 - age, 2));
        g.globalAlpha = Math.min(1, t * 1.8) * 0.9;
        g.strokeStyle = p.color;
        g.lineWidth = Math.max(1.4, 4.2 * itemScale * (0.35 + 0.65 * t));
        g.beginPath(); g.arc(p.x + sx, p.y + sy, r, 0, TAU); g.stroke();
      } else {
        g.globalAlpha = Math.min(1, t * 1.9);
        if (p.kind === 'spark') {
          drawFourPoint(g, p.x + sx, p.y + sy, p.size * (0.45 + 0.55 * t), p.color, p.rot);
        } else {
          g.fillStyle = p.color;
          g.beginPath(); g.arc(p.x + sx, p.y + sy, Math.max(0.4, p.size * (0.35 + 0.65 * t)), 0, TAU); g.fill();
        }
      }
    }
    g.globalAlpha = 1;
  }

  function addFloater(x, y, text, color, big) {
    var life = 0.95;
    var margin = 46;
    floaters.push({
      x: clamp(x, margin, Math.max(margin, W - margin)),
      y: y,
      vy: big ? -62 : -52,
      text: text, color: color,
      life: life, maxLife: life,
      size: (big ? 34 : 27) * clamp(itemScale, 0.9, 1.1),
      big: !!big
    });
  }

  function updateFloaters(dt) {
    for (var i = floaters.length - 1; i >= 0; i--) {
      var f = floaters[i];
      f.life -= dt;
      if (f.life <= 0) { floaters.splice(i, 1); continue; }
      f.y += f.vy * dt;
      f.vy += 30 * dt;
    }
  }

  function drawFloaters(g, sx, sy) {
    for (var i = 0; i < floaters.length; i++) {
      var f = floaters[i];
      var t = clamp(f.life / f.maxLife, 0, 1);
      var age = 1 - t;
      var pop = age < 0.16 ? 0.6 + 0.5 * (age / 0.16) : 1.04 - 0.04 * Math.min(1, (age - 0.16) / 0.14);
      g.save();
      g.globalAlpha = Math.min(1, t * 2.2);
      g.translate(f.x + sx, f.y + sy);
      g.scale(pop, pop);
      g.font = '900 ' + f.size.toFixed(1) + "px 'Arial Rounded MT Bold', 'Trebuchet MS', 'Segoe UI', sans-serif";
      g.textAlign = 'center';
      g.textBaseline = 'middle';
      g.lineJoin = 'round';
      g.strokeStyle = 'rgba(255,255,255,.96)';
      g.lineWidth = f.big ? 7.5 : 6.5;
      g.strokeText(f.text, 0, 0);
      g.fillStyle = f.color;
      g.fillText(f.text, 0, 0);
      g.restore();
    }
    g.globalAlpha = 1;
  }

  /* ============================================================
     CHEER MESSAGES AND SCOREBOARD
     ============================================================ */
  function showCheer(text, color) {
    game.lastCheer = text;
    cheerEl.textContent = text;
    cheerEl.style.color = color || '#D9531E';
    cheerEl.classList.remove('show');
    void cheerEl.offsetWidth; // restart the pop animation
    cheerEl.classList.add('show');
  }
  function clearCheer() {
    cheerEl.classList.remove('show');
    cheerEl.textContent = '';
  }
  function pickCheer(list, last) {
    var m = pick(list);
    if (list.length > 1) {
      var guard = 0;
      while (m === last && guard < 6) { m = pick(list); guard++; }
    }
    return m;
  }

  function comboMultiplier() {
    return game.combo >= COMBO_X3 ? 3 : (game.combo >= COMBO_X2 ? 2 : 1);
  }
  function updateComboHud(pop) {
    var m = comboMultiplier();
    if (m > 1) {
      comboVal.textContent = 'x' + m;
      comboPill.classList.remove('hidden');
      if (pop) {
        comboPill.classList.remove('bump');
        void comboPill.offsetWidth;
        comboPill.classList.add('bump');
      }
    } else {
      comboPill.classList.add('hidden');
      comboPill.classList.remove('bump');
    }
  }
  function resetCombo() {
    if (game.combo === 0) return;
    game.combo = 0;
    updateComboHud(false);
  }

  var slowHudShown = -1;
  function updateSlowHud(pop) {
    if (game.slowTime > 0) {
      var secs = Math.max(1, Math.ceil(game.slowTime));
      if (secs !== slowHudShown) {
        slowHudShown = secs;
        slowVal.textContent = secs + 's';
      }
      slowPill.classList.remove('hidden');
      if (pop) {
        slowPill.classList.remove('bump');
        void slowPill.offsetWidth;
        slowPill.classList.add('bump');
      }
    } else {
      slowHudShown = -1;
      slowPill.classList.add('hidden');
      slowPill.classList.remove('bump');
    }
  }

  var dblHudShown = -1;
  function updateDblHud(pop) {
    if (game.dblTime > 0) {
      var secs = Math.max(1, Math.ceil(game.dblTime));
      if (secs !== dblHudShown) {
        dblHudShown = secs;
        dblVal.textContent = secs + 's';
      }
      dblPill.classList.remove('hidden');
      if (pop) {
        dblPill.classList.remove('bump');
        void dblPill.offsetWidth;
        dblPill.classList.add('bump');
      }
    } else {
      dblHudShown = -1;
      dblPill.classList.add('hidden');
      dblPill.classList.remove('bump');
    }
  }

  /* ---------- Daily mission ---------- */
  var MISSIONS = [
    { id: 'combo', text: 'Build a combo x3 in one game', check: function () { return game.combo >= COMBO_X3; } },
    { id: 'stars', text: 'Catch 3 stars in one game', check: function () { return game.mStars >= 3; } },
    { id: 'fruits', text: 'Catch 12 fruits in one game', check: function () { return game.mFruits >= 12; } },
    { id: 'noboot', text: 'Finish a game with zero boots', check: function () { return false; } }
  ];
  var mission = { def: null, stamp: '', done: false };

  function todayStamp() {
    var d = new Date();
    var mo = d.getMonth() + 1, day = d.getDate();
    return d.getFullYear() + '-' + (mo < 10 ? '0' : '') + mo + '-' + (day < 10 ? '0' : '') + day;
  }
  function loadMission() {
    var d = new Date();
    var dayNum = Math.floor(new Date(d.getFullYear(), d.getMonth(), d.getDate()).getTime() / 86400000);
    mission.def = MISSIONS[((dayNum % MISSIONS.length) + MISSIONS.length) % MISSIONS.length];
    mission.stamp = todayStamp();
    mission.done = false;
    var raw = storageGet(MISSION_KEY);
    if (raw) {
      try {
        var saved = JSON.parse(raw);
        if (saved && saved.stamp === mission.stamp && saved.id === mission.def.id && saved.done) mission.done = true;
      } catch (e) { /* ignore */ }
    }
    updateMissionUi();
  }
  function updateMissionUi() {
    if (!mission.def) return;
    missionText.textContent = mission.def.text;
    missionLine.classList.toggle('done', mission.done);
    missionText.classList.toggle('hidden', mission.done);
    missionDone.classList.toggle('hidden', !mission.done);
  }
  function checkMission(finished) {
    if (!mission.def || mission.done) return;
    var ok = false;
    if (mission.def.id === 'noboot') ok = !!finished && game.mBoots === 0 && game.score > 0;
    else if (!finished) ok = mission.def.check();
    if (!ok) return;
    mission.done = true;
    storageSet(MISSION_KEY, JSON.stringify({ stamp: mission.stamp, id: mission.def.id, done: true }));
    updateMissionUi();
    if (!finished && game.hearts < START_HEARTS) {
      game.hearts++;
      updateHeartsHud(false);
      addFloater(animal.x, yB - 190 * S, '+1 heart', '#D6335A', true);
      showCheer(pickCheer(MISSION_MSGS, game.lastCheer) + ' +1 heart!', '#178F3E');
      playStarSound();
    } else {
      var leveled = addScore(MISSION_BONUS);
      addFloater(animal.x, yB - 190 * S, '+' + MISSION_BONUS, '#1B8A43', true);
      if (finished) showCheer(pickCheer(MISSION_MSGS, game.lastCheer), '#178F3E');
      else showCheer(pickCheer(MISSION_MSGS, game.lastCheer) + ' +' + MISSION_BONUS + '!', '#178F3E');
      playStarSound();
      if (leveled) {
        playLevelUp(0.16);
        spawnItem('star');
        if (game.spawnTimer > baseSpawnDelay()) game.spawnTimer = baseSpawnDelay();
      }
    }
  }

  function updateScoreHud(bump) {
    scoreVal.textContent = String(game.score);
    if (bump) {
      scorePill.classList.remove('bump');
      void scorePill.offsetWidth;
      scorePill.classList.add('bump');
    }
  }

  function updateHeartsHud(animate) {
    for (var i = 0; i < heartEls.length; i++) {
      var el = heartEls[i];
      var lost = i >= game.hearts;
      if (!lost) {
        el.classList.remove('lost', 'breaking');
      } else if (animate && !el.classList.contains('lost')) {
        el.classList.remove('breaking');
        void el.offsetWidth;
        el.classList.add('lost', 'breaking');
        (function (node) {
          window.setTimeout(function () { node.classList.remove('breaking'); }, 520);
        })(el);
      } else {
        el.classList.add('lost');
      }
    }
    heartsEl.setAttribute('aria-label', 'Hearts left: ' + game.hearts);
  }

  function addScore(pts) {
    game.score += pts;
    var newLevel = Math.min(MAX_LEVEL, Math.floor(game.score / 100));
    var leveled = newLevel > game.level;
    if (leveled) game.level = newLevel;
    updateScoreHud(true);
    return leveled;
  }

  /* ============================================================
     GAME RULES
     ============================================================ */
  function currentFallSpeed() {
    // screen heights per second: slow at first, then a little faster per level
    return Math.min(0.614, 0.31 + 0.038 * game.level);
  }
  function baseSpawnDelay() {
    return Math.max(0.5, 1.12 - 0.07 * game.level);
  }
  function nextSpawnDelay() {
    return baseSpawnDelay() * (0.9 + Math.random() * 0.2);
  }

  /* ---------- Slow-time power-up (level 3 and up) ---------- */
  function updateClockSpawn(dt) {
    if (game.level < SLOW_LEVEL) return;
    game.slowTimer -= dt;
    if (game.slowTimer > 0) return;
    game.slowTimer = rand(SLOW_EVERY_MIN, SLOW_EVERY_MAX) - Math.min(6, game.level * 0.5);
    if (game.slowTime > 0 || items.length >= 8) { game.slowTimer = 2; return; }
    for (var i = 0; i < items.length; i++) {
      if (items[i].type === 'clock') { game.slowTimer = 2; return; }
    }
    spawnItem('clock');
  }

  /* ---------- Golden fruit, shield and double points ---------- */
  function hasItemType(type) {
    for (var i = 0; i < items.length; i++) if (items[i].type === type) return true;
    return false;
  }
  function updateSpecialSpawns(dt) {
    if (game.level >= GOLD_LEVEL) {
      game.goldTimer -= dt;
      if (game.goldTimer <= 0) {
        if (hasItemType('gold') || items.length >= 8) { game.goldTimer = 2; }
        else { game.goldTimer = rand(GOLD_EVERY_MIN, GOLD_EVERY_MAX); spawnItem('gold'); }
      }
    }
    if (game.level >= SHIELD_LEVEL) {
      game.shieldTimer -= dt;
      if (game.shieldTimer <= 0) {
        if (game.shield || hasItemType('shield') || items.length >= 8) { game.shieldTimer = 2; }
        else { game.shieldTimer = rand(SHIELD_EVERY_MIN, SHIELD_EVERY_MAX); spawnItem('shield'); }
      }
    }
    if (game.level >= DBL_LEVEL) {
      game.dblTimer -= dt;
      if (game.dblTimer <= 0) {
        if (game.dblTime > 0 || hasItemType('dbl') || items.length >= 8) { game.dblTimer = 2; }
        else { game.dblTimer = rand(DBL_EVERY_MIN, DBL_EVERY_MAX); spawnItem('dbl'); }
      }
    }
  }

  /* ---------- Wind gusts (level 2 and up) ---------- */
  function updateWind(dt) {
    if (game.level < WIND_LEVEL) { game.windTime = 0; return; }
    if (game.windTime > 0) {
      game.windTime = Math.max(0, game.windTime - dt);
      return;
    }
    game.windTimer -= dt;
    if (game.windTimer <= 0) {
      game.windTime = game.windDur;
      game.windDir = Math.random() < 0.5 ? -1 : 1;
      game.windTimer = rand(8, 13) - Math.min(4, game.level * 0.4);
      showCheer(game.windDir < 0 ? 'Windy! Hold on!' : 'Whoosh! A gust!', '#1F72C8');
    }
  }
  function windStrength() {
    if (game.windTime <= 0) return 0;
    var k = Math.sin((1 - game.windTime / game.windDur) * Math.PI);
    return game.windDir * (110 + game.level * 22) * k;
  }

  function spawnItem(forced) {
    var R0 = 21 * itemScale;
    var type, fruit = null;

    if (forced === 'star') {
      type = 'star';
    } else if (forced === 'clock') {
      type = 'clock';
    } else if (forced === 'gold') {
      type = 'gold';
    } else if (forced === 'shield') {
      type = 'shield';
    } else if (forced === 'dbl') {
      type = 'dbl';
    } else if (game.itemsSpawned < 2) {
      // the first two things are always fruit, so the game starts kindly
      type = 'fruit'; fruit = pick(FRUIT_KINDS);
    } else if (game.starPity >= 8) {
      type = 'star';
    } else {
      var roll = Math.random();
      var pStar = 0.085;
      var pBomb = game.level >= BOMB_LEVEL ? 0.055 : 0;
      var pBoot = Math.min(0.21, 0.16 + game.level * 0.006);
      if (roll < pStar) {
        type = 'star';
      } else if (roll < pStar + pBomb) {
        if (game.bootsInRow >= 2 || hasItemType('bomb')) { type = 'fruit'; fruit = pick(FRUIT_KINDS); }
        else type = 'bomb';
      } else if (roll < pStar + pBomb + pBoot) {
        if (game.bootsInRow >= 2) { type = 'fruit'; fruit = pick(FRUIT_KINDS); }
        else type = 'boot';
      } else {
        type = 'fruit'; fruit = pick(FRUIT_KINDS);
      }
    }

    if (type === 'star' || type === 'gold') { game.starPity = 0; game.bootsInRow = 0; }
    else if (type === 'boot' || type === 'bomb') { game.starPity++; game.bootsInRow++; }
    else if (type === 'clock' || type === 'shield' || type === 'dbl') { /* these keep the fruit pattern going */ }
    else { game.starPity++; game.bootsInRow = 0; }
    game.itemsSpawned++;

    var r = (type === 'fruit') ? R0 : (type === 'bomb' ? R0 * 1.04 : R0 * 1.06);
    var pad = Math.max(r + 8, Math.min(W * 0.09, 46));
    pad = Math.min(pad, W * 0.32);
    var lo = pad;
    var hi = Math.max(pad + 1, W - pad);
    var x = rand(lo, hi);
    for (var tries = 0; tries < 12; tries++) {
      x = rand(lo, hi);
      var tooClose = false;
      for (var i = 0; i < items.length; i++) {
        var o = items[i];
        if (o.y < 120 && Math.abs(o.x - x) < (o.r + r) * 1.55) { tooClose = true; break; }
      }
      if (!tooClose) break;
    }

    items.push({
      type: type, fruit: fruit, x: x, y: -r - 16, prevY: -r - 16, r: r,
      speedMul: rand(0.97, 1.03), phase: rand(0, TAU), rot: rand(-0.16, 0.16),
      resolved: false, life: 0
    });
  }

  function startShake(dur, mag) {
    if (reduceMotion) return;
    game.shakeDuration = dur;
    game.shakeTime = dur;
    game.shakeMag = mag;
  }

  function getBobUnit() {
    var idle = Math.sin(time * 2.3) * 1.5;
    var lift = 0;
    if (animal.bounce > 0) {
      var p = clamp(1 - animal.bounce / BOUNCE_DUR, 0, 1);
      lift = Math.sin(p * Math.PI) * 8.5;
    }
    return idle - lift;
  }
  function getRimY() {
    return rimBaseY + getBobUnit() * S;
  }

  function updateBlink(dt) {
    if (animal.blink > 0) { animal.blink = Math.max(0, animal.blink - dt); return; }
    animal.blinkTimer -= dt;
    if (animal.blinkTimer <= 0) {
      animal.blink = 0.13;
      animal.blinkTimer = rand(2.2, 5.2);
    }
  }

  function handleCatch(it, rimY) {
    var cy = rimY - 2 * S;
    animal.bounce = BOUNCE_DUR;

    if (it.type === 'boot') {
      catchBoot(it.x, cy);
      return;
    }
    if (it.type === 'bomb') {
      catchBomb(it, cy);
      return;
    }
    if (it.type === 'clock') {
      catchClock(it, cy);
      return;
    }
    if (it.type === 'shield') {
      catchShield(it, cy);
      return;
    }
    if (it.type === 'dbl') {
      catchDouble(it, cy);
      return;
    }

    animal.hurt = 0;
    animal.happy = 0.95;
    var leveled = false;

    game.combo++;
    if (game.combo > game.bestCombo) {
      game.bestCombo = game.combo;
      storageSet(COMBO_KEY, String(game.bestCombo));
    }
    var mult = comboMultiplier();
    var dbl = game.dblTime > 0 ? 2 : 1;
    var pts;

    if (it.type === 'star') {
      game.mStars++;
      addSparkles(it.x, cy, 22, ['#FFD23F', '#FFE87A', '#FFFFFF', '#FFB52E', '#FFF2B0'], true);
      addRing(it.x, cy, '#FFD23F', 56 * itemScale, 0.46);
      addRing(it.x, cy, '#FFFFFF', 34 * itemScale, 0.34);
      pts = 50 * mult * dbl;
      addFloater(it.x, cy - 18 * S, '+' + pts, '#C98600', true);
      leveled = addScore(pts);
      playStarSound();
    } else if (it.type === 'gold') {
      game.mFruits++;
      addSparkles(it.x, cy, 24, ['#FFC928', '#FFF2B0', '#FFFFFF', '#FFD23F', '#FFE87A'], true);
      addRing(it.x, cy, '#FFC928', 58 * itemScale, 0.48);
      addRing(it.x, cy, '#FFFFFF', 34 * itemScale, 0.34);
      pts = 50 * mult * dbl;
      addFloater(it.x, cy - 18 * S, '+' + pts, '#C98600', true);
      leveled = addScore(pts);
      playStarSound();
    } else {
      game.mFruits++;
      var cols = FRUIT_COLORS[it.fruit] || ['#FFD23F', '#FFF2B0'];
      addSparkles(it.x, cy, 11, [cols[0], cols[1], '#FFFFFF', '#FFE87A'], false);
      addRing(it.x, cy, cols[0], 36 * itemScale, 0.34);
      pts = 10 * mult * dbl;
      addFloater(it.x, cy - 14 * S, '+' + pts, '#1B8A43', false);
      leveled = addScore(pts);
      playCatchSound(game.combo);
    }
    updateComboHud(game.combo === COMBO_X2 || game.combo === COMBO_X3);

    if (leveled) {
      addSparkles(it.x, cy, 10, ['#4FC3F7', '#FFD23F', '#FFFFFF', '#7FE08A'], false);
      playLevelUp(0.14);
      var li = clamp(game.level - 1, 0, LEVEL_MSGS.length - 1);
      showCheer(LEVEL_MSGS[li], '#1F72C8');
      // one bonus star drops right after each speed-up
      spawnItem('star');
      // start the next item a little sooner after a speed-up
      if (game.spawnTimer > baseSpawnDelay()) game.spawnTimer = baseSpawnDelay();
    } else if (game.combo === COMBO_X2) {
      showCheer('Combo x2! Keep going!', '#C98600');
    } else if (game.combo === COMBO_X3) {
      showCheer('Mega combo x3!', '#C98600');
    } else if (it.type === 'star') {
      showCheer(pickCheer(STAR_MSGS, game.lastCheer), '#B57400');
    } else if (it.type === 'gold') {
      showCheer(pickCheer(GOLD_MSGS, game.lastCheer), '#B57400');
    } else {
      showCheer(pickCheer(FRUIT_MSGS, game.lastCheer), '#D9531E');
    }

    checkMission(false);
  }

  function catchClock(it, cy) {
    animal.hurt = 0;
    animal.happy = 0.95;
    game.slowTime = SLOW_DUR;
    game.slowDur = SLOW_DUR;
    addSparkles(it.x, cy, 18, ['#7FE0FF', '#FFFFFF', '#4FC3F7', '#C7F3FF'], true);
    addRing(it.x, cy, '#4FC3F7', 54 * itemScale, 0.46);
    addRing(it.x, cy, '#FFFFFF', 30 * itemScale, 0.34);
    addFloater(it.x, cy - 16 * S, 'Slow!', '#1F72C8', true);
    playSlowSound();
    showCheer('Slow time! ' + SLOW_DUR + ' seconds!', '#1F72C8');
    updateSlowHud(true);
  }

  function catchShield(it, cy) {
    animal.hurt = 0;
    animal.happy = 0.95;
    game.shield = true;
    addSparkles(it.x, cy, 20, ['#7FE0FF', '#FFFFFF', '#4FC3F7', '#C7F3FF'], true);
    addRing(it.x, cy, '#4FC3F7', 56 * itemScale, 0.46);
    addRing(it.x, cy, '#FFFFFF', 32 * itemScale, 0.34);
    addFloater(it.x, cy - 16 * S, 'Shield!', '#1F72C8', true);
    playPowerSound();
    showCheer('Shield on! One save!', '#1F72C8');
  }

  function catchDouble(it, cy) {
    animal.hurt = 0;
    animal.happy = 0.95;
    game.dblTime = DBL_DUR;
    game.dblDur = DBL_DUR;
    addSparkles(it.x, cy, 20, ['#D7A6F5', '#FFFFFF', '#A55AD6', '#F0DCFF'], true);
    addRing(it.x, cy, '#A55AD6', 56 * itemScale, 0.46);
    addRing(it.x, cy, '#FFFFFF', 32 * itemScale, 0.34);
    addFloater(it.x, cy - 16 * S, 'Double!', '#8E44AD', true);
    playPowerSound();
    showCheer('Double points! ' + DBL_DUR + ' seconds!', '#8E44AD');
    updateDblHud(true);
  }

  function breakShield(cx, cy, msg) {
    game.shield = false;
    addSparkles(cx, cy, 20, ['#7FE0FF', '#FFFFFF', '#4FC3F7', '#C7F3FF'], true);
    addRing(cx, cy, '#4FC3F7', 54 * itemScale, 0.44);
    addFloater(cx, cy - 16 * S, 'Saved!', '#1F72C8', true);
    playPowerSound();
    showCheer(msg, '#1F72C8');
  }

  function loseHeart() {
    game.hearts = Math.max(0, game.hearts - 1);
    updateHeartsHud(true);
    if (game.hearts <= 0) {
      keys.left = false; keys.right = false;
      animal.dragging = false; animal.pointerId = null;
      game.dyingTimer = 0.8;
      setState(DYING);
    }
  }

  function catchBoot(cx, cy) {
    if (game.shield) {
      breakShield(cx, cy, 'Shield saved you!');
      return;
    }
    animal.happy = 0;
    animal.hurt = 0.95;
    resetCombo();
    game.mBoots++;
    addDirt(cx, cy);
    addRing(cx, cy, '#A17C55', 40 * itemScale, 0.32);
    playBootSound();
    startShake(0.38, 6 * S + 3);
    showCheer(pickCheer(BOOT_MSGS, game.lastCheer), '#855426');
    loseHeart();
  }

  function catchBomb(it, cy) {
    if (game.shield) {
      breakShield(it.x, cy, 'Shield saved you!');
      return;
    }
    animal.happy = 0;
    animal.hurt = 0.95;
    resetCombo();
    addSparkles(it.x, cy, 20, ['#FF7043', '#FFD23F', '#8B8B8B', '#3B3B4A'], true);
    addRing(it.x, cy, '#FF7043', 48 * itemScale, 0.36);
    playBoomSound();
    startShake(0.42, 7 * S + 3);
    var leveled = addScore(30);
    addFloater(it.x, cy - 16 * S, '+30', '#1B8A43', false);
    loseHeart();
    if (state === DYING) return;
    if (leveled) {
      var li = clamp(game.level - 1, 0, LEVEL_MSGS.length - 1);
      showCheer(LEVEL_MSGS[li], '#1F72C8');
      playLevelUp(0.14);
      spawnItem('star');
      if (game.spawnTimer > baseSpawnDelay()) game.spawnTimer = baseSpawnDelay();
    } else {
      showCheer(pickCheer(BOMB_MSGS, game.lastCheer), '#B23A1E');
    }
  }

  function updateGame(dt) {
    animal.happy = Math.max(0, animal.happy - dt);
    animal.hurt = Math.max(0, animal.hurt - dt);
    animal.bounce = Math.max(0, animal.bounce - dt);
    if (game.shakeTime > 0) game.shakeTime = Math.max(0, game.shakeTime - dt);
    updateBlink(dt);

    // Move the bear with the arrow keys or with a dragged finger / mouse
    var oldX = animal.x;
    var minX = halfW;
    var maxX = Math.max(halfW, W - halfW);
    if (animal.dragging) {
      var target = clamp(animal.targetX, minX, maxX);
      var k = 1 - Math.exp(-dt * 22);
      animal.x += (target - animal.x) * k;
      if (Math.abs(target - animal.x) < 0.3) animal.x = target;
    } else {
      var dir = 0;
      if (keys.left) dir -= 1;
      if (keys.right) dir += 1;
      if (dir !== 0) animal.x += dir * Math.max(520, W * 0.95) * dt;
    }
    animal.x = clamp(animal.x, minX, maxX);
    if (!animal.dragging) animal.targetX = animal.x;
    animal.targetX = clamp(animal.targetX, minX, maxX);
    var instV = dt > 0 ? (animal.x - oldX) / dt : 0;
    animal.vx += (instV - animal.vx) * Math.min(1, dt * 14);

    // Slow-time and double-points timers (real time, not slowed time)
    if (game.slowTime > 0) game.slowTime = Math.max(0, game.slowTime - dt);
    if (game.slowTime > 0 || slowHudShown >= 0) updateSlowHud();
    var slowK = game.slowTime > 0 ? SLOW_FACTOR : 1;
    if (game.dblTime > 0) game.dblTime = Math.max(0, game.dblTime - dt);
    if (game.dblTime > 0 || dblHudShown >= 0) updateDblHud();

    // New scenery every two levels
    var th = Math.min(THEMES.length - 1, Math.floor(game.level / 2));
    if (th !== themeIndex) applyTheme(th);

    // Spawn new falling things (spawns also slow down in slow time)
    updateClockSpawn(dt);
    updateSpecialSpawns(dt);
    game.spawnTimer -= dt * slowK;
    if (game.spawnTimer <= 0 && items.length < 9) {
      spawnItem();
      game.spawnTimer = nextSpawnDelay();
    }

    // Wind gusts push the items sideways
    updateWind(dt);
    var windV = windStrength() * dt * slowK;

    // Move items and check the basket rim
    var rimY = getRimY();
    var fallPx = currentFallSpeed() * H;
    for (var i = items.length - 1; i >= 0; i--) {
      var it = items[i];
      it.prevY = it.y;
      if (it.type === 'gold') it.y += GOLD_SPEED * H * dt * slowK;
      else it.y += fallPx * it.speedMul * dt * slowK;
      if (windV) {
        it.x = clamp(it.x + windV * it.speedMul, it.r + 4, Math.max(it.r + 4, W - it.r - 4));
      }
      it.life += dt;

      if (!it.resolved && it.prevY < rimY && it.y >= rimY) {
        it.resolved = true;
        var dx = Math.abs(it.x - animal.x);
        if (dx <= 50 * S + it.r * 0.25) {
          items.splice(i, 1);
          handleCatch(it, rimY);
          if (state !== PLAYING) break;
          continue;
        }
      }
      if (it.y - it.r > H + 12) {
        // only a missed fruit or star breaks the combo
        if (it.type === 'fruit' || it.type === 'star') resetCombo();
        items.splice(i, 1);
      }
    }

    updateParticles(dt);
    updateFloaters(dt);
  }

  function updateDying(dt) {
    game.dyingTimer -= dt;
    animal.hurt = Math.max(0, animal.hurt - dt);
    animal.bounce = Math.max(0, animal.bounce - dt);
    if (game.shakeTime > 0) game.shakeTime = Math.max(0, game.shakeTime - dt);
    animal.vx *= Math.pow(0.02, dt);
    updateParticles(dt);
    updateFloaters(dt);
    if (game.dyingTimer <= 0) endGame();
  }

  /* ============================================================
     DRAWING THE CURRENT FRAME
     ============================================================ */
  function drawItem(g, it, sx, sy) {
    var sway = Math.sin(time * 2.2 + it.phase) * 2.2;
    var x = it.x + sway + sx;
    var y = it.y + sy;
    if (it.type === 'star') {
      drawStar(g, x, y, it.r * 1.06, Math.sin(time * 2.4 + it.phase) * 0.22);
    } else if (it.type === 'clock') {
      drawClock(g, x, y, it.r * 1.08, Math.sin(time * 2.2 + it.phase) * 0.1);
    } else if (it.type === 'gold') {
      var pulse = 1 + Math.sin(time * 6 + it.phase) * 0.05;
      drawGold(g, x, y, it.r * 1.12 * pulse, Math.sin(time * 2.4 + it.phase) * 0.12);
    } else if (it.type === 'shield') {
      drawShield(g, x, y, it.r * 1.08, Math.sin(time * 2.2 + it.phase) * 0.1);
    } else if (it.type === 'dbl') {
      drawDbl(g, x, y, it.r * 1.06, Math.sin(time * 2.2 + it.phase) * 0.1);
    } else if (it.type === 'bomb') {
      drawBomb(g, x, y, it.r * 1.07, Math.sin(time * 3.0 + it.phase) * 0.16);
    } else if (it.type === 'boot') {
      drawBoot(g, x, y, it.r * 1.07, Math.sin(time * 2.8 + it.phase) * 0.12 - 0.05);
    } else {
      drawFruit(g, it.fruit, x, y, it.r, it.rot + Math.sin(time * 2.6 + it.phase) * 0.1);
    }
  }

  function drawShieldBubble(g, sx, sy) {
    if (!game.shield) return;
    var cx = animal.x + sx;
    var cy = yB + sy - 78 * S;
    var r = 104 * S;
    var pulse = 1 + Math.sin(time * 4) * 0.03;
    g.save();
    g.translate(cx, cy);
    g.scale(pulse, pulse);
    g.beginPath(); g.arc(0, 0, r, 0, TAU);
    g.fillStyle = 'rgba(120,215,255,.16)'; g.fill();
    g.strokeStyle = 'rgba(255,255,255,.85)'; g.lineWidth = Math.max(3, 4.5 * S); g.stroke();
    g.strokeStyle = 'rgba(79,195,247,.75)'; g.lineWidth = Math.max(1.5, 2.2 * S);
    g.beginPath(); g.arc(0, 0, r - 5 * S, 0, TAU); g.stroke();
    g.strokeStyle = 'rgba(255,255,255,.8)'; g.lineWidth = Math.max(2, 3.2 * S); g.lineCap = 'round';
    g.beginPath(); g.arc(0, 0, r * 0.8, Math.PI * 1.12, Math.PI * 1.42); g.stroke();
    g.restore();
  }

  function drawWind(g) {
    if (game.windTime <= 0) return;
    var k = Math.sin((1 - game.windTime / game.windDur) * Math.PI);
    if (k <= 0.02) return;
    var dir = game.windDir;
    g.save();
    g.strokeStyle = 'rgba(255,255,255,' + (0.55 * k).toFixed(3) + ')';
    g.lineWidth = 3;
    g.lineCap = 'round';
    for (var i = 0; i < 6; i++) {
      var ph = (time * (1.6 + i * 0.13) + i * 0.17) % 1;
      var y = H * (0.12 + i * 0.13);
      var x = dir > 0 ? -80 + ph * (W + 160) : W + 80 - ph * (W + 160);
      var len = 46 + (i % 3) * 18;
      g.beginPath();
      g.moveTo(x, y);
      g.quadraticCurveTo(x + dir * len * 0.5, y - 10, x + dir * len, y);
      g.stroke();
    }
    g.restore();
  }

  function draw() {
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    ctx.globalAlpha = 1;
    ctx.drawImage(bgCanvas, 0, 0, W, H);
    drawClouds(ctx);
    drawWind(ctx);

    // small friendly shake when a muddy boot lands in the basket
    var sx = 0, sy = 0;
    if (game.shakeTime > 0) {
      var k = clamp(game.shakeTime / game.shakeDuration, 0, 1);
      var mag = game.shakeMag * k;
      sx = (Math.random() * 2 - 1) * mag;
      sy = (Math.random() * 2 - 1) * mag * 0.65;
    }

    // soft shadow under the bear
    ctx.save();
    ctx.translate(animal.x + sx, yB + sy);
    ctx.scale(S, S);
    ctx.fillStyle = 'rgba(30,75,38,.22)';
    ctx.beginPath(); ctx.ellipse(0, 1, 72, 9, 0, 0, TAU); ctx.fill();
    ctx.restore();

    // the bear, basket and paws
    var bob = getBobUnit();
    var speedRef = Math.max(1, W * 0.85);
    var lean = clamp(animal.vx / speedRef, -1, 1) * 0.07;
    if (animal.hurt > 0) lean += Math.sin(time * 36) * 0.035 * clamp(animal.hurt / 0.95, 0, 1);
    ctx.save();
    ctx.translate(animal.x + sx, yB + sy + bob * S);
    ctx.scale(S, S);
    drawBearBack(ctx, lean);
    drawBasket(ctx);
    drawPaws(ctx);
    ctx.restore();

    // shield bubble around the bear while the shield is on
    drawShieldBubble(ctx, sx, sy);

    // falling items are in front, so they are always easy to see
    for (var i = 0; i < items.length; i++) drawItem(ctx, items[i], sx, sy);

    drawParticles(ctx, sx, sy);
    drawFloaters(ctx, sx, sy);

    // cool blue wash while time is slowed
    if (game.slowTime > 0) {
      var kIn = clamp((game.slowDur - game.slowTime) / 0.2, 0, 1);
      var kOut = clamp(game.slowTime / 0.4, 0, 1);
      var wash = Math.min(kIn, kOut);
      if (wash > 0) {
        ctx.fillStyle = 'rgba(110,196,255,' + (0.16 * wash).toFixed(3) + ')';
        ctx.fillRect(-20, -20, W + 40, H + 40);
      }
    }
  }

  /* ============================================================
     SCREENS AND STATE
     ============================================================ */
  function refreshStartBest() {
    if (game.best > 0) {
      startBestVal.textContent = String(game.best);
      startBest.classList.remove('hidden');
    } else {
      startBest.classList.add('hidden');
    }
    if (game.bestCombo > 0) {
      startComboVal.textContent = String(game.bestCombo);
      startCombo.classList.remove('hidden');
    } else {
      startCombo.classList.add('hidden');
    }
  }

  function setState(next) {
    state = next;
    document.body.setAttribute('data-state', next);
    startScreen.classList.toggle('hidden', next !== START);
    pauseScreen.classList.toggle('hidden', next !== PAUSED);
    overScreen.classList.toggle('hidden', next !== OVER);
    var paused = (next === PAUSED);
    pauseBtn.classList.toggle('is-paused', paused);
    pauseBtn.setAttribute('aria-label', paused ? 'Resume game' : 'Pause game');
    pauseBtn.title = paused ? 'Resume' : 'Pause';
    if (next === START) refreshStartBest();
  }

  function focusSoon(el) {
    window.setTimeout(function () {
      if (!el) return;
      var overlay = el.closest ? el.closest('.overlay') : null;
      if (overlay && overlay.classList.contains('hidden')) return;
      try { el.focus({ preventScroll: true }); }
      catch (e) { try { el.focus(); } catch (e2) { /* ignore */ } }
    }, 50);
  }

  function blurActive() {
    try {
      if (document.activeElement && document.activeElement !== document.body && document.activeElement.blur) document.activeElement.blur();
    } catch (e) { /* ignore */ }
  }

  function resetGame() {
    game.score = 0;
    game.hearts = START_HEARTS;
    game.level = 0;
    game.itemsSpawned = 0;
    game.bootsInRow = 0;
    game.starPity = 0;
    game.spawnTimer = 0.5;
    game.dyingTimer = 0;
    game.shakeTime = 0;
    game.shakeMag = 0;
    game.newBest = false;
    game.lastCheer = '';
    game.combo = 0;
    game.windTimer = 9;
    game.windTime = 0;
    game.slowTime = 0;
    game.slowTimer = 12;
    game.dblTime = 0;
    game.dblTimer = 14;
    game.shield = false;
    game.goldTimer = 12;
    game.shieldTimer = 16;
    game.mStars = 0;
    game.mFruits = 0;
    game.mBoots = 0;
    items.length = 0;
    particles.length = 0;
    floaters.length = 0;
    animal.x = W / 2;
    animal.targetX = W / 2;
    animal.vx = 0;
    animal.bounce = 0;
    animal.happy = 0;
    animal.hurt = 0;
    animal.blink = 0;
    animal.blinkTimer = 2.2;
    animal.dragging = false;
    animal.pointerId = null;
    keys.left = false; keys.right = false;
    applyTheme(0);
    updateScoreHud(false);
    updateHeartsHud(false);
    updateComboHud(false);
    updateSlowHud(false);
    updateDblHud(false);
    clearCheer();
  }

  function startGame() {
    ensureAudio();
    blurActive();
    resetGame();
    setState(PLAYING);
    playStart();
  }

  function pauseGame() {
    if (state !== PLAYING) return;
    keys.left = false; keys.right = false;
    animal.dragging = false;
    animal.pointerId = null;
    setState(PAUSED);
    focusSoon(resumeBtn);
  }

  function resumeGame() {
    if (state !== PAUSED) return;
    ensureAudio();
    blurActive();
    setState(PLAYING);
    playClick();
  }

  function goHome() {
    items.length = 0;
    particles.length = 0;
    floaters.length = 0;
    game.score = 0;
    game.hearts = START_HEARTS;
    game.level = 0;
    game.dyingTimer = 0;
    game.shakeTime = 0;
    game.lastCheer = '';
    game.combo = 0;
    game.windTimer = 9;
    game.windTime = 0;
    game.slowTime = 0;
    game.slowTimer = 12;
    game.dblTime = 0;
    game.shield = false;
    game.mStars = 0;
    game.mFruits = 0;
    game.mBoots = 0;
    animal.x = W / 2;
    animal.targetX = W / 2;
    animal.vx = 0;
    animal.bounce = 0;
    animal.happy = 0;
    animal.hurt = 0;
    animal.dragging = false;
    animal.pointerId = null;
    keys.left = false; keys.right = false;
    applyTheme(0);
    updateScoreHud(false);
    updateHeartsHud(false);
    updateComboHud(false);
    updateSlowHud(false);
    updateDblHud(false);
    clearCheer();
    setState(START);
    playClick();
    focusSoon(playBtn);
  }

  function endGame() {
    var missionWasDone = mission.done;
    checkMission(true);
    var missionJustDone = !missionWasDone && mission.done;
    game.newBest = game.score > game.best;
    if (game.newBest) {
      game.best = game.score;
      storageSet(BEST_KEY, String(game.best));
    }
    finalScoreEl.textContent = String(game.score);
    bestScoreEl.textContent = String(game.best);
    var showNew = game.newBest && game.score > 0;
    newBestEl.classList.toggle('hidden', !showNew);
    if (missionJustDone) overMsgEl.textContent = 'Mission complete! Great game!';
    else if (game.score >= 500) overMsgEl.textContent = 'Wow! What a fantastic game!';
    else if (game.score >= 200) overMsgEl.textContent = 'Great catching today!';
    else if (game.score > 0) overMsgEl.textContent = 'Nice work! You are getting better!';
    else overMsgEl.textContent = 'Good try! You can do it!';

    items.length = 0;
    particles.length = 0;
    floaters.length = 0;
    game.combo = 0;
    game.windTime = 0;
    game.slowTime = 0;
    game.dblTime = 0;
    game.shield = false;
    updateComboHud(false);
    updateSlowHud(false);
    updateDblHud(false);
    clearCheer();
    setState(OVER);
    playGameOverSound();
    focusSoon(playAgainBtn);
  }

  /* ============================================================
     INPUT: KEYS, POINTER / TOUCH, BUTTONS
     ============================================================ */
  function clampX(v) {
    return clamp(v, halfW, Math.max(halfW, W - halfW));
  }

  canvas.addEventListener('pointerdown', function (e) {
    if (state !== PLAYING) return;
    if (e.pointerType === 'mouse' && e.button !== 0) return;
    e.preventDefault();
    animal.dragging = true;
    animal.pointerId = e.pointerId;
    keys.left = false; keys.right = false;
    animal.targetX = clampX(e.clientX);
    try { if (canvas.setPointerCapture) canvas.setPointerCapture(e.pointerId); } catch (err) { /* ignore */ }
  });

  canvas.addEventListener('pointermove', function (e) {
    if (!animal.dragging || e.pointerId !== animal.pointerId || state !== PLAYING) return;
    e.preventDefault();
    animal.targetX = clampX(e.clientX);
  });

  function endPointer(e) {
    if (!animal.dragging) return;
    if (animal.pointerId !== null && e.pointerId !== animal.pointerId) return;
    animal.dragging = false;
    animal.pointerId = null;
    animal.targetX = animal.x;
  }
  canvas.addEventListener('pointerup', endPointer);
  canvas.addEventListener('pointercancel', endPointer);
  canvas.addEventListener('lostpointercapture', endPointer);
  canvas.addEventListener('contextmenu', function (e) { e.preventDefault(); });

  window.addEventListener('keydown', function (e) {
    var code = e.code || '';
    var key = e.key || '';
    var isLeft = code === 'ArrowLeft' || code === 'KeyA' || key === 'ArrowLeft' || key === 'a' || key === 'A';
    var isRight = code === 'ArrowRight' || code === 'KeyD' || key === 'ArrowRight' || key === 'd' || key === 'D';
    if (isLeft) {
      keys.left = true;
      if (state === PLAYING) { e.preventDefault(); animal.dragging = false; animal.pointerId = null; }
      return;
    }
    if (isRight) {
      keys.right = true;
      if (state === PLAYING) { e.preventDefault(); animal.dragging = false; animal.pointerId = null; }
      return;
    }
    if (code === 'KeyP' || code === 'Escape' || key === 'p' || key === 'P' || key === 'Escape') {
      if (state === PLAYING) { e.preventDefault(); pauseGame(); }
      else if (state === PAUSED) { e.preventDefault(); resumeGame(); }
      return;
    }
    if (code === 'Enter' || code === 'NumpadEnter') {
      var tag = (e.target && e.target.tagName) ? String(e.target.tagName).toUpperCase() : '';
      if ((state === START || state === OVER) && tag !== 'BUTTON') {
        e.preventDefault();
        startGame();
      }
    }
  });

  window.addEventListener('keyup', function (e) {
    var code = e.code || '';
    var key = e.key || '';
    if (code === 'ArrowLeft' || code === 'KeyA' || key === 'ArrowLeft' || key === 'a' || key === 'A') keys.left = false;
    if (code === 'ArrowRight' || code === 'KeyD' || key === 'ArrowRight' || key === 'd' || key === 'D') keys.right = false;
  });

  window.addEventListener('blur', function () {
    keys.left = false; keys.right = false;
  });

  document.addEventListener('visibilitychange', function () {
    keys.left = false; keys.right = false;
    if (document.hidden && state === PLAYING) pauseGame();
  });

  playBtn.addEventListener('click', startGame);
  playAgainBtn.addEventListener('click', startGame);
  inviteBtn.addEventListener('click', inviteFriend);
  restartBtn.addEventListener('click', startGame);
  resumeBtn.addEventListener('click', resumeGame);
  homeBtn.addEventListener('click', goHome);
  muteBtn.addEventListener('click', toggleMute);
  pauseBtn.addEventListener('click', function () {
    if (state === PLAYING) pauseGame();
    else if (state === PAUSED) resumeGame();
  });

  /* ============================================================
     INVITE A FRIEND
     ============================================================ */
  function setInviteMsg(text, isError) {
    inviteMsg.textContent = text;
    inviteMsg.classList.toggle('error', !!isError);
  }

  function getShareUrl() {
    var proto = location.protocol;
    if (proto !== 'http:' && proto !== 'https:') return '';
    return location.href.split('#')[0].split('?')[0];
  }

  function buildInviteText(url) {
    var beat = game.best > 0
      ? ' I scored ' + game.best + ' points. Can you beat me?'
      : ' Can you beat my score?';
    return 'Come and play Fruit Catch Friends with me!' + beat + (url ? ' ' + url : '');
  }

  function copyInviteText(text) {
    if (navigator.clipboard && navigator.clipboard.writeText) {
      return navigator.clipboard.writeText(text).then(function () { return true; }, function () { return legacyCopy(text); });
    }
    return Promise.resolve(legacyCopy(text));
  }

  function legacyCopy(text) {
    try {
      var box = document.createElement('textarea');
      box.value = text;
      box.setAttribute('readonly', '');
      box.style.position = 'fixed';
      box.style.top = '-1000px';
      box.style.opacity = '0';
      document.body.appendChild(box);
      box.select();
      var ok = document.execCommand('copy');
      document.body.removeChild(box);
      return !!ok;
    } catch (e) { return false; }
  }

  function inviteFriend() {
    var url = getShareUrl();
    if (!url) {
      setInviteMsg('To share and invite friends, upload the game to a website first.', true);
      return;
    }
    var text = buildInviteText(url);
    if (navigator.share) {
      navigator.share({ title: 'Fruit Catch Friends', text: text, url: url }).then(function () {
        setInviteMsg('Thanks for inviting a friend!', false);
      }, function (err) {
        if (err && err.name === 'AbortError') return;
        copyInviteText(text).then(function (ok) {
          if (ok) setInviteMsg('Link copied! Send it to a friend.', false);
          else setInviteMsg('Could not share. Copy this link: ' + url, true);
        });
      });
      return;
    }
    copyInviteText(text).then(function (ok) {
      if (ok) setInviteMsg('Link copied! Send it to a friend.', false);
      else setInviteMsg('Could not copy. Share this link: ' + url, true);
    });
  }

  /* ============================================================
     MAIN LOOP AND START-UP
     ============================================================ */
  var lastTs = 0;

  function frame(ts) {
    window.requestAnimationFrame(frame);
    if (!lastTs) lastTs = ts;
    var dt = (ts - lastTs) / 1000;
    lastTs = ts;
    if (dt > 0.05) dt = 0.05; // big pauses must not make fruit jump
    if (dt < 0) dt = 0;

    if (state === PLAYING) {
      time += dt;
      cloudTime += dt * (game.windTime > 0 ? 3 : 1);
      updateGame(dt);
    } else if (state === DYING) {
      time += dt;
      cloudTime += dt * (game.windTime > 0 ? 3 : 1);
      updateDying(dt);
    } else if (state === START || state === OVER) {
      time += dt;
      cloudTime += dt;
      animal.happy = Math.max(0, animal.happy - dt);
      animal.hurt = Math.max(0, animal.hurt - dt * 2);
      animal.bounce = Math.max(0, animal.bounce - dt);
      updateBlink(dt);
      // drift back to the middle and calm down behind the card
      animal.x += (W / 2 - animal.x) * Math.min(1, dt * 4);
      animal.vx *= Math.pow(0.02, dt);
      animal.targetX = animal.x;
      updateParticles(dt);
      updateFloaters(dt);
    }
    draw();
  }

  var resizeScheduled = false;
  function scheduleResize() {
    if (resizeScheduled) return;
    resizeScheduled = true;
    window.requestAnimationFrame(function () {
      resizeScheduled = false;
      resize();
    });
  }

  setState(START);
  updateMuteUi();
  loadMission();
  renderHowIcons();
  resize();

  window.addEventListener('resize', scheduleResize);
  window.addEventListener('orientationchange', scheduleResize);
  window.setTimeout(scheduleResize, 300);

  lastTs = 0;
  window.requestAnimationFrame(frame);
})();
