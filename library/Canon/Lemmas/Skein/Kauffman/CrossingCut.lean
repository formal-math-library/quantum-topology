/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.StandardCrossingBasic
import Canon.Lemmas.Skein.Kauffman.SameSide
import Canon.Lemmas.Skein.Kauffman.SlideStandard
import Canon.Lemmas.Skein.Kauffman.SmoothingStrip
import Canon.Lemmas.Skein.CrossingStrips
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.GridAnalysis

/-!
# The outside of a standard crossing

Outside the box of a standard crossing a family of bands consists of the bands which miss the
box and of two strips joining the four ends of the crossing.  This file names the properties of
such a decomposition which are needed to close the strips up again by the bands of a smoothing.
The crossing is seen through a chart `φ` of `ℝ³` into a normed space, which need only be
injective on the standard ball.

## Main definitions

* `Skein.KauffmanSphere.IsCrossingCut`: bands missing the box together with two embedded strips
  which run outside the box from one of its faces to another one, with flat ends.

## Main results

* `Skein.KauffmanSphere.exists_isCrossingCut_of_chart`: a family of bands which is the standard
  crossing in the box of a chart, on whose two strands the same side is up, has such a
  decomposition: the bands other than the one or two bands through the box, and the two
  lengthwise pieces of the latter between their passages through the box.
* `Skein.KauffmanSphere.IsStandardCrossing.exists_isCrossingCut`: the case of a crossing in
  standard position in `ℝ³`.
-/

open scoped Manifold ContDiff

open Diagram

noncomputable section

namespace Skein

namespace KauffmanSphere

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The outside of a crossing.**  Seen through the chart `φ`, the bands `bZ` miss the box, and
the two strips `Λ k`, of lengths `len k`, are embedded, disjoint from each other and from the
bands `bZ`, lie outside the box between their ends, leave the box at `x = 0` as the flat strip
along the direction `axis (dS k)` (with speed `1 / lS k`) and come back to it at `x = len k` as
the flat strip along `axis (dE k)` (with speed `1 / lE k`); the four directions are different,
and all four ends are positively oriented in the plane of the chart. -/
structure IsCrossingCut (φ : E3 → V) {m : ℕ} (bZ : Fin m → ℝ × ℝ → V)
    (Λ : Fin 2 → ℝ × ℝ → V) (len lS lE : Fin 2 → ℝ) (dS dE : Fin 2 → Fin 4) : Prop where
  /-- The bands away from the crossing form a family of bands. -/
  isBandFamily : IsBandFamily 𝓘(ℝ, V) bZ
  /-- The two strips are smooth. -/
  contDiff : ∀ k, ContDiff ℝ ∞ (Λ k)
  /-- The lengths of the strips are positive. -/
  len_pos : ∀ k, 0 < len k
  /-- The inverse speeds at the beginnings of the strips are positive. -/
  lS_pos : ∀ k, 0 < lS k
  /-- The inverse speeds at the ends of the strips are positive. -/
  lE_pos : ∀ k, 0 < lE k
  /-- No strip begins on a face of the box on which a strip ends. -/
  start_ne_stop : ∀ k k', dS k ≠ dE k'
  /-- The two strips begin on different faces of the box. -/
  start_injective : Function.Injective dS
  /-- The two strips end on different faces of the box. -/
  stop_injective : Function.Injective dE
  /-- A strip leaves the box as a flat strip along an axis. -/
  start : ∀ k x t, |x| ≤ lS k / 2 → |t| ≤ 1 →
    Λ k (x, t) = φ (flatEnd (axis (dS k)) (5 / 2 + x / lS k) t)
  /-- A strip comes back to the box as a flat strip along an axis. -/
  stop : ∀ k x t, |x| ≤ lE k / 2 → |t| ≤ 1 →
    Λ k (len k - x, t) = φ (flatEnd (axis (dE k)) (5 / 2 + x / lE k) (-t))
  /-- The strips are immersed. -/
  injective_fderiv : ∀ k x t, 0 ≤ x → x ≤ len k → |t| ≤ 1 →
    Function.Injective (fderiv ℝ (Λ k) (x, t))
  /-- The strips are embedded and disjoint. -/
  inj : ∀ k k' x x' t t', 0 ≤ x → x ≤ len k → 0 ≤ x' → x' ≤ len k' → |t| ≤ 1 → |t'| ≤ 1 →
    Λ k (x, t) = Λ k' (x', t') → k = k' ∧ x = x' ∧ t = t'
  /-- The strips are disjoint from the bands away from the crossing. -/
  ne_band : ∀ k x t j s t', 0 ≤ x → x ≤ len k → |t| ≤ 1 → |t'| ≤ 1 → Λ k (x, t) ≠ bZ j (s, t')
  /-- The bands away from the crossing miss the box. -/
  band_notMem : ∀ j s t, |t| ≤ 1 → bZ j (s, t) ∉ φ '' crossBox
  /-- Between their ends the strips lie outside the box. -/
  notMem : ∀ k x t, 0 < x → x < len k → |t| ≤ 1 → Λ k (x, t) ∉ φ '' crossBox

/-! ### The directions of the four ends -/

/-- The direction of the half-axis of the first coordinate of sign `σ`. -/
private def dirX (σ : ℝ) : Fin 4 := if 0 < σ then 0 else 2

/-- The direction of the half-axis of the second coordinate of sign `σ`. -/
private def dirY (σ : ℝ) : Fin 4 := if 0 < σ then 1 else 3

/-- The direction `dirX σ` is the vector `(σ, 0)`. -/
private theorem axis_dirX {σ : ℝ} (h : σ = 1 ∨ σ = -1) : axis (dirX σ) = (σ, 0) := by
  rcases h with rfl | rfl
  · simp [dirX, axis]
  · have h1 : ¬ (0 : ℝ) < -1 := by norm_num
    simp [dirX, axis, h1]

/-- The direction `dirY σ` is the vector `(0, σ)`. -/
private theorem axis_dirY {σ : ℝ} (h : σ = 1 ∨ σ = -1) : axis (dirY σ) = (0, σ) := by
  rcases h with rfl | rfl
  · simp [dirY, axis]
  · have h1 : ¬ (0 : ℝ) < -1 := by norm_num
    simp [dirY, axis, h1]

/-- A direction of the first axis is not a direction of the second axis. -/
private theorem dirX_ne_dirY (σ τ : ℝ) : dirX σ ≠ dirY τ := by
  unfold dirX dirY
  split_ifs <;> decide

/-- The two directions of the first axis are different. -/
private theorem dirX_ne_neg {σ : ℝ} (h : σ = 1 ∨ σ = -1) : dirX σ ≠ dirX (-σ) := by
  rcases h with rfl | rfl <;> simp [dirX]

/-- The two directions of the second axis are different. -/
private theorem dirY_ne_neg {σ : ℝ} (h : σ = 1 ∨ σ = -1) : dirY σ ≠ dirY (-σ) := by
  rcases h with rfl | rfl <;> simp [dirY]

/-- Outside the hill the upper band of the standard crossing is the flat strip along the first
axis. -/
private theorem overStrip_eq_flatEnd {σ : ℝ} (h : σ = 1 ∨ σ = -1) {r : ℝ} (hr : 1 ≤ r) (t : ℝ) :
    overStrip (σ * r, σ * t) = flatEnd (axis (dirX σ)) r t := by
  have h0 : hill (σ * r) = 0 := by
    refine hill_of_one_le ?_
    rcases h with rfl | rfl
    · rw [one_mul, abs_of_nonneg (by linarith)]
      exact hr
    · rw [neg_one_mul, abs_neg, abs_of_nonneg (by linarith)]
      exact hr
  rw [axis_dirX h, overStrip, flatEnd, h0]
  refine ext3 ?_ ?_ ?_
  · simp
    ring
  · simp
    ring
  · simp

/-- Outside the hill the lower band of the standard crossing is the flat strip along the second
axis. -/
private theorem underStrip_eq_flatEnd {σ : ℝ} (h : σ = 1 ∨ σ = -1) {r : ℝ} (hr : 1 ≤ r) (t : ℝ) :
    underStrip (σ * r, -σ * t) = flatEnd (axis (dirY σ)) r t := by
  have h0 : hill (σ * r) = 0 := by
    refine hill_of_one_le ?_
    rcases h with rfl | rfl
    · rw [one_mul, abs_of_nonneg (by linarith)]
      exact hr
    · rw [neg_one_mul, abs_neg, abs_of_nonneg (by linarith)]
      exact hr
  rw [axis_dirY h, underStrip, flatEnd, h0]
  refine ext3 ?_ ?_ ?_
  · simp
    ring
  · simp
    ring
  · simp

/-- A nonzero real number is its absolute value times a sign. -/
private theorem exists_sign {c : ℝ} (hc : c ≠ 0) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ c = σ * |c| := by
  rcases lt_or_gt_of_ne hc with h | h
  · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h]; ring⟩
  · exact ⟨1, Or.inl rfl, by rw [abs_of_pos h]; ring⟩

/-! ### The two windows of a crossing -/

/-- A lengthwise piece of a band which is the image of a rectangle `[-3, 3] × [-1, 1]` of a
standard picture whose core is a graph over a coordinate axis is shorter than a full turn. -/
private theorem six_abs_lt_one {n : ℕ} {b : Fin n → ℝ × ℝ → V} (hb : IsBandFamily 𝓘(ℝ, V) b)
    {A : E3 → V} (hA : Set.InjOn A standardBall) {S : ℝ × ℝ → E3} {k₀ : Fin 3}
    (hS : ∀ x, S (x, 0) k₀ = x) (hSmem : ∀ x ∈ Set.Icc (-3 : ℝ) 3, S (x, 0) ∈ standardBall)
    {i : Fin n} {t₀ c e : ℝ} (hc : c ≠ 0)
    (h : ∀ x ∈ Set.Icc (-3 : ℝ) 3, ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      b i (t₀ + c * x, e * s) = A (S (x, s))) : 6 * |c| < 1 := by
  by_contra hcon
  have h6 : 1 ≤ 6 * |c| := not_lt.mp hcon
  have hpos : 0 < |c| := abs_pos.2 hc
  have hinv : 1 / |c| ≤ 6 := by
    rw [div_le_iff₀ hpos]
    linarith
  have hinvpos : 0 < 1 / |c| := by positivity
  have hm3 : (-3 : ℝ) ∈ Set.Icc (-3 : ℝ) 3 := ⟨le_rfl, by norm_num⟩
  have hx' : -3 + 1 / |c| ∈ Set.Icc (-3 : ℝ) 3 := ⟨by linarith, by linarith⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have key : b i (t₀ + c * (-3 + 1 / |c|), e * 0) = b i (t₀ + c * (-3), e * 0) := by
    rcases lt_or_gt_of_ne hc with hneg | hpos'
    · have h1 := hb.apply_add_int i (t₀ + c * (-3 + 1 / |c|)) (e * 0) 1
      rw [← h1]
      congr 2
      rw [abs_of_neg hneg]
      push_cast
      field_simp
      ring
    · have h1 := hb.apply_add_int i (t₀ + c * (-3)) (e * 0) 1
      rw [← h1]
      congr 2
      rw [abs_of_pos hpos']
      push_cast
      field_simp
      ring
  rw [h _ hx' 0 h0, h _ hm3 0 h0] at key
  have h2 := congrArg (fun v : E3 => v k₀) (hA (hSmem _ hx') (hSmem _ hm3) key)
  simp only [hS] at h2
  linarith

/-- A point of a band which is a point of the image of a rectangle `[-5/2, 5/2] × [-1, 1]` of a
standard picture, itself a lengthwise piece of a band, lies on that band, and its parameter lies,
modulo `1`, in the window of the piece. -/
private theorem mem_window_of_eq {n : ℕ} {b : Fin n → ℝ × ℝ → V}
    (hb : IsBandFamily 𝓘(ℝ, V) b) {A : E3 → V} {S : ℝ × ℝ → E3} {i : Fin n} {t₀ c e : ℝ}
    (he : |e| = 1)
    (h : ∀ x ∈ Set.Icc (-3 : ℝ) 3, ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      b i (t₀ + c * x, e * s) = A (S (x, s)))
    {i' : Fin n} {s t x u : ℝ} (ht : |t| ≤ 1) (hx : |x| ≤ 5 / 2) (hu : |u| ≤ 1)
    (heq : b i' (s, t) = A (S (x, u))) :
    i' = i ∧ ∃ N : ℤ, s - N ∈ Set.Icc (t₀ - 5 * |c| / 2) (t₀ + 5 * |c| / 2) := by
  have hx3 : x ∈ Set.Icc (-3 : ℝ) 3 := by
    rw [abs_le] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [← h x hx3 u (abs_le.1 hu)] at heq
  obtain ⟨hi, -, k, hk⟩ := hb.2.2.2.1 i' i s t _ _ ht (by rw [abs_mul, he, one_mul]; exact hu)
    heq
  refine ⟨hi, -k, ?_⟩
  have h1 : |c * x| ≤ 5 * |c| / 2 := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left hx (abs_nonneg c)
    linarith
  rw [abs_le] at h1
  push_cast
  constructor <;> linarith [h1.1, h1.2]

/-- A point of a band whose parameter lies, modulo `1`, in the window of a lengthwise piece which
is the image of a rectangle of a standard picture is a point of the image of the rectangle
`[-5/2, 5/2] × [-1, 1]`. -/
private theorem exists_eq_of_mem_window {n : ℕ} {b : Fin n → ℝ × ℝ → V}
    (hb : IsBandFamily 𝓘(ℝ, V) b) {A : E3 → V} {S : ℝ × ℝ → E3} {i : Fin n} {t₀ c e : ℝ}
    (hc : c ≠ 0) (he : |e| = 1)
    (h : ∀ x ∈ Set.Icc (-3 : ℝ) 3, ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      b i (t₀ + c * x, e * s) = A (S (x, s)))
    {s t : ℝ} (ht : |t| ≤ 1) {N : ℤ}
    (hs : s - N ∈ Set.Icc (t₀ - 5 * |c| / 2) (t₀ + 5 * |c| / 2)) :
    ∃ x u : ℝ, |x| ≤ 5 / 2 ∧ |u| ≤ 1 ∧ b i (s, t) = A (S (x, u)) := by
  have hpos : 0 < |c| := abs_pos.2 hc
  have hee : e * e = 1 := by rw [← abs_mul_abs_self, he, mul_one]
  have hx : |(s - N - t₀) / c| ≤ 5 / 2 := by
    rw [abs_div, div_le_iff₀ hpos, abs_le]
    constructor <;> linarith [hs.1, hs.2]
  have hx3 : (s - N - t₀) / c ∈ Set.Icc (-3 : ℝ) 3 := by
    rw [abs_le] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hu : |e * t| ≤ 1 := by rw [abs_mul, he, one_mul]; exact ht
  refine ⟨(s - N - t₀) / c, e * t, hx, hu, ?_⟩
  rw [← h _ hx3 _ (abs_le.1 hu), ← mul_assoc, hee, one_mul]
  have h1 : t₀ + c * ((s - N - t₀) / c) = s - N := by
    field_simp
    ring
  rw [h1, ← hb.apply_add_int i (s - N) t N]
  congr 2
  ring

/-- The upper band of the standard crossing over `[-5/2, 5/2]` lies in the box. -/
private theorem overStrip_mem_crossBox {x u : ℝ} (hx : |x| ≤ 5 / 2) (hu : |u| ≤ 1) :
    overStrip (x, u) ∈ crossBox := by
  intro k
  fin_cases k
  · simpa [overStrip] using hx
  · simp only [overStrip, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  · have h := abs_hill_le x
    simp only [overStrip, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
    linarith

/-- The lower band of the standard crossing over `[-5/2, 5/2]` lies in the box. -/
private theorem underStrip_mem_crossBox {x u : ℝ} (hx : |x| ≤ 5 / 2) (hu : |u| ≤ 1) :
    underStrip (x, u) ∈ crossBox := by
  intro k
  fin_cases k
  · simp only [underStrip, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  · simpa [underStrip] using hx
  · have h := abs_hill_le x
    simp only [underStrip, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, abs_neg]
    linarith

/-- A point of the standard crossing in the box is a point of the upper band or of the lower
band over `[-5/2, 5/2]`. -/
private theorem exists_of_mem_crossingTangle {p : E3} (hp : p ∈ crossingTangle)
    (hbox : p ∈ crossBox) :
    ∃ x u : ℝ, |x| ≤ 5 / 2 ∧ |u| ≤ 1 ∧ (p = overStrip (x, u) ∨ p = underStrip (x, u)) := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨p 0, 4 * p 1, hbox 0, ?_, Or.inl (ext3 ?_ ?_ ?_)⟩
    · rw [abs_mul, abs_of_pos h4]
      linarith
    · simp [overStrip]
    · simp [overStrip]
    · simpa [overStrip] using h2
  · refine ⟨p 1, 4 * p 0, hbox 1, ?_, Or.inr (ext3 ?_ ?_ ?_)⟩
    · rw [abs_mul, abs_of_pos h4]
      linarith
    · simp [underStrip]
    · simp [underStrip]
    · simpa [underStrip] using h2

/-- The data of the two windows of a crossing of a family of bands `b` in the chart `A`: the
upper band of the crossing is the piece of the band `b i₁` over the window of centre `t₁` and
half-length `5 a₁ / 2`, the lower band the piece of `b i₂` over the window of centre `t₂` and
half-length `5 a₂ / 2`; next to the windows the bands are the four flat ends, of directions
`d₁`, `d₁'` (upper band, after and before its window) and `d₂`, `d₂'` (lower band), when the
transverse variable of the two bands is multiplied by the signs `E₁` and `E₂`. -/
private structure Windows {n : ℕ} (b : Fin n → ℝ × ℝ → V) (A : E3 → V) (i₁ i₂ : Fin n)
    (t₁ a₁ E₁ t₂ a₂ E₂ : ℝ) (d₁ d₁' d₂ d₂' : Fin 4) : Prop where
  /-- The first window has positive length. -/
  pos₁ : 0 < a₁
  /-- The second window has positive length. -/
  pos₂ : 0 < a₂
  /-- The first window is shorter than a full turn. -/
  lt₁ : 6 * a₁ < 1
  /-- The second window is shorter than a full turn. -/
  lt₂ : 6 * a₂ < 1
  /-- The first transverse sign is a sign. -/
  abs₁ : |E₁| = 1
  /-- The second transverse sign is a sign. -/
  abs₂ : |E₂| = 1
  /-- After its window the upper band is a flat end. -/
  over_pos : ∀ r ∈ Set.Icc (1 : ℝ) 3, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    b i₁ (t₁ + a₁ * r, E₁ * t) = A (flatEnd (axis d₁) r t)
  /-- Before its window the upper band is a flat end. -/
  over_neg : ∀ r ∈ Set.Icc (1 : ℝ) 3, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    b i₁ (t₁ - a₁ * r, E₁ * t) = A (flatEnd (axis d₁') r (-t))
  /-- After its window the lower band is a flat end. -/
  under_pos : ∀ r ∈ Set.Icc (1 : ℝ) 3, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    b i₂ (t₂ + a₂ * r, E₂ * t) = A (flatEnd (axis d₂) r t)
  /-- Before its window the lower band is a flat end. -/
  under_neg : ∀ r ∈ Set.Icc (1 : ℝ) 3, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    b i₂ (t₂ - a₂ * r, E₂ * t) = A (flatEnd (axis d₂') r (-t))
  /-- The two ends of the upper band have different directions. -/
  ne₁ : d₁ ≠ d₁'
  /-- The two ends of the lower band have different directions. -/
  ne₂ : d₂ ≠ d₂'
  /-- The ends of the upper band and of the lower band have different directions. -/
  ne₃ : d₁ ≠ d₂ ∧ d₁ ≠ d₂' ∧ d₁' ≠ d₂ ∧ d₁' ≠ d₂'
  /-- The points of the bands in the box are the points over the two windows. -/
  mem_box : ∀ i s t, |t| ≤ 1 → (b i (s, t) ∈ A '' crossBox ↔
    (i = i₁ ∧ ∃ N : ℤ, s - N ∈ Set.Icc (t₁ - 5 * a₁ / 2) (t₁ + 5 * a₁ / 2)) ∨
      (i = i₂ ∧ ∃ N : ℤ, s - N ∈ Set.Icc (t₂ - 5 * a₂ / 2) (t₂ + 5 * a₂ / 2)))
  /-- At a self-crossing the two transverse signs agree. -/
  same : i₁ = i₂ → E₁ = E₂

/-- The windows of a crossing, from two ways of reading its bands as lengthwise pieces. -/
private theorem windows_of_witness {n : ℕ} {b : Fin n → ℝ × ℝ → V}
    (hb : IsBandFamily 𝓘(ℝ, V) b) {φ : E3 → V} (hinj : Set.InjOn φ standardBall)
    (hinter : bandSet b ∩ φ '' crossBox =
      φ '' (crossingTangle ∩ crossBox))
    {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (he₁ : |e₁| = 1) (hc₂ : c₂ ≠ 0)
    (he₂ : |e₂| = 1)
    (ho : ∀ x ∈ Set.Icc (-3 : ℝ) 3, ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hu : ∀ y ∈ Set.Icc (-3 : ℝ) 3, ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hside : i₁ = i₂ → c₁ * e₁ * (c₂ * e₂) < 0) :
    ∃ (E₁ E₂ : ℝ) (d₁ d₁' d₂ d₂' : Fin 4),
      Windows b (φ) i₁ i₂ t₁ |c₁| E₁ t₂ |c₂| E₂ d₁ d₁' d₂ d₂' := by
  obtain ⟨σ₁, hσ₁, hcσ₁⟩ := exists_sign hc₁
  obtain ⟨σ₂, hσ₂, hcσ₂⟩ := exists_sign hc₂
  have hσ₁' : -σ₁ = 1 ∨ -σ₁ = -1 := by
    rcases hσ₁ with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (by norm_num)
  have hσ₂' : -σ₂ = 1 ∨ -σ₂ = -1 := by
    rcases hσ₂ with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (by norm_num)
  have hσσ₁ : σ₁ * σ₁ = 1 := by
    rcases hσ₁ with rfl | rfl <;> norm_num
  have hσσ₂ : σ₂ * σ₂ = 1 := by
    rcases hσ₂ with rfl | rfl <;> norm_num
  have habs₁ : |σ₁| = 1 := by
    rcases hσ₁ with rfl | rfl <;> norm_num
  have habs₂ : |σ₂| = 1 := by
    rcases hσ₂ with rfl | rfl <;> norm_num
  have hmem3 : ∀ {σ r : ℝ}, |σ| = 1 → r ∈ Set.Icc (1 : ℝ) 3 → σ * r ∈ Set.Icc (-3 : ℝ) 3 := by
    intro σ r hσ hr
    have h1 : |σ * r| ≤ 3 := by
      rw [abs_mul, hσ, one_mul, abs_of_nonneg (by linarith [hr.1])]
      exact hr.2
    exact abs_le.1 h1
  have hmem1 : ∀ {σ t : ℝ}, |σ| = 1 → t ∈ Set.Icc (-1 : ℝ) 1 → σ * t ∈ Set.Icc (-1 : ℝ) 1 := by
    intro σ t hσ ht
    have h1 : |σ * t| ≤ 1 := by
      rw [abs_mul, hσ, one_mul]
      exact abs_le.2 ht
    exact abs_le.1 h1
  have hnabs₁ : |-σ₁| = 1 := by rw [abs_neg, habs₁]
  have hnabs₂ : |-σ₂| = 1 := by rw [abs_neg, habs₂]
  refine ⟨σ₁ * e₁, -σ₂ * e₂, dirX σ₁, dirX (-σ₁), dirY σ₂, dirY (-σ₂),
    { pos₁ := abs_pos.2 hc₁
      pos₂ := abs_pos.2 hc₂
      lt₁ := six_abs_lt_one hb hinj (S := overStrip) (k₀ := 0) (fun x => by simp [overStrip])
        (fun x hx => overStrip_mem_standardBall (p := (x, 0)) ⟨hx, by norm_num⟩) hc₁ ho
      lt₂ := six_abs_lt_one hb hinj (S := underStrip) (k₀ := 1) (fun x => by simp [underStrip])
        (fun x hx => underStrip_mem_standardBall (p := (x, 0)) ⟨hx, by norm_num⟩) hc₂ hu
      abs₁ := by rw [abs_mul, habs₁, he₁, one_mul]
      abs₂ := by rw [abs_mul, abs_neg, habs₂, he₂, one_mul]
      over_pos := ?_
      over_neg := ?_
      under_pos := ?_
      under_neg := ?_
      ne₁ := dirX_ne_neg hσ₁
      ne₂ := dirY_ne_neg hσ₂
      ne₃ := ⟨dirX_ne_dirY _ _, dirX_ne_dirY _ _, dirX_ne_dirY _ _, dirX_ne_dirY _ _⟩
      mem_box := ?_
      same := ?_ }⟩
  · intro r hr t ht
    rw [← overStrip_eq_flatEnd hσ₁ hr.1, ← ho _ (hmem3 habs₁ hr) _ (hmem1 habs₁ ht)]
    congr 2
    · rw [hcσ₁, abs_mul, habs₁, one_mul, abs_abs]
      have h1 : σ₁ * |c₁| * (σ₁ * r) = σ₁ * σ₁ * (|c₁| * r) := by ring
      rw [h1, hσσ₁, one_mul]
    · ring
  · intro r hr t ht
    have h1 := overStrip_eq_flatEnd hσ₁' hr.1 (-t)
    rw [neg_mul_neg] at h1
    rw [← h1, ← ho _ (hmem3 hnabs₁ hr) _ (hmem1 habs₁ ht)]
    congr 2
    · rw [hcσ₁, abs_mul, habs₁, one_mul, abs_abs]
      have h2 : σ₁ * |c₁| * (-σ₁ * r) = -(σ₁ * σ₁ * (|c₁| * r)) := by ring
      rw [h2, hσσ₁, one_mul]
      ring
    · ring
  · intro r hr t ht
    rw [← underStrip_eq_flatEnd hσ₂ hr.1, ← hu _ (hmem3 habs₂ hr) _ (hmem1 hnabs₂ ht)]
    congr 2
    · rw [hcσ₂, abs_mul, habs₂, one_mul, abs_abs]
      have h1 : σ₂ * |c₂| * (σ₂ * r) = σ₂ * σ₂ * (|c₂| * r) := by ring
      rw [h1, hσσ₂, one_mul]
    · ring
  · intro r hr t ht
    have h1 := underStrip_eq_flatEnd hσ₂' hr.1 (-t)
    rw [neg_neg, mul_neg, ← neg_mul] at h1
    rw [← h1, ← hu _ (hmem3 hnabs₂ hr) _ (hmem1 hnabs₂ ht)]
    congr 2
    · rw [hcσ₂, abs_mul, habs₂, one_mul, abs_abs]
      have h2 : σ₂ * |c₂| * (-σ₂ * r) = -(σ₂ * σ₂ * (|c₂| * r)) := by ring
      rw [h2, hσσ₂, one_mul]
      ring
    · ring
  · intro i s t ht
    constructor
    · intro hmem
      have hmem' : b i (s, t) ∈ bandSet b ∩ φ '' crossBox :=
        ⟨⟨i, s, t, ht, rfl⟩, hmem⟩
      rw [hinter] at hmem'
      obtain ⟨p, ⟨hp, hbox⟩, hpe⟩ := hmem'
      obtain ⟨x, u, hx, hu', hpx | hpx⟩ := exists_of_mem_crossingTangle hp hbox
      · exact Or.inl (mem_window_of_eq hb he₁ ho ht hx hu' (by rw [← hpe, hpx]))
      · exact Or.inr (mem_window_of_eq hb he₂ hu ht hx hu' (by rw [← hpe, hpx]))
    · rintro (⟨rfl, N, hN⟩ | ⟨rfl, N, hN⟩)
      · obtain ⟨x, u, hx, hu', heq⟩ := exists_eq_of_mem_window hb hc₁ he₁ ho ht hN
        exact ⟨_, overStrip_mem_crossBox hx hu', heq.symm⟩
      · obtain ⟨x, u, hx, hu', heq⟩ := exists_eq_of_mem_window hb hc₂ he₂ hu ht hN
        exact ⟨_, underStrip_mem_crossBox hx hu', heq.symm⟩
  · intro h12
    have h1 := hside h12
    rw [hcσ₁, hcσ₂] at h1
    have hp := mul_pos (abs_pos.2 hc₁) (abs_pos.2 hc₂)
    have h2 : σ₁ * |c₁| * e₁ * (σ₂ * |c₂| * e₂) = (|c₁| * |c₂|) * (σ₁ * e₁ * (σ₂ * e₂)) := by
      ring
    rw [h2] at h1
    have h3 : σ₁ * e₁ * (σ₂ * e₂) < 0 := by
      by_contra hcon
      have := mul_nonneg hp.le (not_lt.1 hcon)
      linarith
    have he₁' : e₁ = 1 ∨ e₁ = -1 := by
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.1 he₁ with h | h
      · exact Or.inl h
      · exact Or.inr h
    have he₂' : e₂ = 1 ∨ e₂ = -1 := by
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.1 he₂ with h | h
      · exact Or.inl h
      · exact Or.inr h
    rcases hσ₁ with rfl | rfl <;> rcases hσ₂ with rfl | rfl <;> rcases he₁' with rfl | rfl <;>
      rcases he₂' with rfl | rfl <;> first | (norm_num at h3; done) | norm_num

/-! ### The strips between the windows -/

/-- The lengthwise piece of the band `b i` which starts at the parameter `P`, with its transverse
variable multiplied by `E`. -/
private def gapStrip {n : ℕ} (b : Fin n → ℝ × ℝ → V) (i : Fin n) (P E : ℝ) (q : ℝ × ℝ) : V :=
  b i (P + q.1, E * q.2)

/-- A lengthwise piece of a band is smooth. -/
private theorem contDiff_gapStrip {n : ℕ} {b : Fin n → ℝ × ℝ → V}
    (hb : IsBandFamily 𝓘(ℝ, V) b) (i : Fin n) (P E : ℝ) : ContDiff ℝ ∞ (gapStrip b i P E) :=
  ((isBandFamily_iff_fderiv.1 hb).1 i).comp
    ((contDiff_const.add contDiff_fst).prodMk (contDiff_const.mul contDiff_snd))

/-- A lengthwise piece of a band is immersed. -/
private theorem injective_fderiv_gapStrip {n : ℕ} {b : Fin n → ℝ × ℝ → V}
    (hb : IsBandFamily 𝓘(ℝ, V) b) (i : Fin n) (P : ℝ) {E : ℝ} (hE : |E| = 1) (x : ℝ) {t : ℝ}
    (ht : |t| ≤ 1) : Function.Injective (fderiv ℝ (gapStrip b i P E) (x, t)) := by
  have hb' := isBandFamily_iff_fderiv.1 hb
  have hE0 : E ≠ 0 := by
    intro h
    rw [h, abs_zero] at hE
    exact zero_ne_one hE
  have hinner : HasFDerivAt (fun q : ℝ × ℝ => ((P + q.1, E * q.2) : ℝ × ℝ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (E • ContinuousLinearMap.snd ℝ ℝ ℝ)) (x, t) :=
    (hasFDerivAt_fst.const_add P).prodMk (hasFDerivAt_snd.const_mul E)
  have houter := ((hb'.1 i).differentiable (by simp)).differentiableAt.hasFDerivAt
    (x := ((P + x, E * t) : ℝ × ℝ))
  have hcomp : HasFDerivAt (gapStrip b i P E) _ (x, t) := houter.comp (x, t) hinner
  rw [hcomp.fderiv]
  intro v w hvw
  have h1 : ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (E • ContinuousLinearMap.snd ℝ ℝ ℝ)) v =
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (E • ContinuousLinearMap.snd ℝ ℝ ℝ)) w :=
    hb'.2.2.1 i (P + x) (E * t) (by rw [abs_mul, hE, one_mul]; exact ht) hvw
  have h2 : v.1 = w.1 := by simpa using congrArg Prod.fst h1
  have h3 : v.2 = w.2 := by simpa [hE0] using congrArg Prod.snd h1
  exact Prod.ext h2 h3

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- After a window next to which it is a flat end, a band is the flat end run through outwards
from the face of the box. -/
private theorem flat_start {n : ℕ} {b : Fin n → ℝ × ℝ → V} {A : E3 → V} {i : Fin n}
    {t₀ a E : ℝ} {d : Fin 4} (ha : 0 < a)
    (h : ∀ r ∈ Set.Icc (1 : ℝ) 3, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      b i (t₀ + a * r, E * t) = A (flatEnd (axis d) r t))
    {x t : ℝ} (hx : |x| ≤ a / 2) (ht : |t| ≤ 1) :
    b i (t₀ + 5 * a / 2 + x, E * t) = A (flatEnd (axis d) (5 / 2 + x / a) t) := by
  have ha' := ha.ne'
  have hr : 5 / 2 + x / a ∈ Set.Icc (1 : ℝ) 3 := by
    have h1 : |x / a| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
      linarith
    rw [abs_le] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have h2 : a * (x / a) = x := by field_simp
  rw [← h _ hr t (abs_le.1 ht)]
  congr 2
  rw [mul_add, h2]
  ring

/-- Before a window next to which it is a flat end, a band is, up to a number of full turns,
the flat end run through inwards to the face of the box. -/
private theorem flat_stop {n : ℕ} {b : Fin n → ℝ × ℝ → V} (hb : IsBandFamily 𝓘(ℝ, V) b)
    {A : E3 → V} {i : Fin n} {t₀ a E : ℝ} {d : Fin 4} (ha : 0 < a)
    (h : ∀ r ∈ Set.Icc (1 : ℝ) 3, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      b i (t₀ - a * r, E * t) = A (flatEnd (axis d) r (-t)))
    (N : ℤ) {x t : ℝ} (hx : |x| ≤ a / 2) (ht : |t| ≤ 1) :
    b i (t₀ - 5 * a / 2 - x + N, E * t) = A (flatEnd (axis d) (5 / 2 + x / a) (-t)) := by
  have ha' := ha.ne'
  have hr : 5 / 2 + x / a ∈ Set.Icc (1 : ℝ) 3 := by
    have h1 : |x / a| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
      linarith
    rw [abs_le] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have h2 : a * (x / a) = x := by field_simp
  rw [hb.apply_add_int, ← h _ hr t (abs_le.1 ht)]
  congr 2
  rw [mul_add, h2]
  ring

/-! ### Windows on the circle -/

/-- Two integer translates of a real number do not differ by a number strictly between `0`
and `1`. -/
private theorem false_of_int_sub_mem_Ioo {s : ℝ} {N M : ℤ} (h : 0 < (s - N) - (s - M))
    (h' : (s - N) - (s - M) < 1) : False := by
  have e : (s - N) - (s - M) = ((M - N : ℤ) : ℝ) := by
    push_cast
    ring
  rw [e] at h h'
  have h₁ : (0 : ℤ) < M - N := by exact_mod_cast h
  have h₂ : M - N < (1 : ℤ) := by exact_mod_cast h'
  omega

/-- Every real number has an integer translate in a given half-open interval of length `1`. -/
private theorem exists_int_sub_mem_Ico (lo s : ℝ) : ∃ N : ℤ, s - N ∈ Set.Ico lo (lo + 1) := by
  refine ⟨⌊s - lo⌋, ?_, ?_⟩
  · have := Int.floor_le (s - lo)
    linarith
  · have := Int.lt_floor_add_one (s - lo)
    linarith

/-- A point of the circle is outside a closed window if and only if it is strictly inside the
complementary gap. -/
private theorem not_exists_int_mem_Icc_iff {lo hi s : ℝ} :
    (¬ ∃ N : ℤ, s - N ∈ Set.Icc lo hi) ↔ ∃ N : ℤ, s - N ∈ Set.Ioo hi (lo + 1) := by
  constructor
  · intro h
    obtain ⟨N, hN₁, hN₂⟩ := exists_int_sub_mem_Ico lo s
    refine ⟨N, ?_, hN₂⟩
    by_contra hle
    exact h ⟨N, hN₁, not_lt.1 hle⟩
  · rintro ⟨N, hN₁, hN₂⟩ ⟨M, hM₁, hM₂⟩
    exact false_of_int_sub_mem_Ioo (N := N) (M := M) (by linarith) (by linarith)

/-- A point of the circle is outside two disjoint closed windows if and only if it is strictly
inside one of the two gaps between them. -/
private theorem not_exists_int_mem_Icc_and_iff {lo₁ hi₁ lo₂ hi₂ s : ℝ} (h1 : lo₁ < hi₁)
    (h2 : hi₁ < lo₂) (h3 : lo₂ < hi₂) (h4 : hi₂ < lo₁ + 1) :
    ((¬ ∃ N : ℤ, s - N ∈ Set.Icc lo₁ hi₁) ∧ ¬ ∃ N : ℤ, s - N ∈ Set.Icc lo₂ hi₂) ↔
      (∃ N : ℤ, s - N ∈ Set.Ioo hi₁ lo₂) ∨ ∃ N : ℤ, s - N ∈ Set.Ioo hi₂ (lo₁ + 1) := by
  constructor
  · rintro ⟨ha, hb⟩
    obtain ⟨N, hN₁, hN₂⟩ := exists_int_sub_mem_Ico lo₁ s
    have hgt : hi₁ < s - N := by
      by_contra hle
      exact ha ⟨N, hN₁, not_lt.1 hle⟩
    rcases lt_or_ge (s - N) lo₂ with hlt | hge
    · exact Or.inl ⟨N, hgt, hlt⟩
    · refine Or.inr ⟨N, ?_, hN₂⟩
      by_contra hle
      exact hb ⟨N, hge, not_lt.1 hle⟩
  · rintro (⟨N, hN₁, hN₂⟩ | ⟨N, hN₁, hN₂⟩)
    · refine ⟨?_, ?_⟩
      · rintro ⟨M, hM₁, hM₂⟩
        exact false_of_int_sub_mem_Ioo (N := N) (M := M) (by linarith) (by linarith)
      · rintro ⟨M, hM₁, hM₂⟩
        exact false_of_int_sub_mem_Ioo (N := M) (M := N) (by linarith) (by linarith)
    · refine ⟨?_, ?_⟩
      · rintro ⟨M, hM₁, hM₂⟩
        exact false_of_int_sub_mem_Ioo (N := N) (M := M) (by linarith) (by linarith)
      · rintro ⟨M, hM₁, hM₂⟩
        exact false_of_int_sub_mem_Ioo (N := N) (M := M) (by linarith) (by linarith)

/-- An integer strictly between `-1` and `1` is zero. -/
private theorem int_eq_zero {N : ℤ} (h1 : -1 < (N : ℝ)) (h2 : (N : ℝ) < 1) : N = 0 := by
  have h1' : -1 < N := by exact_mod_cast h1
  have h2' : N < 1 := by exact_mod_cast h2
  omega

/-- A pair of two different things is an injective family. -/
private theorem injective_pair {α : Type*} {x y : α} (h : x ≠ y) :
    Function.Injective ![x, y] := by
  intro k k' hkk
  fin_cases k <;> fin_cases k'
  · rfl
  · exact absurd hkk h
  · exact absurd hkk.symm h
  · rfl

/-! ### The cut of a crossing -/

/-- **The cut of a family of bands along two gaps.**  If the points of the bands outside the box
are those of the bands other than `b i₁`, `b i₂` and those whose parameter lies, modulo `1`,
strictly inside one of two gaps, which do not overlap modulo `1`, and if the bands are flat ends
at the two ends of each gap, then the bands other than `b i₁`, `b i₂` and the two lengthwise
pieces over the gaps form a cut. -/
private theorem exists_isCrossingCut_of_gaps {n : ℕ} {b : Fin n → ℝ × ℝ → V}
    (hb : IsBandFamily 𝓘(ℝ, V) b) {φ : E3 → V} {i₁ i₂ : Fin n} (j : Fin 2 → Fin n)
    (P E len lS lE : Fin 2 → ℝ) (dS dE : Fin 2 → Fin 4) (hE : ∀ k, |E k| = 1)
    (hj : ∀ k, j k = i₁ ∨ j k = i₂) (hlen : ∀ k, 0 < len k) (hlS : ∀ k, 0 < lS k)
    (hlE : ∀ k, 0 < lE k) (hSE : ∀ k k', dS k ≠ dE k') (hdS : Function.Injective dS)
    (hdE : Function.Injective dE)
    (hstart : ∀ k x t, |x| ≤ lS k / 2 → |t| ≤ 1 → b (j k) (P k + x, E k * t) =
      φ (flatEnd (axis (dS k)) (5 / 2 + x / lS k) t))
    (hstop : ∀ k x t, |x| ≤ lE k / 2 → |t| ≤ 1 → b (j k) (P k + (len k - x), E k * t) =
      φ (flatEnd (axis (dE k)) (5 / 2 + x / lE k) (-t)))
    (H1 : ∀ i s t, |t| ≤ 1 → (b i (s, t) ∉ φ '' crossBox ↔
      (i ≠ i₁ ∧ i ≠ i₂) ∨ ∃ k, i = j k ∧ ∃ N : ℤ, s - N ∈ Set.Ioo (P k) (P k + len k)))
    (H2 : ∀ k k' x x' (N : ℤ), j k = j k' → x ∈ Set.Icc 0 (len k) → x' ∈ Set.Icc 0 (len k') →
      P k' + x' = P k + x + N → k = k' ∧ x = x') :
    ∃ (m : ℕ) (bZ : Fin m → ℝ × ℝ → V) (Λ : Fin 2 → ℝ × ℝ → V) (len lS lE : Fin 2 → ℝ)
      (dS dE : Fin 2 → Fin 4), IsCrossingCut φ bZ Λ len lS lE dS dE ∧
      bandSet b \ φ '' crossBox =
        bandSet bZ ∪ ⋃ k, Λ k '' (Set.Ioo 0 (len k) ×ˢ Set.Icc (-1) 1) ∧
      (∀ x, ((∃ i s, b i (s, 0) = x) ∧ x ∉ φ '' crossBox) ↔
        ((∃ j s, bZ j (s, 0) = x) ∨ ∃ k, ∃ y ∈ Set.Ioo 0 (len k), Λ k (y, 0) = x)) ∧
      (∀ j, ∃ i, bZ j = b i) ∧
      (∀ k, ∃ (i : Fin n) (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧
        ∀ q : ℝ × ℝ, Λ k q = b i (a + w * q.1, e * q.2)) := by
  classical
  let e := Fintype.equivFin {i : Fin n // i ≠ i₁ ∧ i ≠ i₂}
  have hbZ : IsBandFamily 𝓘(ℝ, V) fun k => b (e.symm k).1 :=
    hb.reindex (σ := fun k => (e.symm k).1) (Subtype.val_injective.comp e.symm.injective)
  have hEE : ∀ k, E k * E k = 1 := fun k => by rw [← abs_mul_abs_self, hE k, mul_one]
  have hE0 : ∀ k, E k ≠ 0 := fun k h => by
    have := hEE k
    rw [h, mul_zero] at this
    exact zero_ne_one this
  have hEt : ∀ k t, |t| ≤ 1 → |E k * t| ≤ 1 := fun k t ht => by
    rw [abs_mul, hE k, one_mul]
    exact ht
  have hbn : ∀ j' s t, |t| ≤ 1 → b (e.symm j').1 (s, t) ∉ φ '' crossBox :=
    fun j' s t ht => (H1 _ s t ht).2 (Or.inl (e.symm j').2)
  have hnm : ∀ k x t, 0 < x → x < len k → |t| ≤ 1 →
      gapStrip b (j k) (P k) (E k) (x, t) ∉ φ '' crossBox :=
    fun k x t hx0 hx1 ht => (H1 (j k) (P k + x) (E k * t) (hEt k t ht)).2
      (Or.inr ⟨k, rfl, 0, by rw [Int.cast_zero, sub_zero]; exact ⟨by linarith, by linarith⟩⟩)
  have hshift : ∀ k (s t : ℝ) (N : ℤ), b (j k) (P k + (s - N - P k), t) = b (j k) (s, t) :=
    fun k s t N => by
      rw [← hb.apply_add_int (j k) (P k + (s - N - P k)) t N]
      congr 2
      ring
  refine ⟨_, fun k => b (e.symm k).1, fun k => gapStrip b (j k) (P k) (E k), len, lS, lE, dS, dE,
    { isBandFamily := hbZ
      contDiff := fun k => contDiff_gapStrip hb _ _ _
      len_pos := hlen
      lS_pos := hlS
      lE_pos := hlE
      start_ne_stop := hSE
      start_injective := hdS
      stop_injective := hdE
      start := hstart
      stop := hstop
      injective_fderiv := fun k x t _ _ ht => injective_fderiv_gapStrip hb _ _ (hE k) x ht
      inj := ?_
      ne_band := ?_
      band_notMem := hbn
      notMem := hnm }, ?_, ?_, fun j' => ⟨_, rfl⟩,
    fun k => ⟨j k, P k, 1, E k, one_ne_zero, hE k, fun q => by rw [one_mul]; rfl⟩⟩
  · intro k k' x x' t t' hx0 hx1 hx0' hx1' ht ht' heq
    obtain ⟨hjj, hEE', N, hN⟩ := hb.2.2.2.1 (j k) (j k') _ _ _ _ (hEt k t ht) (hEt k' t' ht') heq
    obtain ⟨rfl, rfl⟩ := H2 k k' x x' N hjj ⟨hx0, hx1⟩ ⟨hx0', hx1'⟩ hN
    exact ⟨rfl, rfl, mul_left_cancel₀ (hE0 k) hEE'⟩
  · intro k x t j' s t' hx0 hx1 ht ht' heq
    obtain ⟨hjj, -, -⟩ := hb.2.2.2.1 (j k) (e.symm j').1 _ _ _ _ (hEt k t ht) ht' heq
    have h2 := (e.symm j').2
    rcases hj k with h | h
    · exact h2.1 (hjj ▸ h)
    · exact h2.2 (hjj ▸ h)
  · ext y
    constructor
    · rintro ⟨⟨i, s, t, ht, rfl⟩, hnot⟩
      rcases (H1 i s t ht).1 hnot with hi | ⟨k, rfl, N, hN⟩
      · exact Or.inl ⟨e ⟨i, hi⟩, s, t, ht, by simp⟩
      · refine Or.inr (Set.mem_iUnion.2 ⟨k, (s - N - P k, E k * t),
          ⟨⟨by linarith [hN.1], by linarith [hN.2]⟩, abs_le.1 (hEt k t ht)⟩, ?_⟩)
        show b (j k) (P k + (s - N - P k), E k * (E k * t)) = b (j k) (s, t)
        rw [← mul_assoc, hEE k, one_mul, hshift]
    · rintro (⟨j', s, t, ht, rfl⟩ | hy)
      · exact ⟨⟨(e.symm j').1, s, t, ht, rfl⟩, hbn j' s t ht⟩
      · obtain ⟨k, ⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := Set.mem_iUnion.1 hy
        exact ⟨⟨j k, P k + x, E k * t, hEt k t (abs_le.2 ht), rfl⟩,
          hnm k x t hx.1 hx.2 (abs_le.2 ht)⟩
  · intro y
    constructor
    · rintro ⟨⟨i, s, rfl⟩, hnot⟩
      rcases (H1 i s 0 (by simp)).1 hnot with hi | ⟨k, rfl, N, hN⟩
      · exact Or.inl ⟨e ⟨i, hi⟩, s, by simp⟩
      · refine Or.inr ⟨k, s - N - P k, ⟨by linarith [hN.1], by linarith [hN.2]⟩, ?_⟩
        show b (j k) (P k + (s - N - P k), E k * 0) = b (j k) (s, 0)
        rw [mul_zero, hshift]
    · rintro (⟨j', s, rfl⟩ | ⟨k, x, hx, rfl⟩)
      · exact ⟨⟨(e.symm j').1, s, rfl⟩, hbn j' s 0 (by simp)⟩
      · refine ⟨⟨j k, P k + x, ?_⟩, hnm k x 0 hx.1 hx.2 (by simp)⟩
        show b (j k) (P k + x, 0) = b (j k) (P k + x, E k * 0)
        rw [mul_zero]

/-- The cut of a crossing of two different bands: each of the two bands through the box gives
the strip which runs from the end of its window once around to the beginning of its window. -/
private theorem exists_isCrossingCut_of_ne {n : ℕ} {b : Fin n → ℝ × ℝ → V}
    (hb : IsBandFamily 𝓘(ℝ, V) b) {φ : E3 → V} {i₁ i₂ : Fin n}
    {t₁ a₁ E₁ t₂ a₂ E₂ : ℝ} {d₁ d₁' d₂ d₂' : Fin 4}
    (W : Windows b (φ) i₁ i₂ t₁ a₁ E₁ t₂ a₂ E₂ d₁ d₁' d₂ d₂') (h12 : i₁ ≠ i₂) :
    ∃ (m : ℕ) (bZ : Fin m → ℝ × ℝ → V) (Λ : Fin 2 → ℝ × ℝ → V) (len lS lE : Fin 2 → ℝ)
      (dS dE : Fin 2 → Fin 4), IsCrossingCut φ bZ Λ len lS lE dS dE ∧
      bandSet b \ φ '' crossBox =
        bandSet bZ ∪ ⋃ k, Λ k '' (Set.Ioo 0 (len k) ×ˢ Set.Icc (-1) 1) ∧
      (∀ x, ((∃ i s, b i (s, 0) = x) ∧ x ∉ φ '' crossBox) ↔
        ((∃ j s, bZ j (s, 0) = x) ∨ ∃ k, ∃ y ∈ Set.Ioo 0 (len k), Λ k (y, 0) = x)) ∧
      (∀ j, ∃ i, bZ j = b i) ∧
      (∀ k, ∃ (i : Fin n) (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧
        ∀ q : ℝ × ℝ, Λ k q = b i (a + w * q.1, e * q.2)) := by
  have hp₁ := W.pos₁
  have hp₂ := W.pos₂
  have hl₁ := W.lt₁
  have hl₂ := W.lt₂
  refine exists_isCrossingCut_of_gaps hb (i₁ := i₁) (i₂ := i₂) ![i₁, i₂]
    ![t₁ + 5 * a₁ / 2, t₂ + 5 * a₂ / 2] ![E₁, E₂] ![1 - 5 * a₁, 1 - 5 * a₂] ![a₁, a₂] ![a₁, a₂]
    ![d₁, d₂] ![d₁', d₂'] (Fin.forall_fin_two.2 ⟨W.abs₁, W.abs₂⟩)
    (Fin.forall_fin_two.2 ⟨Or.inl rfl, Or.inr rfl⟩) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    (Fin.forall_fin_two.2 ⟨hp₁, hp₂⟩) (Fin.forall_fin_two.2 ⟨hp₁, hp₂⟩)
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨W.ne₁, W.ne₃.2.1⟩,
      Fin.forall_fin_two.2 ⟨W.ne₃.2.2.1.symm, W.ne₂⟩⟩)
    (injective_pair W.ne₃.1) (injective_pair W.ne₃.2.2.2)
    (Fin.forall_fin_two.2 ⟨?_, ?_⟩) (Fin.forall_fin_two.2 ⟨?_, ?_⟩) ?_ ?_
  · show 0 < 1 - 5 * a₁
    linarith
  · show 0 < 1 - 5 * a₂
    linarith
  · exact fun x t hx ht => flat_start hp₁ W.over_pos hx ht
  · exact fun x t hx ht => flat_start hp₂ W.under_pos hx ht
  · intro x t hx ht
    refine Eq.trans ?_ (flat_stop hb hp₁ W.over_neg 1 hx ht)
    show b i₁ (t₁ + 5 * a₁ / 2 + (1 - 5 * a₁ - x), E₁ * t) =
      b i₁ (t₁ - 5 * a₁ / 2 - x + ((1 : ℤ) : ℝ), E₁ * t)
    congr 2
    push_cast
    ring
  · intro x t hx ht
    refine Eq.trans ?_ (flat_stop hb hp₂ W.under_neg 1 hx ht)
    show b i₂ (t₂ + 5 * a₂ / 2 + (1 - 5 * a₂ - x), E₂ * t) =
      b i₂ (t₂ - 5 * a₂ / 2 - x + ((1 : ℤ) : ℝ), E₂ * t)
    congr 2
    push_cast
    ring
  · intro i s t ht
    rw [W.mem_box i s t ht, Fin.exists_fin_two]
    have e₁ : (¬ ∃ N : ℤ, s - N ∈ Set.Icc (t₁ - 5 * a₁ / 2) (t₁ + 5 * a₁ / 2)) ↔
        ∃ N : ℤ, s - N ∈ Set.Ioo (t₁ + 5 * a₁ / 2) (t₁ + 5 * a₁ / 2 + (1 - 5 * a₁)) := by
      have h : t₁ - 5 * a₁ / 2 + 1 = t₁ + 5 * a₁ / 2 + (1 - 5 * a₁) := by ring
      rw [not_exists_int_mem_Icc_iff, h]
    have e₂ : (¬ ∃ N : ℤ, s - N ∈ Set.Icc (t₂ - 5 * a₂ / 2) (t₂ + 5 * a₂ / 2)) ↔
        ∃ N : ℤ, s - N ∈ Set.Ioo (t₂ + 5 * a₂ / 2) (t₂ + 5 * a₂ / 2 + (1 - 5 * a₂)) := by
      have h : t₂ - 5 * a₂ / 2 + 1 = t₂ + 5 * a₂ / 2 + (1 - 5 * a₂) := by ring
      rw [not_exists_int_mem_Icc_iff, h]
    have h12' : ¬ (i = i₁ ∧ i = i₂) := fun h => h12 (h.1.symm.trans h.2)
    show ¬ ((i = i₁ ∧ ∃ N : ℤ, s - N ∈ Set.Icc (t₁ - 5 * a₁ / 2) (t₁ + 5 * a₁ / 2)) ∨
        (i = i₂ ∧ ∃ N : ℤ, s - N ∈ Set.Icc (t₂ - 5 * a₂ / 2) (t₂ + 5 * a₂ / 2))) ↔
      (i ≠ i₁ ∧ i ≠ i₂) ∨
        (i = i₁ ∧ ∃ N : ℤ, s - N ∈ Set.Ioo (t₁ + 5 * a₁ / 2) (t₁ + 5 * a₁ / 2 + (1 - 5 * a₁))) ∨
        (i = i₂ ∧ ∃ N : ℤ, s - N ∈ Set.Ioo (t₂ + 5 * a₂ / 2) (t₂ + 5 * a₂ / 2 + (1 - 5 * a₂)))
    rw [← e₁, ← e₂]
    tauto
  · intro k k' x x' N hjk hx hx' hN
    obtain rfl : k = k' := injective_pair h12 hjk
    have hlen1 : (![1 - 5 * a₁, 1 - 5 * a₂] : Fin 2 → ℝ) k < 1 := by
      fin_cases k
      · show 1 - 5 * a₁ < 1
        linarith
      · show 1 - 5 * a₂ < 1
        linarith
    have hN0 : N = 0 := int_eq_zero (by linarith [hx.1, hx.2, hx'.1, hx'.2])
      (by linarith [hx.1, hx.2, hx'.1, hx'.2])
    subst hN0
    rw [Int.cast_zero, add_zero] at hN
    exact ⟨rfl, (add_left_cancel hN).symm⟩

/-- The cut of a self-crossing of a band: the two strips are the pieces of the band between
its two windows. -/
private theorem exists_isCrossingCut_of_eq {n : ℕ} {b : Fin n → ℝ × ℝ → V}
    (hb : IsBandFamily 𝓘(ℝ, V) b) {φ : E3 → V} {i : Fin n}
    {t₁ a₁ E₁ t₂ a₂ E₂ : ℝ} {d₁ d₁' d₂ d₂' : Fin 4}
    (W : Windows b (φ) i i t₁ a₁ E₁ t₂ a₂ E₂ d₁ d₁' d₂ d₂')
    (h1 : t₁ + 5 * a₁ / 2 < t₂ - 5 * a₂ / 2) (h2 : t₂ + 5 * a₂ / 2 < t₁ - 5 * a₁ / 2 + 1) :
    ∃ (m : ℕ) (bZ : Fin m → ℝ × ℝ → V) (Λ : Fin 2 → ℝ × ℝ → V) (len lS lE : Fin 2 → ℝ)
      (dS dE : Fin 2 → Fin 4), IsCrossingCut φ bZ Λ len lS lE dS dE ∧
      bandSet b \ φ '' crossBox =
        bandSet bZ ∪ ⋃ k, Λ k '' (Set.Ioo 0 (len k) ×ˢ Set.Icc (-1) 1) ∧
      (∀ x, ((∃ i s, b i (s, 0) = x) ∧ x ∉ φ '' crossBox) ↔
        ((∃ j s, bZ j (s, 0) = x) ∨ ∃ k, ∃ y ∈ Set.Ioo 0 (len k), Λ k (y, 0) = x)) ∧
      (∀ j, ∃ i, bZ j = b i) ∧
      (∀ k, ∃ (i : Fin n) (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧
        ∀ q : ℝ × ℝ, Λ k q = b i (a + w * q.1, e * q.2)) := by
  have hp₁ := W.pos₁
  have hp₂ := W.pos₂
  obtain rfl : E₁ = E₂ := W.same rfl
  refine exists_isCrossingCut_of_gaps hb (i₁ := i) (i₂ := i) ![i, i]
    ![t₁ + 5 * a₁ / 2, t₂ + 5 * a₂ / 2] ![E₁, E₁]
    ![t₂ - 5 * a₂ / 2 - (t₁ + 5 * a₁ / 2), t₁ - 5 * a₁ / 2 + 1 - (t₂ + 5 * a₂ / 2)]
    ![a₁, a₂] ![a₂, a₁] ![d₁, d₂] ![d₂', d₁'] (Fin.forall_fin_two.2 ⟨W.abs₁, W.abs₁⟩)
    (Fin.forall_fin_two.2 ⟨Or.inl rfl, Or.inl rfl⟩) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    (Fin.forall_fin_two.2 ⟨hp₁, hp₂⟩) (Fin.forall_fin_two.2 ⟨hp₂, hp₁⟩)
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨W.ne₃.2.1, W.ne₁⟩,
      Fin.forall_fin_two.2 ⟨W.ne₂, W.ne₃.2.2.1.symm⟩⟩)
    (injective_pair W.ne₃.1) (injective_pair W.ne₃.2.2.2.symm)
    (Fin.forall_fin_two.2 ⟨?_, ?_⟩) (Fin.forall_fin_two.2 ⟨?_, ?_⟩) ?_ ?_
  · show 0 < t₂ - 5 * a₂ / 2 - (t₁ + 5 * a₁ / 2)
    linarith
  · show 0 < t₁ - 5 * a₁ / 2 + 1 - (t₂ + 5 * a₂ / 2)
    linarith
  · exact fun x t hx ht => flat_start hp₁ W.over_pos hx ht
  · exact fun x t hx ht => flat_start hp₂ W.under_pos hx ht
  · intro x t hx ht
    refine Eq.trans ?_ (flat_stop hb hp₂ W.under_neg 0 hx ht)
    show b i (t₁ + 5 * a₁ / 2 + (t₂ - 5 * a₂ / 2 - (t₁ + 5 * a₁ / 2) - x), E₁ * t) =
      b i (t₂ - 5 * a₂ / 2 - x + ((0 : ℤ) : ℝ), E₁ * t)
    congr 2
    push_cast
    ring
  · intro x t hx ht
    refine Eq.trans ?_ (flat_stop hb hp₁ W.over_neg 1 hx ht)
    show b i (t₂ + 5 * a₂ / 2 + (t₁ - 5 * a₁ / 2 + 1 - (t₂ + 5 * a₂ / 2) - x), E₁ * t) =
      b i (t₁ - 5 * a₁ / 2 - x + ((1 : ℤ) : ℝ), E₁ * t)
    congr 2
    push_cast
    ring
  · intro i' s t ht
    rw [W.mem_box i' s t ht, Fin.exists_fin_two]
    have e := not_exists_int_mem_Icc_and_iff (s := s)
      (show t₁ - 5 * a₁ / 2 < t₁ + 5 * a₁ / 2 by linarith) h1
      (show t₂ - 5 * a₂ / 2 < t₂ + 5 * a₂ / 2 by linarith) h2
    show ¬ ((i' = i ∧ ∃ N : ℤ, s - N ∈ Set.Icc (t₁ - 5 * a₁ / 2) (t₁ + 5 * a₁ / 2)) ∨
        (i' = i ∧ ∃ N : ℤ, s - N ∈ Set.Icc (t₂ - 5 * a₂ / 2) (t₂ + 5 * a₂ / 2))) ↔
      (i' ≠ i ∧ i' ≠ i) ∨
        (i' = i ∧ ∃ N : ℤ, s - N ∈ Set.Ioo (t₁ + 5 * a₁ / 2)
          (t₁ + 5 * a₁ / 2 + (t₂ - 5 * a₂ / 2 - (t₁ + 5 * a₁ / 2)))) ∨
        (i' = i ∧ ∃ N : ℤ, s - N ∈ Set.Ioo (t₂ + 5 * a₂ / 2)
          (t₂ + 5 * a₂ / 2 + (t₁ - 5 * a₁ / 2 + 1 - (t₂ + 5 * a₂ / 2))))
    rw [add_sub_cancel, add_sub_cancel]
    tauto
  · intro k k' x x' N _ hx hx' hN
    fin_cases k <;> fin_cases k'
    · change x ∈ Set.Icc 0 (t₂ - 5 * a₂ / 2 - (t₁ + 5 * a₁ / 2)) at hx
      change x' ∈ Set.Icc 0 (t₂ - 5 * a₂ / 2 - (t₁ + 5 * a₁ / 2)) at hx'
      change t₁ + 5 * a₁ / 2 + x' = t₁ + 5 * a₁ / 2 + x + N at hN
      have hN0 : N = 0 := int_eq_zero (by linarith [hx.1, hx.2, hx'.1, hx'.2])
        (by linarith [hx.1, hx.2, hx'.1, hx'.2])
      subst hN0
      rw [Int.cast_zero, add_zero] at hN
      exact ⟨rfl, (add_left_cancel hN).symm⟩
    · exfalso
      change x ∈ Set.Icc 0 (t₂ - 5 * a₂ / 2 - (t₁ + 5 * a₁ / 2)) at hx
      change x' ∈ Set.Icc 0 (t₁ - 5 * a₁ / 2 + 1 - (t₂ + 5 * a₂ / 2)) at hx'
      change t₂ + 5 * a₂ / 2 + x' = t₁ + 5 * a₁ / 2 + x + N at hN
      have hN0 : N = 0 := int_eq_zero (by linarith [hx.1, hx.2, hx'.1, hx'.2])
        (by linarith [hx.1, hx.2, hx'.1, hx'.2])
      subst hN0
      rw [Int.cast_zero, add_zero] at hN
      linarith [hx.1, hx.2, hx'.1, hx'.2]
    · exfalso
      change x ∈ Set.Icc 0 (t₁ - 5 * a₁ / 2 + 1 - (t₂ + 5 * a₂ / 2)) at hx
      change x' ∈ Set.Icc 0 (t₂ - 5 * a₂ / 2 - (t₁ + 5 * a₁ / 2)) at hx'
      change t₁ + 5 * a₁ / 2 + x' = t₂ + 5 * a₂ / 2 + x + N at hN
      have hN0 : N = 0 := int_eq_zero (by linarith [hx.1, hx.2, hx'.1, hx'.2])
        (by linarith [hx.1, hx.2, hx'.1, hx'.2])
      subst hN0
      rw [Int.cast_zero, add_zero] at hN
      linarith [hx.1, hx.2, hx'.1, hx'.2]
    · change x ∈ Set.Icc 0 (t₁ - 5 * a₁ / 2 + 1 - (t₂ + 5 * a₂ / 2)) at hx
      change x' ∈ Set.Icc 0 (t₁ - 5 * a₁ / 2 + 1 - (t₂ + 5 * a₂ / 2)) at hx'
      change t₂ + 5 * a₂ / 2 + x' = t₂ + 5 * a₂ / 2 + x + N at hN
      have hN0 : N = 0 := int_eq_zero (by linarith [hx.1, hx.2, hx'.1, hx'.2])
        (by linarith [hx.1, hx.2, hx'.1, hx'.2])
      subst hN0
      rw [Int.cast_zero, add_zero] at hN
      exact ⟨rfl, (add_left_cancel hN).symm⟩

/-- **The outside of a crossing in a chart.**  Let the chart `φ` be injective on the standard
ball, and let a family of bands be the standard crossing in the image of the box, the two bands
of the crossing being lengthwise pieces of bands of the family, with the same side up on both
strands.  Outside the image of the box the family is the union of the bands which miss the box
and of two strips which form a cut: the set of the bands outside the box is the union of the
bands `bZ` and of the two strips between their ends, and so for the cores; the bands `bZ` are
bands of the family, and the two strips are lengthwise pieces of bands of the family. -/
theorem exists_isCrossingCut_of_chart {n : ℕ} {b : Fin n → ℝ × ℝ → V}
    (hb : IsBandFamily 𝓘(ℝ, V) b) {φ : E3 → V} (hinj : Set.InjOn φ standardBall)
    (hover : IsCrossStrip b φ overStrip) (hunder : IsCrossStrip b φ underStrip)
    (hinter : bandSet b ∩ φ '' crossBox = φ '' (crossingTangle ∩ crossBox))
    (hside : SameSideUp b φ) :
    ∃ (m : ℕ) (bZ : Fin m → ℝ × ℝ → V) (Λ : Fin 2 → ℝ × ℝ → V) (len lS lE : Fin 2 → ℝ)
      (dS dE : Fin 2 → Fin 4), IsCrossingCut φ bZ Λ len lS lE dS dE ∧
      bandSet b \ φ '' crossBox =
        bandSet bZ ∪ ⋃ k, Λ k '' (Set.Ioo 0 (len k) ×ˢ Set.Icc (-1) 1) ∧
      (∀ x, ((∃ i s, b i (s, 0) = x) ∧ x ∉ φ '' crossBox) ↔
        ((∃ j s, bZ j (s, 0) = x) ∨ ∃ k, ∃ y ∈ Set.Ioo 0 (len k), Λ k (y, 0) = x)) ∧
      (∀ j, ∃ i, bZ j = b i) ∧
      (∀ k, ∃ (i : Fin n) (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧
        ∀ q : ℝ × ℝ, Λ k q = b i (a + w * q.1, e * q.2)) := by
  obtain ⟨i₁, t₁, c₁, e₁, hc₁, he₁, ho⟩ := hover
  obtain ⟨i₂, t₂, c₂, e₂, hc₂, he₂, hu⟩ := hunder
  by_cases h12 : i₁ = i₂
  · subst h12
    obtain ⟨N, hN⟩ := exists_int_sub_mem_Ico (t₁ - 5 * |c₁| / 2) t₂
    have hu' : ∀ y ∈ Set.Icc (-3 : ℝ) 3, ∀ s ∈ Set.Icc (-1 : ℝ) 1,
        b i₁ (t₂ - N + c₂ * y, e₂ * s) = φ (underStrip (y, s)) := by
      intro y hy s hs'
      rw [← hu y hy s hs', ← hb.apply_add_int i₁ (t₂ - N + c₂ * y) (e₂ * s) N]
      congr 2
      ring
    obtain ⟨E₁, E₂, d₁, d₁', d₂, d₂', W⟩ := windows_of_witness hb hinj hinter
      hc₁ he₁ hc₂ he₂ ho hu'
      (fun _ => hside i₁ t₁ c₁ e₁ (t₂ - N) c₂ e₂ hc₁ hc₂ he₁ he₂ ho hu')
    have hp₁ : 0 < |c₁| := abs_pos.2 hc₁
    have hp₂ : 0 < |c₂| := abs_pos.2 hc₂
    have hdisj : ∀ (s : ℝ) (M M' : ℤ),
        s - M ∈ Set.Icc (t₁ - 5 * |c₁| / 2) (t₁ + 5 * |c₁| / 2) →
        s - M' ∈ Set.Icc (t₂ - N - 5 * |c₂| / 2) (t₂ - N + 5 * |c₂| / 2) → False := by
      intro s M M' hM hM'
      obtain ⟨x, u, hx₁, hu₁, heq⟩ :=
        exists_eq_of_mem_window hb hc₁ he₁ ho (s := s) (t := 0) (by simp) hM
      obtain ⟨x', u', hx₂, hu₂, heq'⟩ :=
        exists_eq_of_mem_window hb hc₂ he₂ hu' (s := s) (t := 0) (by simp) hM'
      exact overStrip_ne_underStrip (p := (x, u)) (q := (x', u')) (abs_le.1 hu₁)
        (hinj (crossBox_subset_standardBall (overStrip_mem_crossBox hx₁ hu₁))
          (crossBox_subset_standardBall (underStrip_mem_crossBox hx₂ hu₂))
          (heq.symm.trans heq'))
    have h0 : ∀ s : ℝ, s - ((0 : ℤ) : ℝ) = s := fun s => by rw [Int.cast_zero, sub_zero]
    have hlt : t₁ + 5 * |c₁| / 2 < t₂ - N := by
      by_contra hcon
      refine hdisj (t₂ - N) 0 0 ?_ ?_
      · rw [h0]
        exact ⟨hN.1, not_lt.1 hcon⟩
      · rw [h0]
        exact ⟨by linarith, by linarith⟩
    refine exists_isCrossingCut_of_eq hb W ?_ ?_
    · by_contra hcon
      refine hdisj (t₁ + 5 * |c₁| / 2) 0 0 ?_ ?_
      · rw [h0]
        exact ⟨by linarith, le_rfl⟩
      · rw [h0]
        exact ⟨not_lt.1 hcon, by linarith⟩
    · by_contra hcon
      refine hdisj (t₁ - 5 * |c₁| / 2 + 1) 1 0 ?_ ?_
      · rw [Int.cast_one, add_sub_cancel_right]
        exact ⟨le_rfl, by linarith⟩
      · rw [h0]
        exact ⟨by linarith [hN.2], not_lt.1 hcon⟩
  · obtain ⟨E₁, E₂, d₁, d₁', d₂, d₂', W⟩ := windows_of_witness hb hinj hinter
      hc₁ he₁ hc₂ he₂ ho hu (fun h => absurd h h12)
    exact exists_isCrossingCut_of_ne hb W h12

/-- **The outside of a standard crossing.**  A family of bands with a standard crossing, on
whose two strands the same side is up, is, outside the box of the crossing, the union of the
bands which miss the box and of two strips which form a cut: the set of the bands outside the
box is the union of the bands `bZ` and of the two strips between their ends, and so for the
cores; the bands `bZ` are bands of the family, and the two strips are lengthwise pieces of bands
of the family. -/
theorem IsStandardCrossing.exists_isCrossingCut {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    {hb : IsBandFamily 𝓘(ℝ, E3) b} {D : PlaneDiagram n} {q₀ : E3} {ε η : ℝ}
    (hs : IsStandardCrossing b hb D q₀ ε η) (hside : SameSideUp b (boxChart q₀ ε η)) :
    ∃ (m : ℕ) (bZ : Fin m → ℝ × ℝ → E3) (Λ : Fin 2 → ℝ × ℝ → E3) (len lS lE : Fin 2 → ℝ)
      (dS dE : Fin 2 → Fin 4), IsCrossingCut (boxChart q₀ ε η) bZ Λ len lS lE dS dE ∧
      bandSet b \ boxChart q₀ ε η '' crossBox =
        bandSet bZ ∪ ⋃ k, Λ k '' (Set.Ioo 0 (len k) ×ˢ Set.Icc (-1) 1) ∧
      (∀ x, ((∃ i s, b i (s, 0) = x) ∧ x ∉ boxChart q₀ ε η '' crossBox) ↔
        ((∃ j s, bZ j (s, 0) = x) ∨ ∃ k, ∃ y ∈ Set.Ioo 0 (len k), Λ k (y, 0) = x)) ∧
      (∀ j, ∃ i, bZ j = b i) ∧
      (∀ k, ∃ (i : Fin n) (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧
        ∀ q : ℝ × ℝ, Λ k q = b i (a + w * q.1, e * q.2)) :=
  exists_isCrossingCut_of_chart hb (boxChart_injective hs.pos_fst.ne' hs.pos_snd.ne').injOn
    hs.cross_over hs.cross_under hs.inter hside

end KauffmanSphere

end Skein
