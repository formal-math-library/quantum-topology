/-
The image of the first lift in the plumbing of two bands: its point on the ray from the centre of
the second hole, and the position of its far points.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingBounds
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingInterior
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingLoops
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# The ray and the far points of the first loop of the plumbing

The image in the plane of the lift `Skein.TwicePuncturedDisc.Plumbing.loopY` of the curve of slope
`(0, 1)` of the punctured torus is a closed curve around the second hole of the twice-punctured
disc.  This file proves two of the facts which make it a curve in polar form about the centre
`(2, 0)` of that hole:

* it meets the ray `y = 0`, `x > 2` from the centre once in each period, at the parameter where
  the angle of the band is a quarter of a turn;
* each of its points is at distance at most `3` from the centre, or lies in the sector
  `(x - 2)² < 15 y²` of the directions which miss the first hole.

## Main results

* `Skein.TwicePuncturedDisc.Plumbing.exists_ray_loopY`: the ray.
* `Skein.TwicePuncturedDisc.Plumbing.far_loopY`: the far points.
-/

open Real
open scoped ContDiff Real Topology

noncomputable section

namespace Skein.TwicePuncturedDisc.Plumbing

/-! ### Points of the fold near the figure-eight curve -/

/-- A point `(X, Y) = (10/3 N s / n, 10/3 N μ c / n)` of the fold whose parameter `μ` differs from
`s` by at most `δ ≤ 1/40` lies within `√111 δ` of the point `(10/3 s, 10/3 s c)` of the
figure-eight curve. -/
theorem sq_dist_eight_le {μ s c N n δ : ℝ} (hsc : s ^ 2 + c ^ 2 = 1) (hN : 0 < N)
    (hN2 : N ^ 2 = 1 + 16 / 9 * μ ^ 2) (hn : 0 < n) (hn2 : n ^ 2 = 1 + 16 / 9 * s ^ 2)
    (hμ : |μ - s| ≤ δ) (hδ : δ ≤ 1 / 40) :
    (10 / 3 * N * s / n - 10 / 3 * s) ^ 2 + (10 / 3 * N * μ * c / n - 10 / 3 * s * c) ^ 2 ≤
      111 * δ ^ 2 := by
  set X := 10 / 3 * N * s / n with hXdef
  set Y := 10 / 3 * N * μ * c / n with hYdef
  have hX : X * n = 10 / 3 * N * s := div_mul_cancel₀ _ hn.ne'
  have hY : Y * n = 10 / 3 * N * μ * c := div_mul_cancel₀ _ hn.ne'
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hμ
  have hμ' := abs_le.1 hμ
  have hε : (μ - s) ^ 2 ≤ δ ^ 2 := by
    rw [← sq_abs (μ - s)]
    exact pow_le_pow_left₀ (abs_nonneg _) hμ 2
  have hs2 : s ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
  have hc2 : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
  have hn1 : 1 ≤ n ^ 2 := by
    rw [hn2]
    nlinarith [sq_nonneg s]
  have hNn : (N - n) ^ 2 ≤ 16 / 9 * δ ^ 2 :=
    (PlumbingBounds.sq_sub_le hN hN2 hn hn2).trans (by linarith)
  have hd1 : (X - 10 / 3 * s) ^ 2 ≤ 64 / 9 * δ ^ 2 := by
    have e : (X - 10 / 3 * s) * n = 10 / 3 * s * (N - n) := by
      rw [sub_mul, hX]
      ring
    have e2 : (X - 10 / 3 * s) ^ 2 * n ^ 2 = 100 / 9 * (s ^ 2 * (N - n) ^ 2) := by
      rw [← mul_pow, e]
      ring
    have hsn : s ^ 2 ≤ 9 / 25 * n ^ 2 := by
      rw [hn2]
      nlinarith
    have h1 : s ^ 2 * (N - n) ^ 2 ≤ 9 / 25 * n ^ 2 * (16 / 9 * δ ^ 2) :=
      mul_le_mul hsn hNn (sq_nonneg _) (by positivity)
    have h2 : (X - 10 / 3 * s) ^ 2 * n ^ 2 ≤ 64 / 9 * δ ^ 2 * n ^ 2 := by
      rw [e2]
      linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hN2le : N ^ 2 ≤ 2581 / 900 := by
    have h1 : |s| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
    have h2 := abs_le.1 h1
    have h3 : μ ^ 2 ≤ (41 / 40) ^ 2 := by nlinarith
    rw [hN2]
    linarith
  have hd2 : (Y - 10 / 3 * s * c) ^ 2 ≤ 100 / 9 * ((2 * (2581 / 900) + 32 / 9) * δ ^ 2) := by
    have e : (Y - 10 / 3 * s * c) * n = 10 / 3 * c * (N * (μ - s) + s * (N - n)) := by
      rw [sub_mul, hY]
      ring
    have e2 : (Y - 10 / 3 * s * c) ^ 2 * n ^ 2 =
        100 / 9 * (c ^ 2 * (N * (μ - s) + s * (N - n)) ^ 2) := by
      rw [← mul_pow, e]
      ring
    have h1 : (N * (μ - s) + s * (N - n)) ^ 2 ≤
        2 * (N ^ 2 * (μ - s) ^ 2) + 2 * (s ^ 2 * (N - n) ^ 2) := by
      nlinarith [sq_nonneg (N * (μ - s) - s * (N - n))]
    have h2 : N ^ 2 * (μ - s) ^ 2 ≤ 2581 / 900 * δ ^ 2 :=
      mul_le_mul hN2le hε (sq_nonneg _) (by norm_num)
    have h3 : s ^ 2 * (N - n) ^ 2 ≤ 1 * (16 / 9 * δ ^ 2) :=
      mul_le_mul hs2 hNn (sq_nonneg _) (by norm_num)
    have h4 : (N * (μ - s) + s * (N - n)) ^ 2 ≤ (2 * (2581 / 900) + 32 / 9) * δ ^ 2 := by
      linarith
    have h5 : c ^ 2 * (N * (μ - s) + s * (N - n)) ^ 2 ≤
        1 * ((2 * (2581 / 900) + 32 / 9) * δ ^ 2) :=
      mul_le_mul hc2 h4 (sq_nonneg _) (by positivity)
    have h6 : (Y - 10 / 3 * s * c) ^ 2 ≤ (Y - 10 / 3 * s * c) ^ 2 * n ^ 2 :=
      le_mul_of_one_le_right (sq_nonneg _) hn1
    rw [e2] at h6
    linarith
  nlinarith [sq_nonneg δ]

/-- A point of the fold over the right lobe of the figure-eight curve, with parameter `μ` within
`1/40` of `s ≥ 0`, is at distance at most `3` from the point `(2, 0)`. -/
theorem far_of_nonneg {μ s c N n : ℝ} (hsc : s ^ 2 + c ^ 2 = 1) (hN : 0 < N)
    (hN2 : N ^ 2 = 1 + 16 / 9 * μ ^ 2) (hn : 0 < n) (hn2 : n ^ 2 = 1 + 16 / 9 * s ^ 2)
    (hμ : |μ - s| ≤ 1 / 40) (hs : 0 ≤ s) :
    (10 / 3 * N * s / n - 2) ^ 2 + (10 / 3 * N * μ * c / n) ^ 2 ≤ 9 := by
  have hd := sq_dist_eight_le hsc hN hN2 hn hn2 hμ le_rfl
  have hs1 : s ≤ 1 := by nlinarith [sq_nonneg c]
  have hc : c ^ 2 = 1 - s ^ 2 := by linarith
  have hE1 : (10 / 3 * s - 2) ^ 2 ≤ 4 := by nlinarith
  have hE2 : (10 / 3 * s * c) ^ 2 ≤ 25 / 9 := by
    have e : (10 / 3 * s * c) ^ 2 = 100 / 9 * (s ^ 2 * (1 - s ^ 2)) := by
      rw [mul_pow, hc]
      ring
    rw [e]
    nlinarith [sq_nonneg (s ^ 2 - 1 / 2)]
  have h := PlumbingBounds.add_sq_add_sq_le (10 / 3 * s - 2) (10 / 3 * s * c)
    (10 / 3 * N * s / n - 10 / 3 * s) (10 / 3 * N * μ * c / n - 10 / 3 * s * c)
  rw [add_sub_cancel, show 10 / 3 * s - 2 + (10 / 3 * N * s / n - 10 / 3 * s) =
    10 / 3 * N * s / n - 2 by ring] at h
  linarith

/-- A point of the fold over the part `-1/4 ≤ s ≤ 0` of the left lobe of the figure-eight curve,
with parameter `μ` within `1/1250` of `s`, is at distance at most `3` from the point `(2, 0)`. -/
theorem far_of_small {μ s c N n : ℝ} (hsc : s ^ 2 + c ^ 2 = 1) (hN : 0 < N)
    (hN2 : N ^ 2 = 1 + 16 / 9 * μ ^ 2) (hn : 0 < n) (hn2 : n ^ 2 = 1 + 16 / 9 * s ^ 2)
    (hμ : |μ - s| ≤ 1 / 1250) (hs : s ≤ 0) (hs' : -(1 / 4) ≤ s) :
    (10 / 3 * N * s / n - 2) ^ 2 + (10 / 3 * N * μ * c / n) ^ 2 ≤ 9 := by
  have hd := sq_dist_eight_le hsc hN hN2 hn hn2 hμ (by norm_num)
  have hc2 : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
  have hE1 : (10 / 3 * s - 2) ^ 2 ≤ (17 / 6) ^ 2 := by nlinarith
  have hE2 : (10 / 3 * s * c) ^ 2 ≤ 25 / 36 := by
    have hs2 : s ^ 2 ≤ 1 / 16 := by nlinarith
    have e : (10 / 3 * s * c) ^ 2 = 100 / 9 * (s ^ 2 * c ^ 2) := by ring
    rw [e]
    nlinarith [mul_le_mul hs2 hc2 (sq_nonneg c) (by norm_num : (0 : ℝ) ≤ 1 / 16)]
  have key : ∀ a d : ℝ, (a + d) ^ 2 ≤ 51 / 50 * a ^ 2 + 51 * d ^ 2 := fun a d => by
    nlinarith [sq_nonneg (a - 50 * d)]
  have h1 := key (10 / 3 * s - 2) (10 / 3 * N * s / n - 10 / 3 * s)
  have h2 := key (10 / 3 * s * c) (10 / 3 * N * μ * c / n - 10 / 3 * s * c)
  rw [show 10 / 3 * s - 2 + (10 / 3 * N * s / n - 10 / 3 * s) = 10 / 3 * N * s / n - 2 by ring]
    at h1
  rw [add_sub_cancel] at h2
  norm_num at hd
  linarith

/-- A point of the fold over the part `-37/100 ≤ s ≤ -1/4` of the left lobe of the figure-eight
curve, with parameter `μ ≤ s + 1/1250`, lies in the sector `(X - 2)² < 15 Y²`. -/
theorem far_of_neg {μ s c N n : ℝ} (hsc : s ^ 2 + c ^ 2 = 1) (hN : 0 < N)
    (hN2 : N ^ 2 = 1 + 16 / 9 * μ ^ 2) (hn : 0 < n) (hn2 : n ^ 2 = 1 + 16 / 9 * s ^ 2)
    (hμ : μ ≤ s + 1 / 1250) (hs : s ≤ -(1 / 4)) (hs' : -(37 / 100) ≤ s) :
    (10 / 3 * N * s / n - 2) ^ 2 + (10 / 3 * N * μ * c / n) ^ 2 <
      16 * (10 / 3 * N * μ * c / n) ^ 2 := by
  set X := 10 / 3 * N * s / n with hXdef
  set Y := 10 / 3 * N * μ * c / n with hYdef
  have hX : X * n = 10 / 3 * N * s := div_mul_cancel₀ _ hn.ne'
  have hY : Y * n = 10 / 3 * N * μ * c := div_mul_cancel₀ _ hn.ne'
  have hμs : μ ≤ 9968 / 10000 * s := by linarith
  have hμ2 : 9936 / 10000 * s ^ 2 ≤ μ ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hμs) (by linarith : (0 : ℝ) ≤ -(μ + 9968 / 10000 * s))]
  have hnN : n ≤ 1001 / 1000 * N := by
    have h : n ^ 2 ≤ (1001 / 1000 * N) ^ 2 := by
      rw [mul_pow, hN2, hn2]
      nlinarith
    exact le_of_sq_le_sq h (by positivity)
  have hA : (X - 2) ^ 2 * n ^ 2 ≤ 129 * (N ^ 2 * s ^ 2) := by
    have e : (X - 2) * n = -(10 / 3 * N * (-s) + 2 * n) := by
      rw [sub_mul, hX]
      ring
    have hNs : 0 ≤ N * (-s) := mul_nonneg hN.le (by linarith)
    have h1 : 0 ≤ 10 / 3 * N * (-s) + 2 * n := by nlinarith
    have h2 : 10 / 3 * N * (-s) + 2 * n ≤ 1135 / 100 * (N * (-s)) := by
      nlinarith [mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) / 4 ≤ -s) hN.le]
    have h3 : (10 / 3 * N * (-s) + 2 * n) ^ 2 ≤ (1135 / 100 * (N * (-s))) ^ 2 :=
      pow_le_pow_left₀ h1 h2 2
    rw [← mul_pow, e, neg_sq]
    nlinarith [sq_nonneg (N * s)]
  have hB : 142 * (N ^ 2 * s ^ 2) ≤ 15 * (Y ^ 2 * n ^ 2) := by
    have eY : Y ^ 2 * n ^ 2 = (10 / 3 * N * μ * c) ^ 2 := by rw [← mul_pow, hY]
    rw [eY]
    have hc : c ^ 2 = 1 - s ^ 2 := by linarith
    have hc' : 8631 / 10000 ≤ c ^ 2 := by
      rw [hc]
      nlinarith
    have e : 15 * (10 / 3 * N * μ * c) ^ 2 = 500 / 3 * (N ^ 2 * (μ ^ 2 * c ^ 2)) := by ring
    rw [e]
    have h1 : 9936 / 10000 * s ^ 2 * (8631 / 10000) ≤ μ ^ 2 * c ^ 2 :=
      mul_le_mul hμ2 hc' (by norm_num) (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg N), mul_nonneg (sq_nonneg N) (sq_nonneg s)]
  have hpos : 0 < N ^ 2 * s ^ 2 := by
    have : s ≠ 0 := by linarith
    positivity
  have hn2pos : 0 < n ^ 2 := by positivity
  have h : (X - 2) ^ 2 * n ^ 2 < 15 * Y ^ 2 * n ^ 2 := by nlinarith
  have := lt_of_mul_lt_mul_right h hn2pos.le
  linarith

/-- A point of the fold with angle of sine at most `S` in absolute value and parameter `μ ≥ S`,
where `35/100 ≤ S ≤ 44/100`, lies in the sector `(X - 2)² < 15 Y²`. -/
theorem far_of_strip {μ s c S N n : ℝ} (hsc : s ^ 2 + c ^ 2 = 1) (hN : 0 < N)
    (hN2 : N ^ 2 = 1 + 16 / 9 * μ ^ 2) (hn : 0 < n) (hn2 : n ^ 2 = 1 + 16 / 9 * s ^ 2)
    (hS : 35 / 100 ≤ S) (hS' : S ≤ 44 / 100) (hs : |s| ≤ S) (hμ : S ≤ μ) :
    (10 / 3 * N * s / n - 2) ^ 2 + (10 / 3 * N * μ * c / n) ^ 2 <
      16 * (10 / 3 * N * μ * c / n) ^ 2 := by
  set X := 10 / 3 * N * s / n with hXdef
  set Y := 10 / 3 * N * μ * c / n with hYdef
  have hX : X * n = 10 / 3 * N * s := div_mul_cancel₀ _ hn.ne'
  have hY : Y * n = 10 / 3 * N * μ * c := div_mul_cancel₀ _ hn.ne'
  have hs' := abs_le.1 hs
  have hs2 : s ^ 2 ≤ S ^ 2 := by nlinarith [hs'.1, hs'.2]
  have hS2 : S ^ 2 ≤ μ ^ 2 := by nlinarith
  have hnN : n ≤ N := by
    have h : n ^ 2 ≤ N ^ 2 := by
      rw [hN2, hn2]
      linarith
    exact le_of_sq_le_sq h hN.le
  have hA : (X - 2) ^ 2 * n ^ 2 ≤ 121 / 10 * N ^ 2 := by
    have e : (X - 2) * n = 10 / 3 * N * s - 2 * n := by
      rw [sub_mul, hX]
    have h1 : |10 / 3 * N * s - 2 * n| ≤ 52 / 15 * N := by
      rw [abs_le]
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left hs'.1 hN.le, mul_le_mul_of_nonneg_left hS' hN.le]
      · nlinarith [mul_le_mul_of_nonneg_left hs'.2 hN.le, mul_le_mul_of_nonneg_left hS' hN.le]
    have h3 : (10 / 3 * N * s - 2 * n) ^ 2 ≤ (52 / 15 * N) ^ 2 := by
      rw [← sq_abs (10 / 3 * N * s - 2 * n)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [← mul_pow, e]
    nlinarith [sq_nonneg N]
  have hB : 16 * N ^ 2 ≤ 15 * (Y ^ 2 * n ^ 2) := by
    have eY : Y ^ 2 * n ^ 2 = (10 / 3 * N * μ * c) ^ 2 := by rw [← mul_pow, hY]
    rw [eY]
    have hc : c ^ 2 = 1 - s ^ 2 := by linarith
    have hc' : 8064 / 10000 ≤ c ^ 2 := by
      rw [hc]
      nlinarith
    have hμ2 : 1225 / 10000 ≤ μ ^ 2 := by nlinarith
    have e : 15 * (10 / 3 * N * μ * c) ^ 2 = 500 / 3 * (N ^ 2 * (μ ^ 2 * c ^ 2)) := by ring
    rw [e]
    have h1 : 1225 / 10000 * (8064 / 10000) ≤ μ ^ 2 * c ^ 2 :=
      mul_le_mul hμ2 hc' (by norm_num) (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg N)]
  have hpos : 0 < N ^ 2 := by positivity
  have hn2pos : 0 < n ^ 2 := by positivity
  have h : (X - 2) ^ 2 * n ^ 2 < 15 * Y ^ 2 * n ^ 2 := by nlinarith
  have := lt_of_mul_lt_mul_right h hn2pos.le
  linarith

/-! ### The same for the fold -/

/-- For `|μ - sin ϑ| ≤ 1/40` and `0 ≤ sin ϑ`, the point `(foldX μ ϑ, foldY μ ϑ)` of the fold is at
distance at most `3` from the point `(2, 0)`. -/
theorem far_fold_of_nonneg {μ ϑ : ℝ} (hμ : |μ - sin ϑ| ≤ 1 / 40) (hs : 0 ≤ sin ϑ) :
    (foldX μ ϑ - 2) ^ 2 + foldY μ ϑ ^ 2 ≤ 9 :=
  far_of_nonneg (sin_sq_add_cos_sq ϑ) (nrm_pos μ) (nrm_sq μ) (nrm_pos _) (nrm_sq _) hμ hs

/-- For `|μ - sin ϑ| ≤ 1/1250` and `-1/4 ≤ sin ϑ ≤ 0`, the point `(foldX μ ϑ, foldY μ ϑ)` of the
fold is at distance at most `3` from the point `(2, 0)`. -/
theorem far_fold_of_small {μ ϑ : ℝ} (hμ : |μ - sin ϑ| ≤ 1 / 1250) (hs : sin ϑ ≤ 0)
    (hs' : -(1 / 4) ≤ sin ϑ) : (foldX μ ϑ - 2) ^ 2 + foldY μ ϑ ^ 2 ≤ 9 :=
  far_of_small (sin_sq_add_cos_sq ϑ) (nrm_pos μ) (nrm_sq μ) (nrm_pos _) (nrm_sq _) hμ hs hs'

/-- If `μ ≤ sin ϑ + 1/1250` and `-37/100 ≤ sin ϑ ≤ -1/4`, then the coordinates `X = foldX μ ϑ` and
`Y = foldY μ ϑ` of the fold satisfy `(X - 2) ^ 2 + Y ^ 2 < 16 * Y ^ 2`. -/
theorem far_fold_of_neg {μ ϑ : ℝ} (hμ : μ ≤ sin ϑ + 1 / 1250) (hs : sin ϑ ≤ -(1 / 4))
    (hs' : -(37 / 100) ≤ sin ϑ) :
    (foldX μ ϑ - 2) ^ 2 + foldY μ ϑ ^ 2 < 16 * foldY μ ϑ ^ 2 :=
  far_of_neg (sin_sq_add_cos_sq ϑ) (nrm_pos μ) (nrm_sq μ) (nrm_pos _) (nrm_sq _) hμ hs hs'

/-- For `35/100 ≤ S ≤ 44/100`, `|sin ϑ| ≤ S` and `S ≤ μ`, the point of the fold with the coordinates
`X = foldX μ ϑ` and `Y = foldY μ ϑ` satisfies `(X - 2) ^ 2 + Y ^ 2 < 16 * Y ^ 2`. -/
theorem far_fold_of_strip {μ ϑ S : ℝ} (hS : 35 / 100 ≤ S) (hS' : S ≤ 44 / 100)
    (hs : |sin ϑ| ≤ S) (hμ : S ≤ μ) :
    (foldX μ ϑ - 2) ^ 2 + foldY μ ϑ ^ 2 < 16 * foldY μ ϑ ^ 2 :=
  far_of_strip (sin_sq_add_cos_sq ϑ) (nrm_pos μ) (nrm_sq μ) (nrm_pos _) (nrm_sq _) hS hS' hs hμ

/-- The second coordinate of the fold vanishes exactly where `μ = 0` or the cosine of the angle
vanishes. -/
theorem foldY_eq_zero_iff {μ ϑ : ℝ} : foldY μ ϑ = 0 ↔ μ = 0 ∨ cos ϑ = 0 := by
  unfold foldY
  have h1 := nrm_ne_zero μ
  have h2 := nrm_ne_zero (sin ϑ)
  simp [h1, h2]

/-- On the line `μ = 0` the first coordinate of the fold is at most `2`. -/
theorem foldX_zero_le (ϑ : ℝ) : foldX 0 ϑ ≤ 2 := by
  unfold foldX
  rw [nrm_zero, div_le_iff₀ (nrm_pos _)]
  have h1 := nrm_sq (sin ϑ)
  have h2 := nrm_pos (sin ϑ)
  have h3 := sin_sq_le_one ϑ
  by_contra h
  rw [not_le] at h
  have h4 : 0 < 10 / 3 * 1 * sin ϑ + 2 * nrm (sin ϑ) := by linarith
  nlinarith [mul_pos (sub_pos.2 h) h4]

/-- An angle between `0` and three quarters of a turn whose cosine vanishes is a quarter of a
turn. -/
theorem eq_pi_div_two_of_cos_eq_zero {x : ℝ} (h : cos x = 0) (h0 : 0 < x) (h1 : x < 3 * π / 2) :
    x = π / 2 := by
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 h
  have hpi := pi_pos
  have h2 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by
    by_contra hc
    rw [not_lt] at hc
    have : (2 * (k : ℝ) + 1) * π / 2 ≤ 0 := by nlinarith
    linarith
  have h3 : 2 * (k : ℝ) + 1 < 3 := by
    by_contra hc
    rw [not_lt] at hc
    have : 3 * π / 2 ≤ (2 * (k : ℝ) + 1) * π / 2 := by nlinarith
    linarith
  have hk0 : k = 0 := by
    have h4 : (0 : ℤ) < 2 * k + 1 := by exact_mod_cast h2
    have h5 : 2 * k + 1 < (3 : ℤ) := by exact_mod_cast h3
    omega
  rw [hk, hk0]
  simp

/-! ### The angle of the band along the first lift -/

/-- The angle of the band along the first lift is a strictly decreasing function of the signed
distance of the parameter to the nearest half-integer. -/
theorem loopAngle_lt {a b : ℝ} (h : a < b) :
    2 / 5 + 1 / 16 - b / 8 + (π - 1 / 8) * shear b <
      2 / 5 + 1 / 16 - a / 8 + (π - 1 / 8) * shear a := by
  have h1 := mul_le_mul_of_nonneg_left (antitone_shear h.le)
    (by linarith [pi_gt_three] : (0 : ℝ) ≤ π - 1 / 8)
  linarith

/-- Along the curve `loopY` the angle `bandAngle` is positive. -/
theorem bandAngle_loopY_pos (t : ℝ) : 0 < bandAngle (loopY t) := by
  rw [bandAngle_loopY]
  have h1 := abs_le.1 (abs_offHalf_le t)
  have h2 := mul_nonneg (by linarith [pi_gt_three] : (0 : ℝ) ≤ π - 1 / 8)
    (shear_nonneg (offHalf t))
  linarith [h1.2]

/-- Along the curve `loopY` the angle `bandAngle` is less than `3 * π / 2`. -/
theorem bandAngle_loopY_lt (t : ℝ) : bandAngle (loopY t) < 3 * π / 2 := by
  rw [bandAngle_loopY]
  have h1 := abs_le.1 (abs_offHalf_le t)
  have h2 := mul_le_mul_of_nonneg_left (shear_le_one (offHalf t))
    (by linarith [pi_gt_three] : (0 : ℝ) ≤ π - 1 / 8)
  linarith [h1.1, pi_gt_three]

/-- The angle of the band along the first lift is a quarter of a turn at one parameter of the
core of the band. -/
theorem exists_loopAngle_eq : ∃ ν₀ : ℝ, |ν₀| ≤ 1 / 100 ∧
    2 / 5 + 1 / 16 - ν₀ / 8 + (π - 1 / 8) * shear ν₀ = π / 2 := by
  have hpi := pi_gt_three
  have hpi' := pi_lt_d2
  have hf : ContinuousOn (fun ν : ℝ => 2 / 5 + 1 / 16 - ν / 8 + (π - 1 / 8) * shear ν)
      (Set.Icc (-(1 / 100)) (1 / 100)) :=
    ((continuous_const.sub (continuous_id.div_const 8)).add
      (continuous_const.mul contDiff_shear.continuous)).continuousOn
  have h := intermediate_value_Icc' (by norm_num : (-(1 / 100) : ℝ) ≤ 1 / 100) hf
  have hmem : π / 2 ∈ Set.Icc
      ((fun ν : ℝ => 2 / 5 + 1 / 16 - ν / 8 + (π - 1 / 8) * shear ν) (1 / 100))
      ((fun ν : ℝ => 2 / 5 + 1 / 16 - ν / 8 + (π - 1 / 8) * shear ν) (-(1 / 100))) := by
    simp only [shear_of_ge (le_refl (1 / 100 : ℝ)),
      shear_of_le (by norm_num : (-(1 / 100) : ℝ) ≤ -1 / 100)]
    constructor <;> norm_num <;> linarith
  obtain ⟨ν₀, hν₀, h0⟩ := h hmem
  exact ⟨ν₀, abs_le.2 ⟨hν₀.1, hν₀.2⟩, h0⟩

/-! ### The image of the first lift -/

/-- At a parameter `t` at distance less than `1/4` from a half-integer, the two coordinates of
`planeMap (loopY t)` are the fold of the coordinates `bandMu`, `bandAngle` of the band. -/
theorem planeMap_loopY_of_mem_band {t : ℝ} (ht : |offHalf t| < 1 / 4) :
    planeMap (loopY t) 0 = foldX (bandMu (loopY t)) (bandAngle (loopY t)) ∧
      planeMap (loopY t) 1 = foldY (bandMu (loopY t)) (bandAngle (loopY t)) := by
  rw [planeMap_of_mem_band (loopY_mem_band_iff.2 ht)]
  exact ⟨rfl, rfl⟩

/-- At a parameter `t` at distance at least `1/4` from every half-integer, the two coordinates of
`planeMap (loopY t)` are the fold of the coordinates `stripMu`, `stripAngle` of the strip. -/
theorem planeMap_loopY_of_notMem_band {t : ℝ} (ht : ¬|offHalf t| < 1 / 4) :
    planeMap (loopY t) 0 = foldX (stripMu (loopY t)) (stripAngle (loopY t)) ∧
      planeMap (loopY t) 1 = foldY (stripMu (loopY t)) (stripAngle (loopY t)) := by
  rw [planeMap_of_notMem_band (mt loopY_mem_band_iff.1 ht)]
  exact ⟨rfl, rfl⟩

/-- Off the band, the image of the first lift lies in the open upper half-plane. -/
theorem planeMap_loopY_one_pos {t : ℝ} (ht : ¬|offHalf t| < 1 / 4) :
    0 < planeMap (loopY t) 1 := by
  rw [(planeMap_loopY_of_notMem_band ht).2]
  have hs := loopY_mem_strip t
  have hb := stripBase_mem hs
  have hpi := pi_gt_three
  have hμ : 0 < stripMu (loopY t) :=
    lt_of_lt_of_le (sin_pos_of_pos_of_lt_pi hb.1 (by linarith)) (stripMu_mem (loopY t)).1
  have ha := abs_le.1 (abs_stripAngle_le hs)
  have hc : 0 < cos (stripAngle (loopY t)) :=
    cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  unfold foldY
  exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (nrm_pos _)) hμ) hc) (nrm_pos _)

/-- **The ray.**  The image of the first lift meets the ray from the centre `(2, 0)` of the second
hole through one of its points only at the parameters which differ from that of the point by an
integer. -/
theorem exists_ray_loopY : ∃ t₀ : ℝ, ∀ t : ℝ,
    (planeMap (loopY t) 0 - 2) * planeMap (loopY t₀) 1 =
        planeMap (loopY t) 1 * (planeMap (loopY t₀) 0 - 2) →
      0 < (planeMap (loopY t) 0 - 2) * (planeMap (loopY t₀) 0 - 2) +
        planeMap (loopY t) 1 * planeMap (loopY t₀) 1 →
      ∃ k : ℤ, t = t₀ + k := by
  obtain ⟨ν₀, hν₀, hΘ⟩ := exists_loopAngle_eq
  have hoff : offHalf (1 / 2 + ν₀) = ν₀ := by
    rw [offHalf_of_abs_lt (k := 0)]
    · simp
    · rw [Int.cast_zero, zero_add, add_sub_cancel_left]
      exact lt_of_le_of_lt hν₀ (by norm_num)
  have hband₀ : |offHalf (1 / 2 + ν₀)| < 1 / 4 := by
    rw [hoff]
    exact lt_of_le_of_lt hν₀ (by norm_num)
  have hang₀ : bandAngle (loopY (1 / 2 + ν₀)) = π / 2 := by
    rw [bandAngle_loopY, hoff]
    exact hΘ
  obtain ⟨hx₀, hy₀⟩ := planeMap_loopY_of_mem_band hband₀
  have hy0 : planeMap (loopY (1 / 2 + ν₀)) 1 = 0 := by
    rw [hy₀, hang₀, foldY, cos_pi_div_two]
    simp
  have hx0 : 2 < planeMap (loopY (1 / 2 + ν₀)) 0 := by
    have hμ : 0 < bandMu (loopY (1 / 2 + ν₀)) := by
      rw [bandMu, hang₀, sin_pi_div_two]
      have := neg_one_le_sin (π * offHalf (loopY (1 / 2 + ν₀)).2)
      linarith
    have h1 : 1 < nrm (bandMu (loopY (1 / 2 + ν₀))) := by
      have h2 := nrm_sq (bandMu (loopY (1 / 2 + ν₀)))
      have h3 := nrm_pos (bandMu (loopY (1 / 2 + ν₀)))
      nlinarith [sq_pos_of_pos hμ]
    rw [hx₀, hang₀, foldX, sin_pi_div_two, nrm_one]
    linarith
  refine ⟨1 / 2 + ν₀, fun t h1 h2 => ?_⟩
  rw [hy0, mul_zero] at h1
  rw [hy0, mul_zero, add_zero] at h2
  have hyt : planeMap (loopY t) 1 = 0 := by
    rcases mul_eq_zero.1 h1.symm with h | h
    · exact h
    · linarith
  have hxt : 2 < planeMap (loopY t) 0 := by
    by_contra hcon
    have : (planeMap (loopY t) 0 - 2) * (planeMap (loopY (1 / 2 + ν₀)) 0 - 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  by_cases hb : |offHalf t| < 1 / 4
  · obtain ⟨hx, hy⟩ := planeMap_loopY_of_mem_band hb
    rw [hy] at hyt
    rw [hx] at hxt
    have hcos : cos (bandAngle (loopY t)) = 0 := by
      rcases foldY_eq_zero_iff.1 hyt with h | h
      · rw [h] at hxt
        linarith [foldX_zero_le (bandAngle (loopY t))]
      · exact h
    have hang : bandAngle (loopY t) = π / 2 :=
      eq_pi_div_two_of_cos_eq_zero hcos (bandAngle_loopY_pos t) (bandAngle_loopY_lt t)
    have hν : offHalf t = ν₀ := by
      rw [bandAngle_loopY] at hang
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · linarith [loopAngle_lt h]
      · linarith [loopAngle_lt h]
    obtain ⟨k, hk⟩ := exists_eq_offHalf_add t
    refine ⟨k, ?_⟩
    rw [hν] at hk
    rw [hk]
    ring
  · linarith [planeMap_loopY_one_pos hb]

/-- **The far points.**  Each point of the image of the first lift is at distance at most `3`
from the centre `(2, 0)` of the second hole, or lies in the sector of the directions from that
centre which miss the first hole. -/
theorem far_loopY (t : ℝ) :
    (planeMap (loopY t) 0 - 2) ^ 2 + planeMap (loopY t) 1 ^ 2 ≤ 9 ∨
      (planeMap (loopY t) 0 - 2) ^ 2 + planeMap (loopY t) 1 ^ 2 <
        16 * planeMap (loopY t) 1 ^ 2 := by
  have hpi := pi_gt_three
  have hpi' := pi_lt_d2
  by_cases hb : |offHalf t| < 1 / 4
  · obtain ⟨hx, hy⟩ := planeMap_loopY_of_mem_band hb
    rw [hx, hy]
    have hb' := abs_lt.1 hb
    have hang := bandAngle_loopY t
    have hmu : bandMu (loopY t) - sin (bandAngle (loopY t)) = 1 / 40 * sin (π * offHalf t) := by
      rw [bandMu, loopY_snd]
      ring
    have h40 := abs_bandMu_sub_le (loopY t)
    rcases le_or_gt (1 / 100) (offHalf t) with h1 | h1
    · left
      have hs : 0 ≤ sin (bandAngle (loopY t)) := by
        rw [hang, shear_of_ge h1]
        exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      exact far_fold_of_nonneg h40 hs
    · rcases le_or_gt (offHalf t) (-(1 / 100)) with h2 | h2
      · right
        have hangB : bandAngle (loopY t) = 27 / 80 - offHalf t / 8 + π := by
          rw [hang, shear_of_le (by linarith)]
          ring
        have hx1 : 33875 / 100000 ≤ 27 / 80 - offHalf t / 8 := by linarith
        have hx2 : 27 / 80 - offHalf t / 8 ≤ 36875 / 100000 := by linarith
        have hsin : sin (bandAngle (loopY t)) = -sin (27 / 80 - offHalf t / 8) := by
          rw [hangB, sin_add_pi]
        have hsx1 : sin (27 / 80 - offHalf t / 8) ≤ 27 / 80 - offHalf t / 8 :=
          Real.sin_le (by linarith)
        have hsx2 := Real.sin_gt_sub_cube (by linarith : 0 < 27 / 80 - offHalf t / 8)
        have hx3 : (27 / 80 - offHalf t / 8) ^ 3 ≤ (36875 / 100000) ^ 3 :=
          pow_le_pow_left₀ (by linarith) hx2 3
        have hμle : bandMu (loopY t) ≤ sin (bandAngle (loopY t)) + 1 / 1250 := by
          have : sin (π * offHalf t) ≤ 0 :=
            sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith)
          linarith
        refine far_fold_of_neg hμle ?_ ?_
        · rw [hsin]
          norm_num at hx3
          linarith
        · rw [hsin]
          linarith
      · have hμ1250 : |bandMu (loopY t) - sin (bandAngle (loopY t))| ≤ 1 / 1250 := by
          rw [hmu, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 40)]
          have h3 : |sin (π * offHalf t)| ≤ |π * offHalf t| := Real.abs_sin_le_abs
          have h4 : |π * offHalf t| ≤ π * (1 / 100) := by
            rw [abs_mul, abs_of_pos pi_pos]
            exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) pi_pos.le
          linarith
        rcases le_or_gt 0 (sin (bandAngle (loopY t))) with hs | hs
        · left
          exact far_fold_of_nonneg h40 hs
        · rcases le_or_gt (-(1 / 4)) (sin (bandAngle (loopY t))) with hs4 | hs4
          · left
            exact far_fold_of_small hμ1250 hs.le hs4
          · right
            have hlow : -(37 / 100) ≤ sin (bandAngle (loopY t)) := by
              have hup : bandAngle (loopY t) ≤ π + 33875 / 100000 := by
                rw [hang]
                have := mul_le_mul_of_nonneg_left (shear_le_one (offHalf t))
                  (by linarith : (0 : ℝ) ≤ π - 1 / 8)
                linarith
              by_cases hle : bandAngle (loopY t) ≤ π
              · linarith [sin_nonneg_of_nonneg_of_le_pi (bandAngle_loopY_pos t).le hle]
              · rw [not_le] at hle
                have e : sin (bandAngle (loopY t)) = -sin (bandAngle (loopY t) - π) := by
                  rw [sin_sub_pi]
                  ring
                have := Real.sin_le (by linarith : 0 ≤ bandAngle (loopY t) - π)
                rw [e]
                linarith
            exact far_fold_of_neg (by linarith [(abs_le.1 hμ1250).2]) hs4.le hlow
  · right
    obtain ⟨hx, hy⟩ := planeMap_loopY_of_notMem_band hb
    rw [hx, hy]
    have hq : 1 / 100 ≤ |offHalf t| := by linarith [not_lt.1 hb]
    have hw : |offInt t| ≤ 1 / 4 := by
      have := abs_offInt_add_abs_offHalf t
      linarith [not_lt.1 hb]
    have hw' := abs_le.1 hw
    have hbase : stripBase (loopY t) = 2 / 5 - offInt t / 8 := stripBase_loopY hq
    have hb1 : 36875 / 100000 ≤ stripBase (loopY t) := by
      rw [hbase]
      linarith
    have hb2 : stripBase (loopY t) ≤ 43125 / 100000 := by
      rw [hbase]
      linarith
    have hS1 : 35 / 100 ≤ sin (stripBase (loopY t)) := by
      have h1 := Real.sin_gt_sub_cube (by linarith : 0 < stripBase (loopY t))
      have h2 : stripBase (loopY t) ^ 3 ≤ (43125 / 100000) ^ 3 :=
        pow_le_pow_left₀ (by linarith) hb2 3
      norm_num at h2
      linarith
    have hS2 : sin (stripBase (loopY t)) ≤ 44 / 100 :=
      (Real.sin_le (by linarith)).trans (by linarith)
    have hang := abs_le.1 (abs_stripAngle_le (loopY_mem_strip t))
    have hs : |sin (stripAngle (loopY t))| ≤ sin (stripBase (loopY t)) := by
      rw [abs_le]
      constructor
      · rw [← sin_neg]
        exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hang.1
      · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hang.2
    exact far_fold_of_strip hS1 hS2 hs (stripMu_mem (loopY t)).1

end Skein.TwicePuncturedDisc.Plumbing
