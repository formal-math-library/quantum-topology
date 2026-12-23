/-
Inequalities for the turning of a kinked curve, written in the coordinates of the fold, about the
point `(0, 1/4)`.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingCross
import Canon.Lemmas.Skein.TwicePuncturedDisc.Plumbing.Profiles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Turning about `(0, 1/4)` in the coordinates of the fold

A curve in the coordinates `(μ, ϑ)` of the fold turns counterclockwise about the point `(0, 1/4)`
where `μ' · leafTerm (1/4) μ ϑ + ϑ' · arcTerm (1/4) μ ϑ` is positive.  This file proves the
inequalities that decide the sign for the pieces of the kinked curve: the figure-eight curve
itself between its foot points at the angles `19/40` and `π + 13/40`, the curves
`μ = sin ϑ + const` close to it near the foot points at the angles `13/40` and `19/40`, and the
curves which pass from one foot point to its mirror image over an arch.

## Main results

* `Skein.TwicePuncturedDisc.Plumbing.cos_lt_sin_cube`: `cos ϑ / 4 < 10/3 sin³ ϑ` for
  `19/40 ≤ ϑ ≤ π + 13/40`, the sign on the figure-eight curve.
* `Skein.TwicePuncturedDisc.Plumbing.cos_mul_leafTerm_add_arcTerm_pos`,
  `Skein.TwicePuncturedDisc.Plumbing.cos_mul_leafTerm_add_arcTerm_neg`: the sign near the inner
  foot points (`0 ≤ ϑ ≤ 13/40`) and near the outer foot points (`19/40 ≤ ϑ ≤ 3/5`).
* `Skein.TwicePuncturedDisc.Plumbing.arch_pos`: the sign along a leaf, an arch and a leaf.
-/

open Real

namespace Skein.TwicePuncturedDisc.Plumbing

/-! ### Values of the sine and the cosine -/

/-- `sin (13/40) ≤ 8/25`. -/
theorem sin_thirteen_fortieths_le : sin (13 / 40) ≤ 8 / 25 := by
  have h := Real.sin_bound (x := 13 / 40) (by rw [abs_of_pos] <;> norm_num)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 13 / 40)] at h
  have h2 := (abs_le.1 h).2
  norm_num at h2 ⊢
  linarith

/-- `3/10 < sin (13/40)`. -/
theorem lt_sin_thirteen_fortieths : 3 / 10 < sin (13 / 40) := by
  have h := Real.sin_gt_sub_cube (x := 13 / 40) (by norm_num)
  norm_num at h ⊢
  linarith

/-- `947/1000 ≤ cos (13/40)`. -/
theorem le_cos_thirteen_fortieths : 947 / 1000 ≤ cos (13 / 40) := by
  have h := Real.one_sub_sq_div_two_le_cos (x := 13 / 40)
  norm_num at h ⊢
  linarith

/-- `227/500 ≤ sin (19/40)`. -/
theorem le_sin_nineteen_fortieths : 227 / 500 ≤ sin (19 / 40) := by
  have h := Real.sin_bound (x := 19 / 40) (by rw [abs_of_pos] <;> norm_num)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 19 / 40)] at h
  have h2 := (abs_le.1 h).1
  norm_num at h2 ⊢
  linarith

/-- `cos (19/40) ≤ 89/100`. -/
theorem cos_nineteen_fortieths_le : cos (19 / 40) ≤ 89 / 100 := by
  have h := Real.cos_bound (x := 19 / 40) (by rw [abs_of_pos] <;> norm_num)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 19 / 40)] at h
  have h2 := (abs_le.1 h).2
  norm_num at h2 ⊢
  linarith

/-- For `0 ≤ t ≤ 13/40` the sine is in `[0, 8/25]` and the cosine is at least `947/1000`. -/
theorem sin_cos_of_le_thirteen_fortieths {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 13 / 40) :
    0 ≤ sin t ∧ sin t ≤ 8 / 25 ∧ 947 / 1000 ≤ cos t := by
  have hpi := pi_gt_three
  exact ⟨sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith),
    (sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) ht1).trans
      sin_thirteen_fortieths_le,
    le_cos_thirteen_fortieths.trans (cos_le_cos_of_nonneg_of_le_pi ht0 (by linarith) ht1)⟩

/-- For `19/40 ≤ t ≤ π/2` the sine is at least `227/500` and the cosine at most `89/100`. -/
theorem sin_cos_of_nineteen_fortieths_le {t : ℝ} (ht0 : 19 / 40 ≤ t) (ht1 : t ≤ π / 2) :
    227 / 500 ≤ sin t ∧ cos t ≤ 89 / 100 := by
  have hpi := pi_gt_three
  exact ⟨le_sin_nineteen_fortieths.trans
      (sin_le_sin_of_le_of_le_pi_div_two (by linarith) ht1 ht0),
    (cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) ht0).trans
      cos_nineteen_fortieths_le⟩

/-! ### The figure-eight curve -/

/-- **The sign on the figure-eight curve.**  For `19/40 ≤ t ≤ π + 13/40` one has
`cos t / 4 < 10/3 sin³ t`: between the outer foot point of the right loop and the inner foot point
of the left loop, the figure-eight curve `t ↦ (10/3 sin t, 10/3 sin t cos t)` turns clockwise
about `(0, 1/4)`. -/
theorem cos_lt_sin_cube {t : ℝ} (h0 : 19 / 40 ≤ t) (h1 : t ≤ π + 13 / 40) :
    1 / 4 * cos t < 10 / 3 * sin t ^ 3 := by
  have hpi := pi_gt_three
  rcases le_total t (π / 2) with h | h
  · obtain ⟨hs, hc⟩ := sin_cos_of_nineteen_fortieths_le h0 h
    have hs3 : (227 / 500 : ℝ) ^ 3 ≤ sin t ^ 3 := pow_le_pow_left₀ (by norm_num) hs 3
    norm_num at hs3
    linarith
  · rcases le_total t π with h' | h'
    · have hc : cos t ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le h (by linarith)
      have hs : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi (by linarith) h'
      have hsc := sin_sq_add_cos_sq t
      have hs3 : 0 ≤ sin t ^ 3 := by positivity
      rcases hc.lt_or_eq with hc' | hc'
      · linarith
      · have hs' : 0 < sin t := by
          refine hs.lt_of_ne fun h2 => ?_
          rw [← h2, hc'] at hsc
          norm_num at hsc
        have : 0 < sin t ^ 3 := by positivity
        linarith
    · obtain ⟨hs0, hs1, hc⟩ :=
        sin_cos_of_le_thirteen_fortieths (t := t - π) (by linarith) (by linarith)
      rw [sin_sub_pi] at hs0 hs1
      rw [cos_sub_pi] at hc
      have hs3 : (-sin t) ^ 3 ≤ (8 / 25 : ℝ) ^ 3 := pow_le_pow_left₀ hs0 hs1 3
      have e : (-sin t) ^ 3 = -sin t ^ 3 := by ring
      rw [e] at hs3
      norm_num at hs3
      linarith

/-! ### Near the foot points -/

/-- The polynomial form of the sign near an inner foot point. -/
theorem inner_foot_aux {s c μ n N : ℝ} (hn : n ^ 2 = 1 + 16 / 9 * s ^ 2)
    (hN : N ^ 2 = 1 + 16 / 9 * μ ^ 2) (hn0 : 0 < n) (hN0 : 0 < N) (hsc : s ^ 2 + c ^ 2 = 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 8 / 25) (hc : 947 / 1000 ≤ c) (hμ0 : s ≤ μ)
    (hμ1 : μ ≤ s + 1 / 1000) :
    0 < 10 / 3 * N ^ 3 * n * (c ^ 2 * s - μ) +
      1 / 4 * c * (16 / 9 * μ * s * n ^ 2 + N ^ 2) := by
  have hs3 : s ^ 3 ≤ (8 / 25) ^ 3 := pow_le_pow_left₀ hs0 hs1 3
  have h1 : -(338 / 10000) ≤ c ^ 2 * s - μ := by
    have e : c ^ 2 * s - μ = s - s ^ 3 - μ := by linear_combination s * hsc
    rw [e]
    norm_num at hs3
    linarith
  have hμ2 : μ ^ 2 ≤ (321 / 1000) ^ 2 := pow_le_pow_left₀ (hs0.trans hμ0) (by linarith) 2
  have hs2 : s ^ 2 ≤ (8 / 25) ^ 2 := pow_le_pow_left₀ hs0 hs1 2
  have h2 : N ^ 2 ≤ 1184 / 1000 := by
    norm_num at hμ2
    linarith
  have h3 : n ^ 2 ≤ 1184 / 1000 := by
    norm_num at hs2
    linarith
  have h4 : N * n ≤ 1184 / 1000 := by nlinarith [sq_nonneg (N - n)]
  have h5 : N ^ 3 * n ≤ 1402 / 1000 := by
    have e : N ^ 3 * n = N ^ 2 * (N * n) := by ring
    have h6 : 0 ≤ N * n := by positivity
    have h7 : 0 ≤ N ^ 2 := by positivity
    rw [e]
    nlinarith
  have h6 : 1 ≤ N ^ 2 := by nlinarith [sq_nonneg μ]
  have h7 : 0 ≤ N ^ 3 * n := by positivity
  have h8 : -(1402 / 1000 * (338 / 10000)) ≤ N ^ 3 * n * (c ^ 2 * s - μ) := by nlinarith
  have h9 : 0 ≤ 16 / 9 * μ * s * n ^ 2 := by
    have := hs0.trans hμ0
    positivity
  have h10 : 947 / 1000 ≤ c * (16 / 9 * μ * s * n ^ 2 + N ^ 2) := by nlinarith
  have e : 10 / 3 * N ^ 3 * n * (c ^ 2 * s - μ) = 10 / 3 * (N ^ 3 * n * (c ^ 2 * s - μ)) := by
    ring
  rw [e]
  linarith

/-- The polynomial form of the sign near an outer foot point. -/
theorem outer_foot_aux {s c μ n N : ℝ} (hn : n ^ 2 = 1 + 16 / 9 * s ^ 2)
    (hN : N ^ 2 = 1 + 16 / 9 * μ ^ 2) (hn0 : 0 < n) (hN0 : 0 < N) (hsc : s ^ 2 + c ^ 2 = 1)
    (hs0 : 227 / 500 ≤ s) (hs1 : s ≤ 3 / 5) (hc : c ≤ 89 / 100) (hμ0 : s ≤ μ)
    (hμ1 : μ ≤ s + 1 / 1000) :
    10 / 3 * N ^ 3 * n * (c ^ 2 * s - μ) +
      1 / 4 * c * (16 / 9 * μ * s * n ^ 2 + N ^ 2) < 0 := by
  have hs00 : (0 : ℝ) ≤ s := by linarith
  have hs3 : (227 / 500) ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ (by norm_num) hs0 3
  have h1 : c ^ 2 * s - μ ≤ -(935 / 10000) := by
    have e : c ^ 2 * s - μ = s - s ^ 3 - μ := by linear_combination s * hsc
    rw [e]
    norm_num at hs3
    linarith
  have h2 : n ≤ N := by
    have h : n ^ 2 ≤ N ^ 2 := by
      have : s ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ hs00 hμ0 2
      linarith
    exact le_of_sq_le_sq h hN0.le
  have hn1 : 1 ≤ n ^ 2 := by nlinarith [sq_nonneg s]
  have hn2 : n ^ 2 ≤ 164 / 100 := by
    have : s ^ 2 ≤ (3 / 5) ^ 2 := pow_le_pow_left₀ hs00 hs1 2
    norm_num at this
    linarith
  have h3 : (n ^ 2) ^ 2 ≤ N ^ 3 * n := by
    have e1 : (n ^ 2) ^ 2 = n ^ 3 * n := by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn0.le h2 3) hn0.le
  have h4 : N ^ 3 * n * (c ^ 2 * s - μ) ≤ -(935 / 10000) * (n ^ 2) ^ 2 := by
    have : 0 ≤ (n ^ 2) ^ 2 := by positivity
    nlinarith
  have h5 : 16 / 9 * μ * s * n ^ 2 + N ^ 2 =
      (n ^ 2) ^ 2 + 16 / 9 * (μ - s) * (s * n ^ 2 + 2 * s + (μ - s)) := by
    linear_combination hN - (1 + n ^ 2) * hn
  have h6 : 16 / 9 * (μ - s) * (s * n ^ 2 + 2 * s + (μ - s)) ≤ 4 / 1000 := by
    have ha : 0 ≤ μ - s := by linarith
    have hb : μ - s ≤ 1 / 1000 := by linarith
    have hd : s * n ^ 2 + 2 * s + (μ - s) ≤ 2201 / 1000 := by nlinarith
    have hd0 : 0 ≤ s * n ^ 2 + 2 * s + (μ - s) := by positivity
    nlinarith
  have h7 : 0 ≤ 16 / 9 * μ * s * n ^ 2 + N ^ 2 := by
    have := hs00.trans hμ0
    positivity
  have h8 : c * (16 / 9 * μ * s * n ^ 2 + N ^ 2) ≤ 89 / 100 * ((n ^ 2) ^ 2 + 4 / 1000) := by
    have : c * (16 / 9 * μ * s * n ^ 2 + N ^ 2) ≤ 89 / 100 * (16 / 9 * μ * s * n ^ 2 + N ^ 2) :=
      mul_le_mul_of_nonneg_right hc h7
    linarith
  have h9 : 1 ≤ (n ^ 2) ^ 2 := by nlinarith
  have e : 10 / 3 * N ^ 3 * n * (c ^ 2 * s - μ) = 10 / 3 * (N ^ 3 * n * (c ^ 2 * s - μ)) := by
    ring
  rw [e]
  linarith

/-- **The sign near an inner foot point.**  For `0 ≤ t ≤ 13/40`, a curve `μ = sin ϑ + const` with
`0 ≤ const ≤ 1/1000` turns counterclockwise about `(0, 1/4)` as `ϑ` increases through `t`. -/
theorem cos_mul_leafTerm_add_arcTerm_pos {μ t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 13 / 40)
    (hμ0 : sin t ≤ μ) (hμ1 : μ ≤ sin t + 1 / 1000) :
    0 < cos t * leafTerm (1 / 4) μ t + arcTerm (1 / 4) μ t := by
  have hN := nrm_pos μ
  have hn := nrm_pos (sin t)
  obtain ⟨hs0, hs1, hc⟩ := sin_cos_of_le_thirteen_fortieths ht0 ht1
  rw [cos_mul_leafTerm_add_arcTerm]
  exact mul_pos (by positivity)
    (inner_foot_aux (nrm_sq _) (nrm_sq _) hn hN (sin_sq_add_cos_sq t) hs0 hs1 hc hμ0 hμ1)

/-- **The sign near an outer foot point.**  For `19/40 ≤ t ≤ 3/5`, a curve `μ = sin ϑ + const`
with `0 ≤ const ≤ 1/1000` turns clockwise about `(0, 1/4)` as `ϑ` increases through `t`. -/
theorem cos_mul_leafTerm_add_arcTerm_neg {μ t : ℝ} (ht0 : 19 / 40 ≤ t) (ht1 : t ≤ 3 / 5)
    (hμ0 : sin t ≤ μ) (hμ1 : μ ≤ sin t + 1 / 1000) :
    cos t * leafTerm (1 / 4) μ t + arcTerm (1 / 4) μ t < 0 := by
  have hN := nrm_pos μ
  have hn := nrm_pos (sin t)
  have hpi := pi_gt_three
  obtain ⟨hs0, hc⟩ := sin_cos_of_nineteen_fortieths_le ht0 (by linarith)
  have hs1 : sin t ≤ 3 / 5 := (sin_le (by linarith)).trans ht1
  rw [cos_mul_leafTerm_add_arcTerm]
  exact mul_neg_of_pos_of_neg (by positivity)
    (outer_foot_aux (nrm_sq _) (nrm_sq _) hn hN (sin_sq_add_cos_sq t) hs0 hs1 hc hμ0 hμ1)

/-! ### Leaves and arches -/

/-- The ellipses `μ = const` with `3/40 < μ` enclose the point `(0, 1/4)`: along them the curve
turns clockwise about it as `ϑ` increases. -/
theorem arcTerm_neg_of_lt_mu {μ : ℝ} (hμ : 3 / 40 < μ) (ϑ : ℝ) : arcTerm (1 / 4) μ ϑ < 0 := by
  refine arcTerm_neg_of_lt ?_
  have h1 : 1 ≤ nrm μ * nrm (sin ϑ) := one_le_mul_of_one_le_of_one_le (one_le_nrm _) (one_le_nrm _)
  have h2 := cos_le_one ϑ
  have e : 10 / 3 * nrm μ * μ * nrm (sin ϑ) = 10 / 3 * (nrm μ * nrm (sin ϑ) * μ) := by ring
  rw [e]
  nlinarith

/-- Along the curves `ϑ = -(b turn σ)` with `0 < b ≤ 1`, moving outwards turns clockwise about
`(0, 1/4)` if `σ` is positive and counterclockwise if `σ` is negative. -/
theorem mul_leafTerm_neg_turn_neg {b σ μ : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (hμ : 0 ≤ μ)
    (hσ : σ ≠ 0) : σ * leafTerm (1 / 4) μ (-(b * turn σ)) < 0 := by
  have hpi := pi_gt_three
  have key : ∀ {τ : ℝ}, 0 < τ → τ ≤ 1 → 0 < leafTerm (1 / 4) μ (b * τ) := by
    intro τ h0 h1
    have h2 : 0 < b * τ := mul_pos hb0 h0
    have h3 : b * τ ≤ 1 := mul_le_one₀ hb1 h0.le h1
    exact leafTerm_pos (by norm_num) hμ (sin_pos_of_pos_of_lt_pi h2 (by linarith))
      (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  rcases lt_or_gt_of_ne hσ with h | h
  · have h1 : 0 < turn (-σ) := turn_pos_iff.2 (by linarith)
    have h2 := key h1 (turn_le_one _)
    rw [turn_neg, mul_neg] at h2
    exact mul_neg_of_neg_of_pos h h2
  · have h2 := key (turn_pos_iff.2 h) (turn_le_one _)
    rw [leafTerm_neg]
    exact mul_neg_of_pos_of_neg h (by linarith)

/-- **The sign along a leaf, an arch and a leaf.**  For `0 < b ≤ 1` with `3/40 < sin b`, the curve
`w ↦ (sin b + 1/40 cos (π w), -(b turn (sin (π w))))`, `|w| < 1/2`, which leaves the figure-eight
curve along the leaf `ϑ = b`, passes over an arch and comes back along the leaf `ϑ = -b`, turns
counterclockwise about `(0, 1/4)`: of the contributions of `μ'` and of `ϑ'` to the cross product,
weighted by positive numbers `p` and `q`, none is negative and one is positive. -/
theorem arch_pos {b w p q : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (hb : 3 / 40 < sin b)
    (hw : |w| < 1 / 2) (hp : 0 < p) (hq : 0 < q) :
    0 < p * (-sin (π * w) *
          leafTerm (1 / 4) (sin b + 1 / 40 * cos (π * w)) (-(b * turn (sin (π * w))))) +
        q * (-deriv turn (sin (π * w)) *
          arcTerm (1 / 4) (sin b + 1 / 40 * cos (π * w)) (-(b * turn (sin (π * w))))) := by
  obtain ⟨hw1, hw2⟩ := abs_lt.1 hw
  have hc : 0 < cos (π * w) :=
    cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
  have hμ : 3 / 40 < sin b + 1 / 40 * cos (π * w) := by linarith
  have hA := arcTerm_neg_of_lt_mu hμ (-(b * turn (sin (π * w))))
  have hT := deriv_turn_nonneg (sin (π * w))
  have h2 : 0 ≤ -deriv turn (sin (π * w)) *
      arcTerm (1 / 4) (sin b + 1 / 40 * cos (π * w)) (-(b * turn (sin (π * w)))) := by
    rw [neg_mul]
    exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hT hA.le)
  by_cases hσ : sin (π * w) = 0
  · have hT' : 0 < deriv turn (sin (π * w)) := deriv_turn_pos (by rw [hσ]; norm_num)
    have h2' : 0 < -deriv turn (sin (π * w)) *
        arcTerm (1 / 4) (sin b + 1 / 40 * cos (π * w)) (-(b * turn (sin (π * w)))) := by
      rw [neg_mul]
      exact neg_pos.2 (mul_neg_of_pos_of_neg hT' hA)
    have h1 : -sin (π * w) *
        leafTerm (1 / 4) (sin b + 1 / 40 * cos (π * w)) (-(b * turn (sin (π * w)))) = 0 := by
      rw [hσ, neg_zero, zero_mul]
    rw [h1, mul_zero, zero_add]
    exact mul_pos hq h2'
  · have h1 := mul_leafTerm_neg_turn_neg (μ := sin b + 1 / 40 * cos (π * w)) hb0 hb1
      (by linarith) hσ
    rw [neg_mul]
    exact add_pos_of_pos_of_nonneg (mul_pos hp (neg_pos.2 h1)) (mul_nonneg hq.le h2)

end Skein.TwicePuncturedDisc.Plumbing
