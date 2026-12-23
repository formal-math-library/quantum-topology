/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.CurlIsCurl
import Canon.Lemmas.Analysis.SmoothTransition

/-!
# The shadow of the explicit curl

The plane curve `s ↦ (curlFst s, curlSnd s)` under the curl of
`Canon/Lemmas/Skein/Wall/CurlModel.lean` is a regular curve with exactly one double point: the
parameters `∓ √3 / 4` both go to `(0, √3 / 4)`, with the velocities `(1 / 2, -1)` and
`(1 / 2, 1)`, and no other two parameters have the same image.

## Main results

* `Skein.KRel.curlSnd_neg`: the second coordinate is even; `Skein.KRel.curlSnd_le_abs`:
  `curlSnd s ≤ |s|`.
* `Skein.KRel.curlFst_sqrt_three_div_four`, `Skein.KRel.curlSnd_sqrt_three_div_four` and the
  statements at `-(√3 / 4)`: the double point.
* `Skein.KRel.curlFst_eq_and_curlSnd_eq_iff`: two different parameters have the same image
  exactly when they are `∓ √3 / 4`; `Skein.KRel.eq_or_of_curlFst_eq_of_curlSnd_eq`: the same
  statement for opposite parameters with square `3 / 16`, with the velocities
  `Skein.KRel.deriv_curlFst_of_sq_eq`, `Skein.KRel.deriv_curlSnd_of_sq_eq_of_pos`,
  `Skein.KRel.deriv_curlSnd_of_sq_eq_of_neg` there.
* `Skein.KRel.deriv_curlFst_ne_zero_or_deriv_curlSnd_ne_zero`: the shadow is a regular curve.
-/

open Set

noncomputable section

namespace Skein.KRel

/-! ### The second coordinate -/

/-- The odd step `2 σ (4 s + 1 / 2) - 1` from `-1` to `1` in the second coordinate of the
curl. -/
private theorem step_neg (s : ℝ) :
    2 * Real.smoothTransition (4 * -s + 1 / 2) - 1 =
      -(2 * Real.smoothTransition (4 * s + 1 / 2) - 1) := by
  rw [show 4 * -s + 1 / 2 = 1 - (4 * s + 1 / 2) by ring, Real.smoothTransition_one_sub]
  ring

/-- The second coordinate of the curl is even. -/
theorem curlSnd_neg (s : ℝ) : curlSnd (-s) = curlSnd s := by
  unfold curlSnd
  rw [curlBump_neg, step_neg]
  ring

/-- The second coordinate of the curl is at most `|s|`. -/
theorem curlSnd_le_abs (s : ℝ) : curlSnd s ≤ |s| := by
  unfold curlSnd
  have h0 := Real.smoothTransition.nonneg (4 * s + 1 / 2)
  have h1 := Real.smoothTransition.le_one (4 * s + 1 / 2)
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (curlBump_nonneg _ _ _)]
  calc curlBump (5 / 8) (3 / 4) s * (|2 * Real.smoothTransition (4 * s + 1 / 2) - 1| * |s|)
      ≤ 1 * (1 * |s|) :=
        mul_le_mul (curlBump_le_one _ _ _)
          (mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _))
          (by positivity) zero_le_one
    _ = |s| := by ring

/-- For `1 / 8 ≤ |s| ≤ 5 / 8` the second coordinate of the curl is `|s|`. -/
theorem curlSnd_of_abs_mem {s : ℝ} (h1 : 1 / 8 ≤ |s|) (h2 : |s| ≤ 5 / 8) :
    curlSnd s = |s| := by
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h] at h1 h2 ⊢
    exact curlSnd_of_mem_pos h1 h2
  · rw [abs_of_nonpos h] at h1 h2 ⊢
    exact curlSnd_of_mem_neg (by linarith) (by linarith)

/-! ### The double point -/

/-- Bounds for `√3`. -/
private theorem sqrt_three_bounds : (3 : ℝ) / 2 < √3 ∧ √3 < 2 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  constructor <;> nlinarith

/-- The number `√3 / 4` is nonnegative. -/
private theorem abs_sqrt_three_div_four : |(√3 : ℝ) / 4| = √3 / 4 :=
  abs_of_nonneg (div_nonneg (Real.sqrt_nonneg 3) (by norm_num))

/-- The first coordinate of the curl vanishes at `√3 / 4`. -/
theorem curlFst_sqrt_three_div_four : curlFst (√3 / 4) = 0 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [curlFst_of_abs_le (by rw [abs_sqrt_three_div_four]; linarith [sqrt_three_bounds.2])]
  unfold curlCubic
  have e : 4 / 3 * (√3 / 4) ^ 3 - √3 / 4 / 4 = √3 / 48 * ((√3 : ℝ) ^ 2 - 3) := by ring
  rw [e, h3, sub_self, mul_zero]

/-- The first coordinate of the curl vanishes at `-(√3 / 4)`. -/
theorem curlFst_neg_sqrt_three_div_four : curlFst (-(√3 / 4)) = 0 := by
  rw [curlFst_neg, curlFst_sqrt_three_div_four, neg_zero]

/-- The second coordinate of the curl at `√3 / 4`. -/
theorem curlSnd_sqrt_three_div_four : curlSnd (√3 / 4) = √3 / 4 :=
  curlSnd_of_mem_pos (by linarith [sqrt_three_bounds.1]) (by linarith [sqrt_three_bounds.2])

/-- The second coordinate of the curl at `-(√3 / 4)`. -/
theorem curlSnd_neg_sqrt_three_div_four : curlSnd (-(√3 / 4)) = √3 / 4 := by
  rw [curlSnd_neg, curlSnd_sqrt_three_div_four]

/-! ### There is no other double point -/

/-- Two different parameters with the same first coordinate lie in `[-1 / 2, 1 / 2]`, on
different sides of a turning point. -/
private theorem mem_of_curlFst_eq {s s' : ℝ} (h : s < s') (hX : curlFst s = curlFst s') :
    -(1 / 2) ≤ s ∧ s' ≤ 1 / 2 ∧ (s ≤ -(1 / 4) ∨ 1 / 4 ≤ s') := by
  have hs : -(1 / 2) ≤ s := by
    by_contra hc
    rw [not_le] at hc
    have h1 : curlFst s < -(1 / 24) := by
      rw [← curlFst_neg_half]
      exact strictMonoOn_curlFst_Iic (mem_Iic.2 (by linarith)) (mem_Iic.2 (by norm_num)) hc
    rcases le_or_gt s' (-(1 / 4)) with h4 | h4
    · exact absurd hX (strictMonoOn_curlFst_Iic (mem_Iic.2 (by linarith)) (mem_Iic.2 h4) h).ne
    · have h2 := neg_le_curlFst (s := s') (by linarith)
      linarith
  have hs' : s' ≤ 1 / 2 := by
    by_contra hc
    rw [not_le] at hc
    have h1 : 1 / 24 < curlFst s' := by
      rw [← curlFst_half]
      exact strictMonoOn_curlFst_Ici (mem_Ici.2 (by norm_num)) (mem_Ici.2 (by linarith)) hc
    rcases le_or_gt (1 / 4) s with h4 | h4
    · exact absurd hX (strictMonoOn_curlFst_Ici (mem_Ici.2 h4) (mem_Ici.2 (by linarith)) h).ne
    · have h2 := curlFst_le (s := s) (by linarith)
      linarith
  refine ⟨hs, hs', ?_⟩
  by_contra hc
  rw [not_or, not_le, not_le] at hc
  exact absurd hX
    (strictAntiOn_curlFst_Icc ⟨hc.1.le, by linarith⟩ ⟨by linarith, hc.2.le⟩ h).ne'

/-- Two different parameters in `[-5 / 8, 5 / 8]` with the same first coordinate satisfy
`s² + s s' + s'² = 3 / 16`. -/
private theorem sq_add_mul_add_sq_of_curlFst_eq {s s' : ℝ} (h : s ≠ s') (hs : |s| ≤ 5 / 8)
    (hs' : |s'| ≤ 5 / 8) (hX : curlFst s = curlFst s') : s ^ 2 + s * s' + s' ^ 2 = 3 / 16 := by
  rw [curlFst_of_abs_le hs, curlFst_of_abs_le hs'] at hX
  unfold curlCubic at hX
  have e : (s - s') * (s ^ 2 + s * s' + s' ^ 2 - 3 / 16) = 0 := by linear_combination 3 / 4 * hX
  rcases mul_eq_zero.1 e with h0 | h0
  · exact absurd (sub_eq_zero.1 h0) h
  · linarith

/-- The only double point of the shadow of the curl: two parameters `s < s'` have the same
image exactly when `s = -(√3 / 4)` and `s' = √3 / 4`. -/
theorem curlFst_eq_and_curlSnd_eq_iff_of_lt {s s' : ℝ} (h : s < s') :
    curlFst s = curlFst s' ∧ curlSnd s = curlSnd s' ↔ s = -(√3 / 4) ∧ s' = √3 / 4 := by
  constructor
  · rintro ⟨hX, hY⟩
    obtain ⟨hs, hs', hside⟩ := mem_of_curlFst_eq h hX
    have hq := sq_add_mul_add_sq_of_curlFst_eq h.ne (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩) hX
    have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h30 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
    -- the two parameters are opposite
    have hopp : s' = -s := by
      rcases hside with hl | hr
      · -- `s ≤ -1 / 4`: the second coordinate is `-s`
        rw [curlSnd_of_mem_neg (by linarith) (by linarith)] at hY
        by_cases hb : 1 / 8 ≤ |s'|
        · rw [curlSnd_of_abs_mem hb (abs_le.2 ⟨by linarith, by linarith⟩)] at hY
          rcases abs_choice s' with ha | ha
          · rw [ha] at hY
            linarith
          · rw [ha] at hY
            linarith
        · have := curlSnd_le_abs s'
          rw [not_le] at hb
          linarith
      · -- `1 / 4 ≤ s'`: the second coordinate is `s'`
        rw [curlSnd_of_mem_pos (s := s') (by linarith) (by linarith)] at hY
        by_cases hb : 1 / 8 ≤ |s|
        · rw [curlSnd_of_abs_mem hb (abs_le.2 ⟨by linarith, by linarith⟩)] at hY
          rcases abs_choice s with ha | ha
          · rw [ha] at hY
            linarith
          · rw [ha] at hY
            linarith
        · have := curlSnd_le_abs s
          rw [not_le] at hb
          linarith
    subst hopp
    have hs2 : s ^ 2 = 3 / 16 := by nlinarith
    have hneg : s < 0 := by linarith
    have e : (s + √3 / 4) * (s - √3 / 4) = 0 := by nlinarith
    rcases mul_eq_zero.1 e with h0 | h0
    · have hs : s = -(√3 / 4) := by linarith
      exact ⟨hs, by rw [hs, neg_neg]⟩
    · have hs : s = √3 / 4 := by linarith
      have : (0 : ℝ) ≤ √3 / 4 := by positivity
      linarith
  · rintro ⟨rfl, rfl⟩
    exact ⟨by rw [curlFst_neg_sqrt_three_div_four, curlFst_sqrt_three_div_four],
      by rw [curlSnd_neg_sqrt_three_div_four, curlSnd_sqrt_three_div_four]⟩

/-- The only double point of the shadow of the curl: two different parameters have the same
image exactly when they are `∓ √3 / 4`. -/
theorem curlFst_eq_and_curlSnd_eq_iff {s s' : ℝ} (h : s ≠ s') :
    curlFst s = curlFst s' ∧ curlSnd s = curlSnd s' ↔
      s = -(√3 / 4) ∧ s' = √3 / 4 ∨ s = √3 / 4 ∧ s' = -(√3 / 4) := by
  have hpos : (0 : ℝ) < √3 / 4 := by positivity
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [curlFst_eq_and_curlSnd_eq_iff_of_lt hlt]
    refine ⟨Or.inl, ?_⟩
    rintro (h1 | ⟨rfl, rfl⟩)
    · exact h1
    · linarith
  · rw [show (curlFst s = curlFst s' ∧ curlSnd s = curlSnd s') ↔
        (curlFst s' = curlFst s ∧ curlSnd s' = curlSnd s) from
      ⟨fun hh => ⟨hh.1.symm, hh.2.symm⟩, fun hh => ⟨hh.1.symm, hh.2.symm⟩⟩,
      curlFst_eq_and_curlSnd_eq_iff_of_lt hgt]
    refine ⟨fun hh => Or.inr ⟨hh.2, hh.1⟩, ?_⟩
    rintro (⟨rfl, rfl⟩ | h1)
    · linarith
    · exact ⟨h1.2, h1.1⟩

/-- Two parameters with the same image under the shadow of the curl are equal, or they are the
two opposite parameters of the double point. -/
theorem eq_or_of_curlFst_eq_of_curlSnd_eq {s s' : ℝ} (hX : curlFst s = curlFst s')
    (hY : curlSnd s = curlSnd s') : s = s' ∨ (s ^ 2 = 3 / 16 ∧ s' = -s) := by
  by_cases h : s = s'
  · exact Or.inl h
  · have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    refine Or.inr ?_
    rcases (curlFst_eq_and_curlSnd_eq_iff h).1 ⟨hX, hY⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by nlinarith, by ring⟩
    · exact ⟨by nlinarith, rfl⟩

/-- The velocity of the first coordinate at the two parameters of the double point. -/
theorem deriv_curlFst_of_sq_eq {s : ℝ} (hs : s ^ 2 = 3 / 16) : deriv curlFst s = 1 / 2 := by
  rw [deriv_curlFst_of_abs_lt (abs_lt.2 ⟨by nlinarith, by nlinarith⟩), hs]
  norm_num

/-- The velocity of the second coordinate at the positive parameter of the double point. -/
theorem deriv_curlSnd_of_sq_eq_of_pos {s : ℝ} (hs : s ^ 2 = 3 / 16) (h0 : 0 < s) :
    deriv curlSnd s = 1 :=
  deriv_curlSnd_of_mem_pos (by nlinarith) (by nlinarith)

/-- The velocity of the second coordinate at the negative parameter of the double point. -/
theorem deriv_curlSnd_of_sq_eq_of_neg {s : ℝ} (hs : s ^ 2 = 3 / 16) (h0 : s < 0) :
    deriv curlSnd s = -1 :=
  deriv_curlSnd_of_mem_neg (by nlinarith) (by nlinarith)

/-! ### The shadow is a regular curve -/

/-- The shadow of the curl is a regular curve: its velocity never vanishes. -/
theorem deriv_curlFst_ne_zero_or_deriv_curlSnd_ne_zero (s : ℝ) :
    deriv curlFst s ≠ 0 ∨ deriv curlSnd s ≠ 0 := by
  rcases lt_trichotomy s (-(1 / 4)) with h | h | h
  · exact Or.inl (deriv_curlFst_pos_of_lt h).ne'
  · refine Or.inr ?_
    rw [h, deriv_curlSnd_of_mem_neg (by norm_num) (by norm_num)]
    norm_num
  · rcases lt_trichotomy s (1 / 4) with h' | h' | h'
    · exact Or.inl (deriv_curlFst_neg h h').ne
    · refine Or.inr ?_
      rw [h', deriv_curlSnd_of_mem_pos (by norm_num) (by norm_num)]
      norm_num
    · exact Or.inl (deriv_curlFst_pos_of_gt h').ne'

end Skein.KRel
