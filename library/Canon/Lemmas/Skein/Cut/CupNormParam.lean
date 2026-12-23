/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Skein.Cut.CupNormDefs

/-!
# The normalisation of the cup move at a wall: the inner parameters

The new curves of the normalisation of the cup move are run through by an inner parameter
(`Skein.IsCupNormInner`).  For the finger, with the offset `1/2`, it is the parameter itself
(`Skein.isCupNormInner_id`).  For the strand, with the offset `-3/2`, it is an increasing smooth
function which is `√(s² - 2)` for `s ≥ 9/5` and `-√(s² - 2)` for `s ≤ -9/5`
(`Skein.exists_isCupNormInner`): the two legs are joined through the line `s ↦ 2 s / 5`, which
lies between them where `8/5 ≤ |s|`, by two monotone interpolations.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Skein

/-- **The inner parameter of the finger**: the parameter itself, with the offset `1/2`. -/
theorem isCupNormInner_id : IsCupNormInner (1 / 2) fun s => s where
  contDiff := contDiff_id
  deriv_pos := fun s => by
    rw [deriv_id'']
    exact one_pos
  eq_of_le := fun s hs => by
    rw [add_sub_cancel_right, Real.sqrt_sq (by linarith)]
  eq_of_ge := fun s hs => by
    rw [add_sub_cancel_right, Real.sqrt_sq_eq_abs, abs_of_nonpos (by linarith), neg_neg]

/-- **The inner parameter of the strand**: an increasing smooth function which is `√(s² - 2)`
for `s ≥ 9/5` and `-√(s² - 2)` for `s ≤ -9/5`. -/
theorem exists_isCupNormInner : ∃ Q : ℝ → ℝ, IsCupNormInner (-(3 / 2)) Q := by
  -- the two legs, on the half-lines where the square roots are those of positive numbers
  have hpos₀ : ∀ s ∈ Iio (-(3 / 2) : ℝ), 0 < s ^ 2 - 2 := fun s hs => by
    have hs' : s < -(3 / 2) := hs
    nlinarith
  have hpos₁ : ∀ s ∈ Ioi (3 / 2 : ℝ), 0 < s ^ 2 - 2 := fun s hs => by
    have hs' : 3 / 2 < s := hs
    nlinarith
  have hd : ∀ s : ℝ, 0 < s ^ 2 - 2 →
      HasDerivAt (fun s : ℝ => √(s ^ 2 - 2)) (2 * s / (2 * √(s ^ 2 - 2))) s := fun s hs => by
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2 - 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).sub_const (2 : ℝ)
    exact h1.sqrt hs.ne'
  have hc₀ : ContDiffOn ℝ ∞ (fun s : ℝ => -√(s ^ 2 - 2)) (Iio (-(3 / 2))) :=
    (((contDiffOn_id.pow 2).sub contDiffOn_const).sqrt fun s hs => (hpos₀ s hs).ne').neg
  have hc₁ : ContDiffOn ℝ ∞ (fun s : ℝ => √(s ^ 2 - 2)) (Ioi (3 / 2)) :=
    ((contDiffOn_id.pow 2).sub contDiffOn_const).sqrt fun s hs => (hpos₁ s hs).ne'
  -- the line between the legs
  have hkey : ∀ s : ℝ, 64 / 25 ≤ s ^ 2 → |2 / 5 * s| ≤ √(s ^ 2 - 2) := fun s hs =>
    Real.abs_le_sqrt (by nlinarith)
  -- from the lower leg to the line
  obtain ⟨φ, hφ, hφ', hφ0, hφ1⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := -(9 / 5)) (b := -(8 / 5)) (f₁ := fun s : ℝ => 2 / 5 * s) (by norm_num) isOpen_Iio
    isOpen_univ
    (fun s (hs : s ≤ -(8 / 5)) => show s < -(3 / 2) from lt_of_le_of_lt hs (by norm_num))
    (subset_univ _) hc₀
    (contDiff_const.mul contDiff_id).contDiffOn
    (fun s hs => by
      have hs' : s < -(3 / 2) := hs
      have h1 : HasDerivAt (fun s : ℝ => -√(s ^ 2 - 2)) (-(2 * s / (2 * √(s ^ 2 - 2)))) s :=
        (hd s (hpos₀ s hs)).neg
      rw [h1.deriv, ← neg_div]
      exact div_pos (by linarith) (mul_pos two_pos (Real.sqrt_pos.2 (hpos₀ s hs))))
    (fun s _ => by
      rw [deriv_const_mul _ differentiableAt_id, deriv_id'']
      norm_num)
    (fun s hs => by
      have h1 := hkey s (by nlinarith [hs.1, hs.2])
      rw [abs_of_nonpos (by linarith [hs.2])] at h1
      linarith)
  -- from the line to the upper leg
  obtain ⟨Q, hQ, hQ', hQ0, hQ1⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := 8 / 5) (b := 9 / 5) (by norm_num) isOpen_univ isOpen_Ioi (subset_univ _)
    (fun s (hs : 8 / 5 ≤ s) => show 3 / 2 < s from lt_of_lt_of_le (by norm_num) hs)
    hφ.contDiffOn hc₁ (fun s _ => hφ' s)
    (fun s hs => by
      have hs' : 3 / 2 < s := hs
      rw [(hd s (hpos₁ s hs)).deriv]
      exact div_pos (by linarith) (mul_pos two_pos (Real.sqrt_pos.2 (hpos₁ s hs))))
    (fun s hs => by
      have h1 := hkey s (by nlinarith [hs.1, hs.2])
      rw [abs_of_nonneg (by linarith [hs.1])] at h1
      rw [hφ1 s (by linarith [hs.1])]
      exact h1)
  refine ⟨Q, hQ, hQ', fun s hs => ?_, fun s hs => ?_⟩
  · rw [hQ1 s hs]
    congr 1
    ring
  · rw [hQ0 s (by linarith), hφ0 s hs]
    congr 2
    ring

end Skein
