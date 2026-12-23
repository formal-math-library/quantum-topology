/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A height which takes every value twice

For `|r| < 1` the periodic function `t ↦ sin 2πt / (1 - r cos 2πt)` increases on the short interval
`[-η, η]` with `r = cos 2πη` and decreases on `[η, 1 - η]`.  As a height on a closed curve it
therefore separates any two points of the curve except pairs of which one lies in the short
interval.

## Main definitions and results

* `SkeinStructure.Spanning.windingHeight r`: the function.
* `SkeinStructure.Spanning.windingHeight_eq_windingHeight`: the points with one value.
-/

open Set Function Real
open scoped ContDiff

noncomputable section

namespace SkeinStructure.Spanning

/-- The function `t ↦ sin 2πt / (1 - r cos 2πt)`. -/
def windingHeight (r t : ℝ) : ℝ := sin (2 * π * t) / (1 - r * cos (2 * π * t))

/-- The denominator is positive. -/
theorem windingHeight_den_pos {r : ℝ} (hr : |r| < 1) (t : ℝ) :
    0 < 1 - r * cos (2 * π * t) := by
  have h : |r * cos (2 * π * t)| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg r) (abs_cos_le_one _)).trans_lt hr
  linarith [(abs_lt.1 h).2]

/-- The function at `r = 0`. -/
@[simp] theorem windingHeight_zero_left (t : ℝ) : windingHeight 0 t = sin (2 * π * t) := by
  simp [windingHeight]

/-- The function has period one. -/
theorem windingHeight_periodic (r : ℝ) : Periodic (windingHeight r) 1 := fun t => by
  simp only [windingHeight, mul_add, mul_one, sin_add_two_pi, cos_add_two_pi]

/-- The derivative. -/
theorem hasDerivAt_windingHeight {r : ℝ} (hr : |r| < 1) (t : ℝ) :
    HasDerivAt (windingHeight r)
      (2 * π * (cos (2 * π * t) - r) / (1 - r * cos (2 * π * t)) ^ 2) t := by
  have hθ : HasDerivAt (fun s => 2 * π * s) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have h := hθ.sin.fun_div ((hθ.cos.const_mul r).const_sub 1) (windingHeight_den_pos hr t).ne'
  refine h.congr_deriv ?_
  congr 1
  linear_combination -2 * π * r * sin_sq_add_cos_sq (2 * π * t)

/-- The critical points. -/
theorem deriv_windingHeight_eq_zero {r t : ℝ} (hr : |r| < 1) :
    deriv (windingHeight r) t = 0 ↔ cos (2 * π * t) = r := by
  rw [(hasDerivAt_windingHeight hr t).deriv]
  simp [(windingHeight_den_pos hr t).ne', pi_ne_zero, sub_eq_zero]

/-- Smoothness, jointly with a parameter. -/
theorem contDiff_windingHeight {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hr' : ∀ u, |r u| < 1) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => windingHeight (r q.1) q.2 :=
  (contDiff_sin.comp (contDiff_const.mul contDiff_snd)).div
    (contDiff_const.sub ((hr.comp contDiff_fst).mul
      (contDiff_cos.comp (contDiff_const.mul contDiff_snd))))
    fun q => (windingHeight_den_pos (hr' q.1) q.2).ne'

variable {η : ℝ}

/-- The cosine of a short angle. -/
theorem abs_cos_two_pi_mul_lt_one (hη : 0 < η) (hη' : η < 4⁻¹) : |cos (2 * π * η)| < 1 := by
  have h : 0 < cos (2 * π * η) :=
    cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
  rw [abs_of_pos h, ← cos_zero]
  exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by nlinarith [pi_pos]) (by positivity)

/-- The cosine is larger on the short interval than at its ends. -/
theorem cos_two_pi_mul_lt_cos (hη' : η < 4⁻¹) {t : ℝ} (ht : |t| < η) :
    cos (2 * π * η) < cos (2 * π * t) := by
  rw [← cos_abs (2 * π * t), abs_mul, abs_of_pos two_pi_pos]
  exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
    (by nlinarith [pi_pos])

/-- The cosine is smaller off the short interval than at its ends. -/
theorem cos_lt_cos_two_pi_mul (hη : 0 < η) {t : ℝ} (h1 : η < t) (h2 : t < 1 - η) :
    cos (2 * π * t) < cos (2 * π * η) := by
  rcases le_total t 2⁻¹ with h | h
  · exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
      (by nlinarith [pi_pos])
  · rw [← cos_two_pi_sub (2 * π * t)]
    exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
      (by nlinarith [pi_pos])

/-- **The function takes every value twice.**  Two parameters with one value differ by an integer,
or they are, up to integers and order, one in the short interval and one outside. -/
theorem windingHeight_eq_windingHeight (hη : 0 < η) (hη' : η < 4⁻¹) {s s' : ℝ}
    (h : windingHeight (cos (2 * π * η)) s = windingHeight (cos (2 * π * η)) s') :
    (∃ m : ℤ, s' = s + m) ∨ ∃ a b : ℝ, a ∈ Icc (-η) η ∧ b ∈ Icc η (1 - η) ∧
      ((∃ m : ℤ, a = s + m) ∧ (∃ m : ℤ, b = s' + m) ∨
        (∃ m : ℤ, a = s' + m) ∧ ∃ m : ℤ, b = s + m) := by
  set r := cos (2 * π * η)
  have hr := abs_cos_two_pi_mul_lt_one hη hη'
  have hc : Continuous (windingHeight r) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_windingHeight hr t).continuousAt
  have hden : ∀ t, 0 < (1 - r * cos (2 * π * t)) ^ 2 := fun t =>
    pow_pos (windingHeight_den_pos hr t) 2
  have hinc : InjOn (windingHeight r) (Icc (-η) η) :=
    (strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn fun t ht => by
      rw [interior_Icc] at ht
      rw [(hasDerivAt_windingHeight hr t).deriv]
      exact div_pos (mul_pos two_pi_pos
        (sub_pos.2 (cos_two_pi_mul_lt_cos hη' (abs_lt.2 ht)))) (hden t)).injOn
  have hdec : InjOn (windingHeight r) (Icc η (1 - η)) :=
    (strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn fun t ht => by
      rw [interior_Icc] at ht
      rw [(hasDerivAt_windingHeight hr t).deriv]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pi_pos
        (sub_neg.2 (cos_lt_cos_two_pi_mul hη ht.1 ht.2))) (hden t)).injOn
  have hrep : ∀ t : ℝ, ∃ a, (∃ m : ℤ, a = t + m) ∧ (a ∈ Icc (-η) η ∨ a ∈ Icc η (1 - η)) ∧
      windingHeight r a = windingHeight r t := by
    intro t
    obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico zero_lt_one t (-η)
    refine ⟨t + n, ⟨n, rfl⟩, ?_, ?_⟩
    · rw [zsmul_one] at hn
      rcases le_total (t + n) η with h | h
      · exact Or.inl ⟨hn.1, h⟩
      · exact Or.inr ⟨h, by linarith [hn.2]⟩
    · simpa using (windingHeight_periodic r).int_mul n t
  obtain ⟨a, ⟨m, hm⟩, ha, hwa⟩ := hrep s
  obtain ⟨b, ⟨m', hm'⟩, hb, hwb⟩ := hrep s'
  have hab : windingHeight r a = windingHeight r b := by rw [hwa, hwb, h]
  have hsame : a = b → ∃ j : ℤ, s' = s + j := fun e => ⟨m - m', by push_cast; linarith⟩
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact Or.inl (hsame (hinc ha hb hab))
  · exact Or.inr ⟨a, b, ha, hb, Or.inl ⟨⟨m, hm⟩, m', hm'⟩⟩
  · exact Or.inr ⟨b, a, hb, ha, Or.inr ⟨⟨m', hm'⟩, m, hm⟩⟩
  · exact Or.inl (hsame (hdec ha hb hab))

end SkeinStructure.Spanning
