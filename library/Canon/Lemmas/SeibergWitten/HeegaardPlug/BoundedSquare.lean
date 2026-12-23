/-
A bounded function that is the square near the origin.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A bounded square

The square is continued by a constant, such that its derivative is bounded by its square root.

## Main result

* `SeibergWitten.HeegaardPlug.exists_bounded_square`
-/

open Filter Set Topology
open scoped ContDiff

namespace SeibergWitten.HeegaardPlug

/-- **A bounded function like the square**: its derivative is bounded by its square root. -/
theorem exists_bounded_square : ∃ (e : ℝ → ℝ) (E : ℝ), ContDiff ℝ ∞ e ∧ (∀ y, e y ≤ y ^ 2) ∧
    (∀ y, y ^ 2 ≤ 1 / 64 → e y = y ^ 2) ∧ (∀ y, 1 / 64 ≤ y ^ 2 → 1 / 64 ≤ e y) ∧
      (∀ y, e y ≤ 1 / 32) ∧ 0 ≤ E ∧ ∀ y, deriv e y ^ 2 ≤ E * e y := by
  let ψ (y : ℝ) : ℝ := Real.smoothTransition (64 * y ^ 2 - 1)
  let e (y : ℝ) : ℝ := y ^ 2 * (1 - ψ y) + ψ y / 64
  have hψ : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const)
  have he : ContDiff ℝ ∞ e := ((contDiff_id.pow 2).mul (contDiff_const.sub hψ)).add
    (hψ.div_const 64)
  have h0 (y : ℝ) : 0 ≤ ψ y ∧ ψ y ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have h1 (y : ℝ) (hy : y ^ 2 ≤ 1 / 64) : e y = y ^ 2 := by
    have h : ψ y = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [e, h]
  have h2 (y : ℝ) (hy : 1 / 32 ≤ y ^ 2) : e y = 1 / 64 := by
    have h : ψ y = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [e, h]
  have h3 (y : ℝ) (hy : 1 / 64 ≤ y ^ 2) : 1 / 64 ≤ e y := by
    simp only [e]
    nlinarith [h0 y]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (he.continuous_deriv (by simp)).continuousOn
  refine ⟨e, max 4 (64 * M ^ 2), he, fun y => ?_, h1, h3, fun y => ?_, by positivity, fun y => ?_⟩
  · obtain h | h := le_total (y ^ 2) (1 / 64)
    · exact (h1 y h).le
    · simp only [e]
      nlinarith [h0 y]
  · obtain h | h := le_total (y ^ 2) (1 / 32)
    · simp only [e]
      nlinarith [h0 y, sq_nonneg y]
    · rw [h2 y h]
      norm_num
  · obtain h | h := lt_or_ge (y ^ 2) (1 / 64)
    · have h4 : e =ᶠ[𝓝 y] fun y => y ^ 2 := by
        filter_upwards [(isOpen_lt (continuous_pow 2) continuous_const).mem_nhds h] with x hx
          using h1 x (le_of_lt hx)
      rw [h4.deriv_eq, h1 y h.le]
      have h5 : deriv (fun y : ℝ => y ^ 2) y = 2 * y := by simp
      rw [h5]
      linarith [mul_le_mul_of_nonneg_right (le_max_left 4 (64 * M ^ 2)) (sq_nonneg y)]
    · obtain h4 | h4 := le_or_gt |y| 1
      · have h5 := hM y (abs_le.1 h4)
        rw [Real.norm_eq_abs] at h5
        have h6 : deriv e y ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [abs_le.1 h5]) (abs_le.1 h5).2
        nlinarith [le_max_right 4 (64 * M ^ 2), h3 y h, sq_nonneg M]
      · have h5 : e =ᶠ[𝓝 y] fun _ => 1 / 64 := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds h4] with x hx
          have h5 : 1 < |x| := hx
          exact h2 x (by nlinarith [sq_abs x])
        rw [h5.deriv_eq, deriv_const, zero_pow two_ne_zero]
        exact mul_nonneg (by positivity) (le_trans (by norm_num) (h3 y h))

end SeibergWitten.HeegaardPlug
