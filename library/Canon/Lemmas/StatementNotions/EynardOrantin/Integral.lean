/-
Two integrals of the recursion kernel.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrals over the segment from `-1` to `1`

## Main results

* `EynardOrantin.integral_kernel`: the integral of `dt / (2 - t)²`.
* `EynardOrantin.integral_arctan`: the integral of `dt / (1 + t²)`.
-/

namespace EynardOrantin

open Real

/-- The integral of `dt / (2 - t)²` along the segment from `-1` to `1`, up to the factor `2`. -/
theorem integral_kernel :
    ∫ t in (0 : ℝ)..1, 1 / (2 - (-1 + (t : ℂ) * (1 - -1))) ^ 2 = 1 / 3 := by
  have h0 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, 3 - 2 * t ≠ 0 := fun t ht h => by
    rw [Set.uIcc_of_le zero_le_one] at ht
    linarith [ht.2]
  have h1 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => (3 - 2 * t)⁻¹ / 2)
      (1 / (3 - 2 * t) ^ 2) t := fun t ht => by
    refine ((((hasDerivAt_id t).const_mul 2).const_sub 3).inv (h0 t ht)).div_const 2
      |>.congr_deriv ?_
    have := h0 t ht
    simp only [id]
    field_simp
  have h2 : ContinuousOn (fun t : ℝ => 1 / (3 - 2 * t) ^ 2) (Set.uIcc 0 1) :=
    continuousOn_const.div (by fun_prop) fun t ht => pow_ne_zero 2 (h0 t ht)
  have h3 : ∀ t : ℝ, 1 / (2 - (-1 + (t : ℂ) * (1 - -1))) ^ 2 = ((1 / (3 - 2 * t) ^ 2 : ℝ) : ℂ) :=
    fun t => by
      push_cast
      ring_nf
  simp only [h3]
  rw [intervalIntegral.integral_ofReal,
    intervalIntegral.integral_eq_sub_of_hasDerivAt h1 h2.intervalIntegrable]
  norm_num

/-- The integral of `dt / (1 + t²)` along the segment from `-1` to `1`, up to the factor `2`. -/
theorem integral_arctan :
    ∫ t in (0 : ℝ)..1, 1 / (1 + (-1 + (t : ℂ) * (1 - -1)) ^ 2) = (π / 4 : ℂ) := by
  have h1 : ∀ t : ℝ, (1 / (1 + (-1 + (t : ℂ) * (1 - -1)) ^ 2) : ℂ) =
      ((1 / (1 + (2 * t - 1) ^ 2) : ℝ) : ℂ) := fun t => by
    push_cast
    ring_nf
  simp only [h1]
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_comp_mul_sub
    (fun t => 1 / (1 + t ^ 2)) two_ne_zero, integral_one_div_one_add_sq]
  norm_num [arctan_neg]
  ring

end EynardOrantin
