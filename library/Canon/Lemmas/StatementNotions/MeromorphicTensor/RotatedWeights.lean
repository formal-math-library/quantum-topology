/-
Rotations of the loop rescale Drinfeld polynomials.
-/
import Canon.Lemmas.StatementNotions.MeromorphicTensor.SimultaneousRotation
import Canon.QuantumGroup.QuantumAffineModule

/-!
# Drinfeld polynomials of rotated modules

## Main results

* `StatementNotions.MeromorphicTensor.isHighestLWeightVector_rotatedModule`: if the polynomials of a
  highest ℓ-weight vector of `W` are the `P_i(u)`, then in `W(α)` they are the `P_i(αu)`.
-/

noncomputable section

namespace StatementNotions.MeromorphicTensor

open Polynomial QuantumGroup QuantumGroup.QuantumAffine
open scoped ModuleCat

/-- The degree of `P(au)`. -/
theorem natDegree_comp_C_mul_X (P : ℂ[X]) (a : ℂˣ) :
    (P.comp (C (a : ℂ) * X)).natDegree = P.natDegree := by
  rw [natDegree_comp, natDegree_C_mul_X _ a.ne_zero, mul_one]

/-- `P(au)` as a power series. -/
theorem coe_comp_C_mul_X (P : ℂ[X]) (a : ℂˣ) :
    ((P.comp (C (a : ℂ) * X) : ℂ[X]) : PowerSeries ℂ) = PowerSeries.rescale (a : ℂ) P := by
  ext n
  rw [coeff_coe, PowerSeries.coeff_rescale, coeff_coe, comp_C_mul_X_coeff, mul_comm]

/-- The reversed polynomial of `P(au)` as a power series. -/
theorem coe_reverse_comp_C_mul_X (P : ℂ[X]) (a : ℂˣ) :
    ((P.comp (C (a : ℂ) * X)).reverse : PowerSeries ℂ) =
      PowerSeries.C ((a : ℂ) ^ P.natDegree) *
        PowerSeries.rescale ((a⁻¹ : ℂˣ) : ℂ) (P.reverse : PowerSeries ℂ) := by
  ext n
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, coeff_coe, coeff_coe, coeff_reverse,
    coeff_reverse, natDegree_comp_C_mul_X, comp_C_mul_X_coeff, Units.val_inv_eq_inv_val]
  rcases le_or_gt n P.natDegree with h | h
  · rw [revAt_le h, inv_pow, pow_sub₀ _ a.ne_zero h]
    ring
  · simp [revAt_eq_self_of_lt h, coeff_eq_zero_of_natDegree_lt h]

variable {I : Type} {D : CartanDatum I} {q : ℂˣ}

/-- The rotation by `α` turns the polynomials `P_i(u)` of a highest ℓ-weight vector into
`P_i(αu)`. -/
theorem isHighestLWeightVector_rotatedModule (α : ℂˣ) {W : ModuleCat.{0} (QuantumAffine D q)}
    {P : I → ℂ[X]} {w : W} (h : IsHighestLWeightVector D q W P w) :
    IsHighestLWeightVector D q ((rotatedModule D q α).obj W)
      (fun i => (P i).comp (C (α : ℂ) * X)) (rotateEquiv α W w) := by
  have hC (a b : ℂ) : PowerSeries.rescale a (PowerSeries.C b) = PowerSeries.C b := by
    ext n
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
    split_ifs with h <;> simp [h]
  have hc (i : I) (b : ℂˣ) : ((P i).comp (C (α : ℂ) * X)).comp (C (b : ℂ) * X) =
      ((P i).comp (C (b : ℂ) * X)).comp (C (α : ℂ) * X) := by
    ext n
    simp only [comp_C_mul_X_coeff]
    ring
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨(rotateEquiv α W).map_ne_zero_iff.2 h0, ?_, fun i r => ?_, fun i => ?_⟩
  · change rotateEquiv α W ((affineRotation D q α).1 (cHalf D q 1) • w) = _
    rw [affineRotation_cHalf, h1]
  · rw [x_smul_rotateEquiv, h2, map_zero, smul_zero]
  · obtain ⟨h4, Ψ, h5, h6, h7⟩ := h3 i
    refine ⟨by simpa [comp_C_mul_X_coeff] using h4,
      fun s => PowerSeries.rescale ((α ^ (s : ℤ) : ℂˣ) : ℂ) (Ψ s), fun s n => ?_, ?_, ?_⟩
    · rw [phi_smul_rotateEquiv, h5, PowerSeries.coeff_rescale, mul_smul, map_smul, zpow_mul,
        zpow_natCast, Units.val_zpow_eq_zpow_val]
    · have := congrArg (PowerSeries.rescale (α : ℂ)) h6
      simp only [map_mul, coe_mul, coe_C, hC] at this
      simpa only [hc, coe_comp_C_mul_X _ α, natDegree_comp_C_mul_X, coe_mul, coe_C, Units.val_one,
        zpow_one] using this
    · have := congrArg (PowerSeries.rescale ((α⁻¹ : ℂˣ) : ℂ)) h7
      simp only [map_mul, coe_mul, coe_C, hC] at this
      simp only [hc, coe_reverse_comp_C_mul_X _ α, natDegree_comp_C_mul_X, coe_mul, coe_C,
        Units.val_neg, Units.val_one, zpow_neg_one]
      linear_combination PowerSeries.C ((α : ℂ) ^ (P i).natDegree) * this

end StatementNotions.MeromorphicTensor

end
