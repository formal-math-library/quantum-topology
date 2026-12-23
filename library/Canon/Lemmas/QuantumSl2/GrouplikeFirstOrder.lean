import Canon.RepresentationTheory.QuantumGroup.SlTwo.Braided
import Canon.Lemmas.QuantumSl2.TensorPowerFirstOrder

/-!
# The grouplike element `κ` to first order in `h`

On the two-dimensional representation `κ = u r⁻¹` acts as the identity modulo `h` and has the
`h`-coefficient `-1/2` on the highest weight vector, as `K⁻¹` has.
-/

open PowerSeries QuantumSl2

namespace UhTensorPowerRep

/-- `κ` is the identity modulo `h`, with `h`-coefficient `-1/2` in the corner. -/
theorem ribbonGrouplike_firstOrder (S : HopfStructure) :
    tensorRepModH 1 S.ribbonGrouplike = 1 ∧ firstOrder 1 S.ribbonGrouplike 0 0 = -1 / 2 := by
  have hb0 : balancedFactorial vUnit 0 = 1 := by simp [balancedFactorial]
  have hb1 : balancedFactorial vUnit 1 = 1 := by simp [balancedFactorial, balancedInt]
  obtain ⟨w, hw⟩ := exists_mk_eq_firstOrder (rMatrixWord (0 : Fin 2) 1)
  have h0w : coeff 0 (rMatrixWord (0 : Fin 2) 1) = 1 := by
    simp [rMatrixWord, cartanWord, thetaWord, thetaCoeff, coeff_mul, hb0]
  have h1w : coeff 1 (rMatrixWord (0 : Fin 2) 1) =
      (1 / 4 : ℚ) • (FreeAlgebra.ι ℚ ((0 : Fin 2), Generator.H) *
        FreeAlgebra.ι ℚ ((1 : Fin 2), Generator.H)) +
      FreeAlgebra.ι ℚ ((0 : Fin 2), .F) * FreeAlgebra.ι ℚ ((1 : Fin 2), .E) := by
    simp [rMatrixWord, cartanWord, thetaWord, thetaCoeff, coeff_mul, hb0, hb1,
      Finset.Nat.sum_antidiagonal_succ, Finset.sum_range_succ, vDiff, coeff_one,
      Nat.choose_zero_succ, Nat.choose_succ_self]
    norm_num [add_comm]
  have hR : rMatrix (0 : Fin 2) 1 = 1 + (X : ℚ⟦X⟧) • ((C (1 / 4 : ℚ) : ℚ⟦X⟧) •
      (gen 0 .H * gen 1 .H) + gen 0 .F * gen 1 .E) + (X ^ 2 : ℚ⟦X⟧) • w := by
    rw [rMatrix, hw, h0w, h1w]
    simp only [constClass, map_add, map_one, map_mul, gen, wordGen]
    rw [← constClass, constClass_smul, constClass, map_mul, map_mul]
  obtain ⟨v, hv⟩ := exists_mk_eq_firstOrder (rMatrixInvWord (0 : Fin 2) 1)
  have h0v : coeff 0 (rMatrixInvWord (0 : Fin 2) 1) = 1 := by
    simp [rMatrixInvWord, cartanWord, thetaWord, thetaInvCoeff, coeff_mul, hb0]
  have h1v : coeff 1 (rMatrixInvWord (0 : Fin 2) 1) =
      (-1 / 4 : ℚ) • (FreeAlgebra.ι ℚ ((0 : Fin 2), Generator.H) *
        FreeAlgebra.ι ℚ ((1 : Fin 2), Generator.H)) +
      (-1 : ℚ) • (FreeAlgebra.ι ℚ ((0 : Fin 2), .F) * FreeAlgebra.ι ℚ ((1 : Fin 2), .E)) := by
    simp [rMatrixInvWord, cartanWord, thetaWord, thetaInvCoeff, coeff_mul, hb0, hb1,
      Finset.Nat.sum_antidiagonal_succ, Finset.sum_range_succ, vDiff, coeff_one,
      Nat.choose_zero_succ, Nat.choose_succ_self, neg_div, neg_smul]
    norm_num [add_comm, neg_div, neg_smul]
  have hI : rMatrixInv (0 : Fin 2) 1 = 1 + (X : ℚ⟦X⟧) • ((C (-1 / 4 : ℚ) : ℚ⟦X⟧) •
      (gen 0 .H * gen 1 .H) + (C (-1 : ℚ) : ℚ⟦X⟧) • (gen 0 .F * gen 1 .E)) +
      (X ^ 2 : ℚ⟦X⟧) • v := by
    rw [rMatrixInv, hv, h0v, h1v]
    simp only [constClass, map_add, map_one, gen, wordGen]
    rw [← constClass, ← constClass, constClass_smul, constClass_smul, constClass, constClass,
      map_mul, map_mul, map_mul, map_mul]
  obtain ⟨ki, hKi⟩ := exists_wordExpH_eq_firstOrder (0 : Fin 1) (-1 / 2)
  have hSKi : tensorRepModH 1 (S.antipode (Kinv 0)).unop = 1 := by
    rw [Kinv, hKi]
    simp [tensorRepModH_smul, map_smul]
  rw [HopfStructure.ribbonGrouplike, HopfStructure.ribbonElementInv, hR, hI]
  simp only [map_add, map_one, map_smul, map_mul, map_neg, LinearMap.add_apply,
    LinearMap.smul_apply, Module.End.one_apply, Module.End.mul_apply, S.bimod_left,
    S.bimod_right, S.antipode_H, S.antipode_E, S.antipode_F, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, MulOpposite.unop_op, MulOpposite.unop_add, MulOpposite.unop_one,
    MulOpposite.unop_smul, MulOpposite.unop_mul, MulOpposite.unop_neg, MulOpposite.op_neg,
    one_mul]
  constructor
  · simp [tensorRepModH_smul, tensorRepModH_gen, tensorRepModH_K, tensorRepModH_Kinv, hSKi]
  · simp [firstOrder_add, firstOrder_neg, firstOrder_mul, firstOrder_one, firstOrder_K,
      firstOrder_X_smul, firstOrder_X_sq_smul, tensorRepModH_smul,
      tensorRepModH_gen, tensorRepModH_K, tensorRepModH_Kinv, hSKi, genMatrix,
      UhTwoDimRep.genMatrix]
    norm_num

end UhTensorPowerRep
