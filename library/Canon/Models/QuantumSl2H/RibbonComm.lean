import Canon.Models.QuantumSl2H.RibbonAlg

noncomputable section

open TensorProduct PowerSeries CompletedTensorProduct

namespace UhSl2

namespace RibbonAlg

variable {A : Type} [Ring A] [Algebra ℚ⟦X⟧ A]

/-- `R₂₁ R ∈ A ⊗̂ A`; `rr` is `rrOf rMat`. -/
def rrOf (R : A ⊗̂[ℚ] A) : A ⊗̂[ℚ] A :=
  completedMul _ (CompletedTensorProduct.map (TensorProduct.comm _ A A).toLinearMap R) R

/-- The coefficientwise flip of `(U ⊗ U)⟦h⟧` is an involution. -/
theorem flipU_flipU (y : UU2) : PowerSeries.map (Algebra.TensorProduct.comm ℚ U U).toRingHom
    (PowerSeries.map (Algebra.TensorProduct.comm ℚ U U).toRingHom y) = y := by
  ext n
  simp only [coeff_map]
  induction coeff n y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add x z hx hz => rw [map_add, map_add, hx, hz]

/-- `Δ(x) R₂₁ R = R₂₁ R Δ(x)` in `𝕌 ⊗̂ 𝕌`. -/
theorem comul_mul_rr (𝓗 : TopologicalHopfAlgebra ℚ UU) {R : UU ⊗̂[ℚ] UU}
    (hR : 𝓗.IsQuasitriangularElement R) (x : UU) :
    completedMul _ (𝓗.comul x) (rrOf R) = completedMul _ (rrOf R) (𝓗.comul x) := by
  apply tensorEquiv.injective
  have h := congrArg tensorEquiv (hR.comul_op x)
  simp only [tensorEquiv_completedMul, tensorEquiv_map_comm] at h
  have h' := congrArg (PowerSeries.map (Algebra.TensorProduct.comm ℚ U U).toRingHom) h
  simp only [map_mul, flipU_flipU] at h'
  simp only [rrOf, tensorEquiv_completedMul, tensorEquiv_map_comm]
  rw [← mul_assoc, h', mul_assoc, h, ← mul_assoc]

end RibbonAlg

end UhSl2
