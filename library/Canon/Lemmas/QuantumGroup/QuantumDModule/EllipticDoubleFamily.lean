/-
The canonical matrices of the elliptic double form fusion families.
-/
import Canon.QuantumGroup.QuantumDModule.EllipticDouble
import Canon.Lemmas.QuantumGroup.QuantumDModule.CanonicalMatrix
import Canon.Lemmas.QuantumGroup.QuantumDModule.FusionFamily

/-!
# The canonical matrices of the elliptic double

The families `A_W` and `B_W` of the algebra of quantum differential operators are natural, are `1`
at the trivial module and satisfy fusion (`isFusionFamily_matA`, `isFusionFamily_matB`), so that
they are invertible and satisfy the reflection equation; together they satisfy the cross relation
(`cross_matB_matA`).
-/

open TensorProduct

namespace Hopf.RibbonCompletion

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U]

namespace EllipticDouble

variable (𝓡 : RibbonCompletion k U)

/-- The projection to `D_q(U)` on matrices. -/
noncomputable def projMatrix (E : Type*) [AddCommGroup E] [Module k E] :
    Module.End k E ⊗[k] TensorAlgebra k (𝓡.coefficientSpace × 𝓡.coefficientSpace) →ₐ[k]
      Module.End k E ⊗[k] 𝓡.EllipticDouble :=
  Algebra.TensorProduct.map (AlgHom.id k _) (proj 𝓡)

/-- Relations between all entries give an equation of matrices. -/
theorem projMatrix_eq_of_rel {E : Type*} [AddCommGroup E] [Module k E] [FiniteDimensional k E]
    {s t : Module.End k E ⊗[k] TensorAlgebra k (𝓡.coefficientSpace × 𝓡.coefficientSpace)}
    (h : ∀ ω, Rel 𝓡 (entry _ ω s) (entry _ ω t)) : projMatrix 𝓡 E s = projMatrix 𝓡 E t :=
  lid_rTensor_ext fun ω => by
    change TensorProduct.lid k _ (ω.rTensor _ ((proj 𝓡).toLinearMap.lTensor _ s)) =
      TensorProduct.lid k _ (ω.rTensor _ ((proj 𝓡).toLinearMap.lTensor _ t))
    rw [lid_rTensor_lTensor, lid_rTensor_lTensor]
    exact RingQuot.mkAlgHom_rel k (h ω)

variable (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W)

/-- The projection fixes a matrix of scalars. -/
theorem projMatrix_tmul_one (E : Type*) [AddCommGroup E] [Module k E] (T : Module.End k E) :
    projMatrix 𝓡 E (T ⊗ₜ[k] 1) = T ⊗ₜ[k] 1 := by
  rw [projMatrix, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]

/-- The projection on matrices commutes with the first leg. -/
theorem projMatrix_firstLeg (s : Module.End k V.V ⊗[k]
      TensorAlgebra k (𝓡.coefficientSpace × 𝓡.coefficientSpace)) :
    projMatrix 𝓡 (V.V ⊗[k] W.V) (firstLeg k V.V W.V _ s) =
      firstLeg k V.V W.V _ (projMatrix 𝓡 V.V s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul f x => rfl
  | add p q hp hq => simp only [map_add, hp, hq]

/-- The projection on matrices commutes with the second leg. -/
theorem projMatrix_secondLeg (s : Module.End k W.V ⊗[k]
      TensorAlgebra k (𝓡.coefficientSpace × 𝓡.coefficientSpace)) :
    projMatrix 𝓡 (V.V ⊗[k] W.V) (secondLeg k V.V W.V _ s) =
      secondLeg k V.V W.V _ (projMatrix 𝓡 W.V s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul f x => rfl
  | add p q hp hq => simp only [map_add, hp, hq]

/-- Each copy of the canonical matrices is a fusion family. -/
theorem isFusionFamily_projMatrix (b : Bool) :
    𝓡.IsFusionFamily fun W hW => projMatrix 𝓡 W.V (generatorMatrix 𝓡 b W hW) where
  trivial := (projMatrix_eq_of_rel 𝓡 (t := 1) fun ω => Or.inl ⟨b, ω, rfl, rfl⟩).trans (map_one _)
  natural V W hV hW f hf := by
    have e : ∀ (W : FDRep k U) (hW : 𝓡.category W), projMatrix 𝓡 W.V (generatorMatrix 𝓡 b W hW) =
        ((proj 𝓡).toLinearMap ∘ₗ generator 𝓡 b).lTensor _ (𝓡.canonicalElement W hW) :=
      fun W hW => (LinearMap.lTensor_comp_apply _ _ _ _).symm
    rw [e, e]
    exact 𝓡.canonicalElement_natural _ V W hV hW f hf
  fusion V W hV hW := by
    have h := projMatrix_eq_of_rel 𝓡 fun ω => Or.inr (Or.inl ⟨b, V, W, hV, hW, ω, rfl, rfl⟩)
    rw [map_mul, map_mul, map_mul, projMatrix_firstLeg, projMatrix_secondLeg, projMatrix_tmul_one]
      at h
    exact h

/-- The family `A_W` is a fusion family. -/
theorem isFusionFamily_matA : 𝓡.IsFusionFamily (matA 𝓡) :=
  isFusionFamily_projMatrix 𝓡 false

/-- The family `B_W` is a fusion family. -/
theorem isFusionFamily_matB : 𝓡.IsFusionFamily (matB 𝓡) :=
  isFusionFamily_projMatrix 𝓡 true

/-- The cross relation `R₂₁ B₁ R₁₂ A₂ = A₂ R₂₁ B₁ R₂₁⁻¹`. -/
theorem cross_matB_matA :
    (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] (1 : 𝓡.EllipticDouble) *
        firstLeg k V.V W.V _ (matB 𝓡 V hV) * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 *
        secondLeg k V.V W.V _ (matA 𝓡 W hW) =
      secondLeg k V.V W.V _ (matA 𝓡 W hW) * (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 *
        firstLeg k V.V W.V _ (matB 𝓡 V hV) * ((𝓡.rMatrixSwap V W hV hW)⁻¹).val ⊗ₜ[k] 1 := by
  have h := projMatrix_eq_of_rel 𝓡 fun ω => Or.inr (Or.inr ⟨V, W, hV, hW, ω, rfl, rfl⟩)
  simp only [map_mul, projMatrix_firstLeg, projMatrix_secondLeg, projMatrix_tmul_one] at h
  exact h

end EllipticDouble

end Hopf.RibbonCompletion
