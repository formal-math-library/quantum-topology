/-
The twist from the R-matrix with one leg in a Hopf algebra.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.Vacuum.Moment
import Canon.Lemmas.StatementNotions.GenusOne.HalfLoopFamily
import Canon.Lemmas.StatementNotions.GenusOne.RMatrixAction

/-!
# The twist from the R-matrix with one leg in a Hopf algebra

Lemmas only.

## Main results

* `StatementNotions.GenusOne.IsRMatrixLeg.contractLegs_eq`: the legs of `R₂₁ R` contracted with the
  antipode are the inverse square of the twist.
* `StatementNotions.GenusOne.HalfRMatrix.commute_twistSqInv`: the twist commutes with the R-matrix.
-/

open TensorProduct QuantumGroup ChainFactorization
open ShortProofs.CharacterVariety.Model ShortProofs.CharacterVariety.Vacuum

noncomputable section

namespace StatementNotions.GenusOne

variable {I Λ : Type} [Fintype I] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {H : Type*} [Ring H] [HopfAlgebra ℂ H]
  {D : RibbonDatum G ℂ q} {ρ : ∀ V : FreeLusztigRep G ℂ q, H →ₐ[ℂ] Module.End ℂ V.obj.V}
  {L L' : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] H}

/-- The contraction of the legs is the contraction with the coevaluation. -/
private theorem coevContract_secondLeg {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (ρ : H →ₐ[ℂ] Module.End ℂ V) (X : Module.End ℂ V ⊗[ℂ] H) :
    QuantumDModule.coevContract ℂ V (Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
      (secondLeg _ (Hopf.dualRep ρ) X)) = contractLegs ρ X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X Y hX hY => simp only [map_add, hX, hY]
  | tmul x u =>
    have h := QuantumDModule.coevContract_map_mul x (Hopf.dualRep ρ u) 1
    rw [mul_one, QuantumDModule.coevContract_one, mul_one] at h
    exact h.trans (congrArg (x * ·) (QuantumDModule.untranspose_transpose _))

/-- **The twist from the double braiding**: the legs of `R₂₁ R` contracted with the antipode are the
inverse square of the twist. -/
theorem IsRMatrixLeg.contractLegs_eq (hR : IsRMatrixLeg D ρ L L')
    (hρ : ∀ V, ρ (dualObj V) = Hopf.dualRep (ρ V))
    (hD : IsDoubleBraidingTwist D) (V : FreeLusztigRep G ℂ q) :
    contractLegs (ρ V) (L' V * L V) = twistSqInv D V := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have h1 := congrArg₂ (· * ·) (hR.act_upper V (dualObj V)) (hR.act_lower V (dualObj V))
  simp only [hρ, ← map_mul] at h1
  rw [← coevContract_secondLeg]
  refine (congrArg (QuantumDModule.coevContract ℂ V.obj.V) h1).trans
    ((congrArg (LinearMap.tensorDualToEnd ℂ V.obj.V) (hD V)).trans
      ((LinearMap.tensorDualToEnd_map _ 1 _).trans ?_))
  rw [LinearMap.tensorDualToEnd_coevaluation]
  rfl

/-- The twist commutes with the R-matrix. -/
theorem HalfRMatrix.commute_twistSqInv (P : HalfRMatrix G q) (D : RibbonDatum G ℂ q)
    (V : FreeLusztigRep G ℂ q) : Commute (twistSqInv D V ⊗ₜ[ℂ] 1) (P.upperMatrix V) := by
  obtain ⟨f, hf⟩ := exists_endo_twistSqInv D V
  have h1 (X : Module.End ℂ V.obj.V ⊗[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q) :
      afterMap _ f.hom.1 X = f.hom.1 ⊗ₜ[ℂ] 1 * X ∧ beforeMap _ f.hom.1 X = X * f.hom.1 ⊗ₜ[ℂ] 1 := by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul e a => simp [Algebra.TensorProduct.tmul_mul_tmul, Module.End.mul_eq_comp]
    | add x y hx hy => simp only [map_add, mul_add, add_mul, hx.1, hx.2, hy.1, hy.2, and_self]
  rw [← hf]
  exact (h1 _).1.symm.trans ((P.endIntertwines_upperMatrix f).trans (h1 _).2)

end StatementNotions.GenusOne

end
