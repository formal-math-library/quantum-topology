/-
Matrices of translations of a Hopf algebra.
-/
import Canon.Lemmas.FurtherNotions.QuantumDModule.OperatorMatrix
import Canon.Lemmas.QuantumGroup.QuantumDModule.Intertwines

/-!
# Translations of a Hopf algebra

For a module `W` over a Hopf algebra `U` the matrix `T_W ∈ End W ⊗ End U` takes `h` to
`∑ ρ(h₍₂₎) ⊗ h₍₁₎`. These matrices are natural, and `T₁ T₂ = T_{V ⊗ W}`
(`translationMatrix_tensor`).
-/

open TensorProduct FurtherNotions.QuantumDModule

namespace Hopf.RibbonCompletion.DiffOp

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U]

variable (V W : FDRep k U)

/-- `x ↦ (ρ_W ⊗ id) Δᵒᵖ x`. -/
noncomputable def opDiag : U →ₐ[k] Module.End k W.V ⊗[k] U :=
  (Algebra.TensorProduct.map W.ρ (AlgHom.id k U)).comp
    ((Algebra.TensorProduct.comm k U U).toAlgHom.comp (Bialgebra.comulAlgHom k U))

/-- The matrix of operators on `U` that takes `x` to `(ρ_W ⊗ id) Δᵒᵖ x`. -/
noncomputable def translationMatrix : Module.End k W.V ⊗[k] Module.End k U :=
  (exists_valueAt_eq (opDiag W).toLinearMap).choose

/-- The values of the translations. -/
theorem valueAt_translationMatrix (h : U) : valueAt h (translationMatrix W) = opDiag W h :=
  (exists_valueAt_eq (opDiag W).toLinearMap).choose_spec h

/-- `(g ⊗ (a ⊗ b)) ↦ (g ⊗ ρ_W b) ⊗ a`. -/
private noncomputable def turnLegs :
    Module.End k V.V ⊗[k] (U ⊗[k] U) →ₐ[k] Module.End k (V.V ⊗[k] W.V) ⊗[k] U :=
  ((Algebra.TensorProduct.map ((Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
      (Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V)) W.ρ)) (AlgHom.id k U)).comp
    (Algebra.TensorProduct.assoc k k k (Module.End k V.V) U U).symm.toAlgHom).comp
      (Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V))
        (Algebra.TensorProduct.comm k U U).toAlgHom)

/-- The opposite coproduct on the entries of a matrix on `V`, with its first leg on `W`. -/
private noncomputable def insertLeg :
    Module.End k V.V ⊗[k] U →ₐ[k] Module.End k (V.V ⊗[k] W.V) ⊗[k] U :=
  (turnLegs V W).comp (Algebra.TensorProduct.map (AlgHom.id k _) (Bialgebra.comulAlgHom k U))

private theorem insertLeg_tmul (g : Module.End k V.V) (u : U) : insertLeg V W (g ⊗ₜ[k] u) =
    firstLeg k V.V W.V U (g ⊗ₜ[k] 1) * secondLeg k V.V W.V U (opDiag W u) := by
  change turnLegs V W (g ⊗ₜ[k] Coalgebra.comul u) = _ * secondLeg k V.V W.V U
    (Algebra.TensorProduct.map W.ρ (AlgHom.id k U) (TensorProduct.comm k U U (Coalgebra.comul u)))
  generalize (Coalgebra.comul u : U ⊗[k] U) = s
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.comm_tmul, Algebra.TensorProduct.map_tmul, firstLeg_tmul, secondLeg_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    exact congrArg (· ⊗ₜ[k] a) (TensorProduct.ext' fun _ _ => rfl)
  | add p q hp hq => simp only [map_add, tmul_add, mul_add, hp, hq]

/-- The translations are natural. -/
theorem translationMatrix_natural {f : V.V →ₗ[k] W.V} (hf : IsRepHom V.ρ W.ρ f) :
    Intertwines f (translationMatrix V) (translationMatrix W) :=
  intertwines_of_valueAt fun u => by
    rw [valueAt_translationMatrix, valueAt_translationMatrix]
    change (LinearMap.llcomp k V.V V.V W.V f).rTensor U (Algebra.TensorProduct.map V.ρ
        (AlgHom.id k U) (TensorProduct.comm k U U (Coalgebra.comul u))) =
      (LinearMap.lcomp k W.V f).rTensor U (Algebra.TensorProduct.map W.ρ
        (AlgHom.id k U) (TensorProduct.comm k U U (Coalgebra.comul u)))
    generalize TensorProduct.comm k U U (Coalgebra.comul u) = s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => exact congrArg (· ⊗ₜ[k] b) (hf a)
    | add p q hp hq => simp only [map_add, hp, hq]

/-- The translation of the trivial module. -/
theorem translationMatrix_trivial : translationMatrix (FDRep.trivial k U) = 1 := by
  refine valueAt_ext fun h => ?_
  have e : ∀ t : U ⊗[k] U, Algebra.TensorProduct.map (FDRep.trivial k U).ρ (AlgHom.id k U)
      (TensorProduct.comm k U U t) = (1 : Module.End k k) ⊗ₜ[k]
        TensorProduct.rid k U ((Coalgebra.counit (R := k)).lTensor U t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, tmul_zero]
    | tmul a b =>
      rw [TensorProduct.comm_tmul, Algebra.TensorProduct.map_tmul, LinearMap.lTensor_tmul,
        TensorProduct.rid_tmul, ← TensorProduct.smul_tmul, AlgHom.id_apply]
      exact congrArg (· ⊗ₜ[k] a) (LinearMap.ext_ring (by simp [FDRep.trivial, Hopf.trivialRep]))
    | add p q hp hq => simp only [map_add, tmul_add, hp, hq]
  refine (valueAt_translationMatrix _ h).trans ((e (Coalgebra.comul h)).trans ?_)
  rw [Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]
  rfl

/-- **The product of translations**: `T₁ T₂ = T_{V ⊗ W}`. -/
theorem translationMatrix_tensor :
    firstLeg k V.V W.V (Module.End k U) (translationMatrix V) *
        secondLeg k V.V W.V (Module.End k U) (translationMatrix W) =
      translationMatrix (V.tensor W) := by
  refine valueAt_ext fun h => ?_
  refine (firstLeg_mul_secondLeg (valueAt_translationMatrix V) (insertLeg_tmul W V) _ h).trans ?_
  refine Eq.trans ?_ (valueAt_translationMatrix (V.tensor W) h).symm
  rw [valueAt_translationMatrix]
  let Ξ : U ⊗[k] (U ⊗[k] U) →ₗ[k] Module.End k (V.V ⊗[k] W.V) ⊗[k] U :=
    (TensorProduct.comm k U (Module.End k (V.V ⊗[k] W.V))).toLinearMap ∘ₗ
      ((Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
        (Algebra.TensorProduct.map V.ρ W.ρ)).toLinearMap.lTensor U
  have e₁ : ∀ t : U ⊗[k] U, conjLeg U (TensorProduct.comm k W.V V.V) (insertLeg W V
      (Algebra.TensorProduct.map W.ρ (AlgHom.id k U) (TensorProduct.comm k U U t))) =
        Ξ (TensorProduct.assoc k U U U ((Coalgebra.comul (R := k)).rTensor U t)) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul a b =>
      change conjLeg U (TensorProduct.comm k W.V V.V)
          (turnLegs W V (W.ρ b ⊗ₜ[k] Coalgebra.comul a)) =
        Ξ (TensorProduct.assoc k U U U (Coalgebra.comul a ⊗ₜ[k] b))
      generalize (Coalgebra.comul a : U ⊗[k] U) = s
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, add_tmul, tmul_add, hp, hq]
      | tmul c d => exact congrArg (· ⊗ₜ[k] c) (TensorProduct.ext' fun _ _ => rfl)
  have e₂ : ∀ t : U ⊗[k] U, Ξ ((Coalgebra.comul (R := k)).lTensor U t) =
      Algebra.TensorProduct.map (tensorRep V.ρ W.ρ) (AlgHom.id k U)
        (TensorProduct.comm k U U t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul a b => rfl
  exact (e₁ (Coalgebra.comul h)).trans ((congrArg Ξ (LinearMap.congr_fun Coalgebra.coassoc h)).trans
    (e₂ (Coalgebra.comul h)))

end Hopf.RibbonCompletion.DiffOp
