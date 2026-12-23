import Canon.Other.Proofs.Category.Unitary.MonoidalFunctor
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.LocalModules
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.Unitary

/-!
# Unitary local modules

When the free modules over a commutative algebra in a unitary braided category carry the conjugated
adjoints, the local modules over the algebra form a unitary braided category: the dagger of the
idempotent completion restricts to them and sends the braiding to its inverse.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory

namespace Canon

universe v u

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [BraidedCategory Q] (U : UnitaryStructure Q)
  {A : Q} [MonObj A] [IsCommMonObj A]

open CentralAlgebra FreeModule

/-- Local modules over an algebra with adjoint data form a unitary category. -/
theorem LocalModules.isUnitary (hU : U.toMonoidalUnitaryStructure.IsSumPositive)
    (D : AdjointData U.toMonoidalUnitaryStructure (centralOf A))
    [∀ X : Q, Module.Finite ℂ (X ⟶ X)] : IsUnitary (LocalModules A) := by
  have : ∀ X : FreeModule (centralOf A), Module.Finite ℂ (X ⟶ X) := fun X =>
    Module.Finite.of_injective
      ({ toFun := FreeModule.Hom.map, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
        (X ⟶ X) →ₗ[ℂ] (X.of ⊗ A ⟶ X.of ⊗ A))
      fun _ _ h => FreeModule.hom_ext h
  have hF := D.isSumPositive hU
  refine ⟨
    { toMonoidalUnitaryStructure :=
        MonoidalUnitaryStructure.restrict hF.karoubiUnitaryStructure (isLocalModule A)
      dagger_braiding := fun P R => ObjectProperty.hom_ext _ <| Karoubi.hom_ext _ _ ?_ }⟩
  change (R.obj.p ⊗ₘ P.obj.p) ≫ D.adjoint ((P.obj.p ⊗ₘ R.obj.p) ≫ (braid P.obj.X R.obj.X).hom) ≫
      hF.range (P.obj ⊗ R.obj) = (R.obj.p ⊗ₘ P.obj.p) ≫ (braid P.obj.X R.obj.X).inv
  have hb : D.adjoint (braid P.obj.X R.obj.X).hom = (braid P.obj.X R.obj.X).inv := by
    refine (D.adjoint_free _ _).trans ?_
    rw [U.dagger_braiding]
    rfl
  have hc : (R.obj.p ⊗ₘ P.obj.p) ≫ (braid P.obj.X R.obj.X).inv =
      (braid P.obj.X R.obj.X).inv ≫ (P.obj.p ⊗ₘ R.obj.p) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← R.property.tensorHom_comp_braid, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  have e : hF.range (P.obj ⊗ R.obj) = hF.range P.obj ⊗ₘ hF.range R.obj := hF.range_tensor _ _
  have e₁ := D.unitaryStructure.dagger_tensorHom P.obj.p R.obj.p
  have e₂ := hF.dagger_p_range P.obj
  have e₃ := hF.dagger_p_range R.obj
  change D.adjoint (P.obj.p ⊗ₘ R.obj.p) = D.adjoint P.obj.p ⊗ₘ D.adjoint R.obj.p at e₁
  change D.adjoint P.obj.p ≫ hF.range P.obj = _ at e₂
  change D.adjoint R.obj.p ≫ hF.range R.obj = _ at e₃
  rw [D.adjoint_comp, hb, e₁, e, Category.assoc, tensorHom_comp_tensorHom, e₂, e₃,
    reassoc_of% hc, tensorHom_comp_tensorHom, hF.p_range, hF.p_range, hc]

end Canon

end
