/-
A unitary fusion category in a smaller universe of morphisms.
-/
import Canon.Lemmas.TensorCat.UnitaryModel

/-!
# Shrinking the morphisms of a unitary fusion category

* `TensorCat.exists_shrinkHoms_isUnitaryFusion`: a unitary fusion category is tensor equivalent
  to one with the same objects and morphisms in any universe.
-/

universe w u₂ v₂

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TensorCat

open DaggerCategory

attribute [local instance] shrinkHomsSMul shrinkHomsLinear

/-- A unitary fusion category is tensor equivalent to one with morphisms in any universe. -/
theorem exists_shrinkHoms_isUnitaryFusion (X : Type u₂) [Category.{v₂} X] [Preadditive X]
    [Linear ℂ X] [MonoidalCategory X] [IsFusion ℂ X] [DaggerCategory X] [IsUnitaryFusion X] :
    ∃ (U : Type u₂) (_ : Category.{w} U) (_ : Preadditive U) (_ : Linear ℂ U)
      (_ : MonoidalCategory U) (_ : IsFusion ℂ U) (_ : DaggerCategory U),
      IsUnitaryFusion U ∧ IsTensorEquivalent ℂ U X := by
  have : IsLocallyFinite ℂ X := (inferInstance : IsFusion ℂ X).toIsLocallyFinite
  have hsmall : LocallySmall.{w} X := ⟨fun A B =>
    haveI := IsLocallyFinite.finite_hom (k := ℂ) A B
    small_of_finite_of_small.{_, _, w} ℂ (A ⟶ B)⟩
  let e : X ≌ ShrinkHoms.{u₂} X := ShrinkHoms.equivalence X
  have hlin : e.inverse.Linear ℂ := shrinkHoms_inverse_linear ℂ X
  have hadd : e.inverse.Additive :=
    inferInstanceAs (ShrinkHoms.inverse X).Additive
  let _ : MonoidalCategory (ShrinkHoms.{u₂} X) := Monoidal.transport e
  let hG : e.inverse.Monoidal :=
    inferInstanceAs (Monoidal.equivalenceTransported e).inverse.Monoidal
  have hU : IsFusion ℂ (ShrinkHoms.{u₂} X) := by
    let hF : e.functor.Monoidal :=
      letI : e.symm.functor.Monoidal := hG
      e.symm.inverseMonoidal
    have hFa : e.functor.Additive :=
      haveI : e.symm.functor.Additive := hadd
      e.symm.inverse_additive
    have hFl : e.functor.Linear ℂ :=
      haveI : e.symm.functor.Additive := hadd
      haveI : e.symm.functor.Linear ℂ := hlin
      e.symm.inverseLinear ℂ
    exact IsFusion.of_equivalence ℂ e
  let _ : DaggerCategory (ShrinkHoms.{u₂} X) := DaggerCategory.transport e.inverse
  have hu : ∀ A : X, dagger (e.unit.app A) = e.unitInv.app A := fun A => by
    change dagger (𝟙 A) = 𝟙 A
    exact dagger_id A
  have hε : dagger (ε e.inverse) = η e.inverse := hu _
  have hμ : ∀ A B, dagger (μ e.inverse A B) = δ e.inverse A B := fun A B => hu _
  exact ⟨ShrinkHoms.{u₂} X, inferInstance, inferInstance, inferInstance, inferInstance, hU,
    inferInstance, IsUnitaryFusion.transport e.inverse hε hμ,
    ⟨e.inverse, inferInstance, IsTensorFunctor.of_instances e.inverse, e.isEquivalence_inverse⟩⟩

end TensorCat
