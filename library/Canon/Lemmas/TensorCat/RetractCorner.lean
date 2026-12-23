/-
Objects of the form `U ⊗ Y ⊗ U` for a direct summand `U` of the unit object.
-/
import Canon.Lemmas.TensorCat.Component

/-!
# The corner of a direct summand of the unit object

Let `U` be a direct summand of the unit object of a monoidal category, with inclusion `i`,
retraction `r` and idempotent `p = r ≫ i`. The objects isomorphic to `U ⊗ Y ⊗ U` for some
object `Y` are exactly the objects of the diagonal component subcategory of `p`
(`TensorCat.exists_iso_retract_tensor_iff`); they contain `U` and are closed under the tensor
product.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A direct summand `U` of the unit object satisfies `U ⊗ U ≅ U`, by the inclusion of the
first factor into the unit object followed by the left unit constraint. -/
theorem nonempty_retract_tensor_self_iso {U : C} (R : Retract U (𝟙_ C)) :
    Nonempty (U ⊗ U ≅ U) :=
  ⟨⟨R.i ▷ U ≫ (λ_ U).hom, (λ_ U).inv ≫ R.r ▷ U, componentSubcategory_leftUnitor_hom_inv R U,
    componentSubcategory_leftUnitor_inv_hom R (componentSubcategory_retract R)⟩⟩

/-- An object isomorphic to `U ⊗ Y ⊗ U` lies in the diagonal component subcategory of the
idempotent of the direct summand `U` of the unit object. -/
theorem componentSubcategory_of_iso_retract_tensor {U : C} (R : Retract U (𝟙_ C)) {X Y : C}
    (e : X ≅ U ⊗ Y ⊗ U) : componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) X :=
  componentSubcategory_of_mono e.hom
    (componentSubcategory_tensor (componentSubcategory_retract R)
      (componentSubcategory_tensor
        (⟨id_whiskerRight _ _, MonoidalCategory.whiskerLeft_id _ _⟩ :
          componentSubcategory (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)) Y)
        (componentSubcategory_retract R)))

/-- An object of the diagonal component subcategory of the idempotent of a direct summand `U`
of the unit object is isomorphic to `U ⊗ Y ⊗ U` for some `Y`, namely for itself. -/
theorem exists_iso_retract_tensor_of_componentSubcategory {U : C} (R : Retract U (𝟙_ C))
    {X : C} (hX : componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) X) :
    ∃ Y : C, Nonempty (X ≅ U ⊗ Y ⊗ U) := by
  let el : U ⊗ X ≅ X := ⟨R.i ▷ X ≫ (λ_ X).hom, (λ_ X).inv ≫ R.r ▷ X,
    componentSubcategory_leftUnitor_hom_inv R X, componentSubcategory_leftUnitor_inv_hom R hX⟩
  let er : X ⊗ U ≅ X := ⟨X ◁ R.i ≫ (ρ_ X).hom, (ρ_ X).inv ≫ X ◁ R.r,
    componentSubcategory_rightUnitor_hom_inv R X, componentSubcategory_rightUnitor_inv_hom R hX⟩
  exact ⟨X, ⟨el.symm ≪≫ whiskerLeftIso U er.symm⟩⟩

/-- The objects isomorphic to `U ⊗ Y ⊗ U` for some `Y` are the objects of the diagonal
component subcategory of the idempotent of the direct summand `U` of the unit object. -/
theorem exists_iso_retract_tensor_iff {U : C} (R : Retract U (𝟙_ C)) (X : C) :
    (∃ Y : C, Nonempty (X ≅ U ⊗ Y ⊗ U)) ↔ componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) X :=
  ⟨fun ⟨_, ⟨e⟩⟩ => componentSubcategory_of_iso_retract_tensor R e,
    exists_iso_retract_tensor_of_componentSubcategory R⟩

/-- A direct summand `U` of the unit object is isomorphic to `U ⊗ Y ⊗ U` for some `Y`. -/
theorem exists_iso_retract_tensor_self {U : C} (R : Retract U (𝟙_ C)) :
    ∃ Y : C, Nonempty (U ≅ U ⊗ Y ⊗ U) :=
  exists_iso_retract_tensor_of_componentSubcategory R (componentSubcategory_retract R)

/-- The tensor product of two objects of the form `U ⊗ Y ⊗ U` is of this form. -/
theorem exists_iso_retract_tensor_of_tensor {U X X' Y Y' : C} (e : X ≅ U ⊗ Y ⊗ U)
    (e' : X' ≅ U ⊗ Y' ⊗ U) : ∃ Z : C, Nonempty (X ⊗ X' ≅ U ⊗ Z ⊗ U) :=
  ⟨(Y ⊗ U) ⊗ U ⊗ Y', ⟨tensorIso e e' ≪≫ α_ U (Y ⊗ U) (U ⊗ Y' ⊗ U) ≪≫
    whiskerLeftIso U (whiskerLeftIso (Y ⊗ U) (α_ U Y' U).symm ≪≫
      (α_ (Y ⊗ U) (U ⊗ Y') U).symm)⟩⟩

end TensorCat
