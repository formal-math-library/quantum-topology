import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Retract

/-!
# Whiskering with a direct summand of the unit object

For a direct summand `U` of the unit object of a monoidal category, with inclusion `i` and
retraction `r`, whiskering a morphism `f : X ⟶ Y` with `U` is conjugate to `f` under the maps
`X ⊗ U ⟶ X ⊗ 𝟙 ≅ X` and `U ⊗ X ⟶ 𝟙 ⊗ X ≅ X`, and these maps satisfy the triangle identity.
These are the unit laws of the bicategory of components of a monoidal category.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {U : C} (R : Retract U (𝟙_ C))

/-- Whiskering `f : X ⟶ Y` on the right with a summand `U` of the unit object is conjugate to
`f` under `X ⊗ U ⟶ X ⊗ 𝟙 ≅ X` and `Y ≅ Y ⊗ 𝟙 ⟶ Y ⊗ U`. -/
theorem whiskerRight_retract_eq {X Y : C} (f : X ⟶ Y) :
    f ▷ U = (X ◁ R.i ≫ (ρ_ X).hom) ≫ f ≫ (ρ_ Y).inv ≫ Y ◁ R.r := by
  rw [Category.assoc, ← rightUnitor_naturality_assoc, Iso.hom_inv_id_assoc,
    whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp, R.retract,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- Whiskering `f : X ⟶ Y` on the left with a summand `U` of the unit object is conjugate to
`f` under `U ⊗ X ⟶ 𝟙 ⊗ X ≅ X` and `Y ≅ 𝟙 ⊗ Y ⟶ U ⊗ Y`. -/
theorem whiskerLeft_retract_eq {X Y : C} (f : X ⟶ Y) :
    U ◁ f = (R.i ▷ X ≫ (λ_ X).hom) ≫ f ≫ (λ_ Y).inv ≫ R.r ▷ Y := by
  rw [Category.assoc, ← leftUnitor_naturality_assoc, Iso.hom_inv_id_assoc,
    ← whisker_exchange_assoc, ← comp_whiskerRight, R.retract, id_whiskerRight, Category.comp_id]

/-- The triangle identity for the maps `X ⊗ U ⟶ X` and `U ⊗ Y ⟶ Y` of a summand `U` of the
unit object. -/
theorem associator_hom_whiskerLeft_retract (X Y : C) :
    (α_ X U Y).hom ≫ X ◁ (R.i ▷ Y ≫ (λ_ Y).hom) = (X ◁ R.i ≫ (ρ_ X).hom) ▷ Y := by
  rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, ← MonoidalCategory.triangle,
    associator_naturality_middle_assoc]

/-- The triangle identity for a summand `U` of the unit object, with the associativity
constraint on the other side. -/
theorem associator_inv_whiskerRight_retract (X Y : C) :
    (α_ X U Y).inv ≫ (X ◁ R.i ≫ (ρ_ X).hom) ▷ Y = X ◁ (R.i ▷ Y ≫ (λ_ Y).hom) := by
  rw [← associator_hom_whiskerLeft_retract, Iso.inv_hom_id_assoc]

end TensorCat
