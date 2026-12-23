/-
The component subcategories cut out by the zero endomorphism of the unit object.
-/
import Canon.TensorCat.Component
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Components cut out by the zero endomorphism

In a monoidal category whose tensor product is additive, the zero endomorphism of the unit
object is the idempotent of the zero summand, and the component subcategories it cuts out hold
zero objects only.

* `TensorCat.isZero_of_componentSubcategory_zero_left`,
  `TensorCat.isZero_of_componentSubcategory_zero_right`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- An object of a component subcategory cut out by the zero endomorphism on the left is a
zero object. -/
theorem isZero_of_componentSubcategory_zero_left {q : 𝟙_ C ⟶ 𝟙_ C} {X : C}
    (h : componentSubcategory 0 q X) : IsZero X := by
  have h1 : 𝟙 (𝟙_ C ⊗ X) = 0 := by
    rw [← h.1, MonoidalPreadditive.zero_whiskerRight]
  exact ((IsZero.iff_id_eq_zero _).2 h1).of_iso (λ_ X).symm

/-- An object of a component subcategory cut out by the zero endomorphism on the right is a
zero object. -/
theorem isZero_of_componentSubcategory_zero_right {p : 𝟙_ C ⟶ 𝟙_ C} {X : C}
    (h : componentSubcategory p 0 X) : IsZero X := by
  have h1 : 𝟙 (X ⊗ 𝟙_ C) = 0 := by
    rw [← h.2, MonoidalPreadditive.whiskerLeft_zero]
  exact ((IsZero.iff_id_eq_zero _).2 h1).of_iso (ρ_ X).symm

end TensorCat
