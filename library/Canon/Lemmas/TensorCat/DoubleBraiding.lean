import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The double braiding of a tensor product

In a braided monoidal category the double braiding of a tensor product with an object `Y` is made of
those of its factors, conjugated by the braidings of the other factor.

## Main results

* `TensorCat.doubleBraiding_tensor_left`, `TensorCat.doubleBraiding_tensor_right`: the two sides.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The double braiding of a tensor product `A ⊗ B` with `Y`. -/
theorem doubleBraiding_tensor_left (A B Y : C) :
    (β_ (A ⊗ B) Y).hom ≫ (β_ Y (A ⊗ B)).hom =
      𝟙 _ ⊗≫ A ◁ (β_ B Y).hom ⊗≫ ((β_ A Y).hom ≫ (β_ Y A).hom) ▷ B ⊗≫ A ◁ (β_ Y B).hom ⊗≫ 𝟙 _ := by
  rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
  monoidal

/-- The double braiding of `V` with a tensor product `A ⊗ B`. -/
theorem doubleBraiding_tensor_right (V A B : C) :
    (β_ V (A ⊗ B)).hom ≫ (β_ (A ⊗ B) V).hom =
      𝟙 _ ⊗≫ (β_ V A).hom ▷ B ⊗≫ A ◁ ((β_ V B).hom ≫ (β_ B V).hom) ⊗≫ (β_ A V).hom ▷ B ⊗≫ 𝟙 _ := by
  rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
  monoidal

end TensorCat
