import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Middle interchange and braidings

The middle interchange of four objects carries the product of two braidings to the braiding of the
products when the two crossed factors centralise each other.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]

/-- If `X` centralises `Y'`, the middle interchange of `X`, `Y` and `X'`, `Y'` carries the product
of the braidings to the braiding of the products. -/
theorem tensorμ_comp_braiding (X Y X' Y' : D)
    (h : (β_ X Y').hom ≫ (β_ Y' X).hom = 𝟙 _) :
    tensorμ X Y X' Y' ≫ ((β_ X X').hom ⊗ₘ (β_ Y Y').hom) =
      (β_ (X ⊗ Y) (X' ⊗ Y')).hom ≫ tensorμ X' Y' X Y := by
  symm
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (β_ Y X').hom ▷ Y' ⊗≫ (β_ X X').hom ▷ (Y ⊗ Y') ⊗≫
        (X' ⊗ X) ◁ (β_ Y Y').hom ⊗≫ X' ◁ ((β_ X Y').hom ≫ (β_ Y' X).hom) ▷ Y ⊗≫ 𝟙 _ := by
      simp only [tensorμ, BraidedCategory.braiding_tensor_left_hom,
        BraidedCategory.braiding_tensor_right_hom]
      monoidal
    _ = _ := by
      rw [h, tensorμ, tensorHom_def]; monoidal

end Canon
