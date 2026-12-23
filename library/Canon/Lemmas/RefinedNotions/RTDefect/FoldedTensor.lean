/-
The tensor product of a braided category as a functor of the category and its reverse.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The tensor product on a category and its reverse

A braided category `B` receives two monoidal functors of pairs with `(X, Y) ↦ X ⊗ Y`: to compare
`(X ⊗ Y) ⊗ (X' ⊗ Y')` with `(X ⊗ X') ⊗ (Y ⊗ Y')` one crosses `Y` and `X'` by the braiding or by its
inverse.  Mathlib's structure on `CategoryTheory.MonoidalCategory.tensor` takes the braiding.  The
functor `B ⊠ B^rev ⥤ B` through the Drinfeld centre, by which a surface inside one region is folded,
takes the inverse.

* `RefinedNotions.foldedTensor B`: the second one.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace RefinedNotions

variable (B : Type u) [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]

/-- The functor `(X, Y) ↦ X ⊗ Y`, as a monoidal functor from `B` and its reverse: the product of
`X ⊗ Y` and `X' ⊗ Y'` is compared with `(X ⊗ X') ⊗ (Y ⊗ Y')` by the inverse `c_{X',Y}⁻¹` of the
braiding. -/
@[simps!, implicit_reducible]
def foldedTensor : B × B ⥤ B :=
  tensor B

instance : (foldedTensor B).Monoidal :=
  @tensorMonoidal B _ _ (reverseBraiding B)

variable {B} in
/-- The braiding turns it into the tensor product in the other order, which crosses by the
braiding. -/
theorem tensorμ_reverse_comp_braiding (X Y X' Y' : B) :
    @tensorμ B _ _ (reverseBraiding B) X Y X' Y' ≫ (β_ (X ⊗ X') (Y ⊗ Y')).hom =
      ((β_ X Y).hom ⊗ₘ (β_ X' Y').hom) ≫ tensorμ Y X Y' X' := by
  change ((α_ X Y (X' ⊗ Y')).hom ≫ X ◁ (α_ Y X' Y').inv ≫ X ◁ (β_ X' Y).inv ▷ Y' ≫
      X ◁ (α_ X' Y Y').hom ≫ (α_ X X' (Y ⊗ Y')).inv) ≫ _ = _ ≫
    (α_ Y X (Y' ⊗ X')).hom ≫ Y ◁ (α_ X Y' X').inv ≫ Y ◁ (β_ X Y').hom ▷ X' ≫
      Y ◁ (α_ Y' X X').hom ≫ (α_ Y Y' (X ⊗ X')).inv
  rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom,
    BraidedCategory.braiding_tensor_right_hom]
  calc _ = 𝟙 _ ⊗≫ X ◁ ((β_ X' Y).inv ≫ (β_ X' Y).hom) ▷ Y' ⊗≫ (X ⊗ Y) ◁ (β_ X' Y').hom ⊗≫
        (β_ X Y).hom ▷ Y' ▷ X' ⊗≫ Y ◁ (β_ X Y').hom ▷ X' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((X ⊗ Y) ◁ (β_ X' Y').hom ≫ (β_ X Y).hom ▷ (Y' ⊗ X')) ⊗≫
          Y ◁ (β_ X Y').hom ▷ X' ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; monoidal
    _ = _ := by rw [← tensorHom_def']; monoidal

end RefinedNotions
