import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The braiding on a product of braided categories

The product of two braided categories is braided componentwise.
-/

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod

namespace Canon

universe v₁ v₂ u₁ u₂

variable {C₁ : Type u₁} [Category.{v₁} C₁] [MonoidalCategory C₁] [BraidedCategory C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [MonoidalCategory C₂] [BraidedCategory C₂]

/-- The componentwise braiding on a product of braided categories. -/
@[implicit_reducible]
def prodBraidedCategory : BraidedCategory (C₁ × C₂) where
  braiding X Y := (β_ X.1 Y.1).prod (β_ X.2 Y.2)
  braiding_naturality_right := fun X _ _ f ↦ Prod.ext
    (BraidedCategory.braiding_naturality_right X.1 f.1)
    (BraidedCategory.braiding_naturality_right X.2 f.2)
  braiding_naturality_left := fun f Z ↦ Prod.ext
    (BraidedCategory.braiding_naturality_left f.1 Z.1)
    (BraidedCategory.braiding_naturality_left f.2 Z.2)
  hexagon_forward X Y Z := Prod.ext (BraidedCategory.hexagon_forward X.1 Y.1 Z.1)
    (BraidedCategory.hexagon_forward X.2 Y.2 Z.2)
  hexagon_reverse X Y Z := Prod.ext (BraidedCategory.hexagon_reverse X.1 Y.1 Z.1)
    (BraidedCategory.hexagon_reverse X.2 Y.2 Z.2)

end Canon
