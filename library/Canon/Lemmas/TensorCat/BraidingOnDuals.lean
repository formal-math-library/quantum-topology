/-
Two braidings that agree on some objects agree on their duals and tensor products.
-/
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Braidings on duals and tensor products

If two braidings of a monoidal category agree on `X` and `Y`, they agree on the dual of `X` and
`Y`, and on `Y` and the dual of `X`.  If they agree on `X` and `Z` and on `Y` and `Z`, they agree on
`X ⊗ Y` and `Z`.  So a braiding is known from its values at objects that generate the category.

## Main results

* `CategoryTheory.BraidedCategory.braiding_rightDual_eq`,
  `CategoryTheory.BraidedCategory.braiding_rightDual_eq'`: the duals.
* `CategoryTheory.BraidedCategory.braiding_tensor_eq`,
  `CategoryTheory.BraidedCategory.braiding_tensor_eq'`: the tensor products.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory.BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {b b' : BraidedCategory C}
  {X X' Y Z : C}

/-- Two braidings that agree on `X` and `Y` agree on the dual of `X` and `Y`. -/
theorem braiding_rightDual_eq [ExactPairing X X'] (h : b.braiding X Y = b'.braiding X Y) :
    b.braiding X' Y = b'.braiding X' Y := by
  -- the mate of the value at the dual is read from the hexagon and the coevaluation
  have key (c : BraidedCategory C) : tensorLeftHomEquiv Y X X' (Y ⊗ X') (c.braiding X' Y).hom =
      (ρ_ Y).inv ≫ Y ◁ η_ X X' ≫ (α_ Y X X').inv ≫ (c.braiding X Y).inv ▷ X' ≫
        (α_ X Y X').hom := by
    have h1 := c.hexagon_reverse X X' Y
    have h2 := c.braiding_naturality_left (η_ X X') Y
    have h3 : X ◁ (c.braiding X' Y).hom = (α_ X X' Y).inv ≫ (c.braiding (X ⊗ X') Y).hom ≫
        (α_ Y X X').inv ≫ (c.braiding X Y).inv ▷ X' ≫ (α_ X Y X').hom := by
      rw [reassoc_of% h1]
      simp
    change (λ_ Y).inv ≫ η_ X X' ▷ Y ≫ (α_ X X' Y).hom ≫ X ◁ (c.braiding X' Y).hom = _
    rw [h3, Iso.hom_inv_id_assoc, reassoc_of% h2, braiding_tensorUnit_left]
    simp
  refine Iso.ext ((tensorLeftHomEquiv Y X X' (Y ⊗ X')).injective ?_)
  rw [key b, key b', h]

/-- Two braidings that agree on `Y` and `X` agree on `Y` and the dual of `X`. -/
theorem braiding_rightDual_eq' [ExactPairing X X'] (h : b.braiding Y X = b'.braiding Y X) :
    b.braiding Y X' = b'.braiding Y X' :=
  congrArg Iso.symm (braiding_rightDual_eq (b := @reverseBraiding C _ _ b)
    (b' := @reverseBraiding C _ _ b') (X := X) (congrArg Iso.symm h))

/-- Two braidings that agree on `X` and `Z` and on `Y` and `Z` agree on `X ⊗ Y` and `Z`. -/
theorem braiding_tensor_eq (h : b.braiding X Z = b'.braiding X Z)
    (h' : b.braiding Y Z = b'.braiding Y Z) : b.braiding (X ⊗ Y) Z = b'.braiding (X ⊗ Y) Z := by
  refine Iso.ext ?_
  rw [← cancel_epi (α_ X Y Z).inv, ← cancel_mono (α_ Z X Y).inv, Category.assoc, Category.assoc,
    b.hexagon_reverse, b'.hexagon_reverse, h, h']

/-- Two braidings that agree on `Z` and `X` and on `Z` and `Y` agree on `Z` and `X ⊗ Y`. -/
theorem braiding_tensor_eq' (h : b.braiding Z X = b'.braiding Z X)
    (h' : b.braiding Z Y = b'.braiding Z Y) : b.braiding Z (X ⊗ Y) = b'.braiding Z (X ⊗ Y) :=
  congrArg Iso.symm (braiding_tensor_eq (b := @reverseBraiding C _ _ b)
    (b' := @reverseBraiding C _ _ b') (congrArg Iso.symm h) (congrArg Iso.symm h'))

end CategoryTheory.BraidedCategory
