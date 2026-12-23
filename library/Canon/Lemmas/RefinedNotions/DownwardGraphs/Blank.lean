/-
The category with one object and one morphism, as a category of colours.
-/
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Blank colours

The category with one object and one morphism.  A ribbon graph coloured by it is a ribbon graph
without colours.

## Main definitions

* `RefinedNotions.Blank`: the category.
-/

open CategoryTheory MonoidalCategory

namespace RefinedNotions

/-- The only colour of a ribbon graph without colours. -/
inductive Blank : Type
  | blank

namespace Blank

instance : Unique Blank := ⟨⟨blank⟩, fun _ => rfl⟩

instance : SmallCategory Blank where
  Hom _ _ := PUnit
  id _ := ⟨⟩
  comp _ _ := ⟨⟩

instance (X Y : Blank) : Unique (X ⟶ Y) := ⟨⟨PUnit.unit⟩, fun _ => rfl⟩

instance : MonoidalCategory Blank where
  tensorObj _ _ := blank
  tensorUnit := blank
  whiskerLeft _ _ _ _ := default
  whiskerRight _ _ := default
  tensorHom _ _ := default
  associator _ _ _ := ⟨default, default, rfl, rfl⟩
  leftUnitor _ := ⟨default, default, rfl, rfl⟩
  rightUnitor _ := ⟨default, default, rfl, rfl⟩

instance (X Y : Blank) : ExactPairing X Y where
  coevaluation' := default
  evaluation' := default

instance : RightRigidCategory Blank where
  rightDual X := ⟨X⟩

/-- All morphisms are equal as arrows. -/
instance : Subsingleton (Arrow Blank) where
  allEq f g := by
    obtain ⟨X, Y, f⟩ := f
    obtain ⟨X', Y', g⟩ := g
    cases X; cases Y; cases X'; cases Y'
    rfl

end Blank

end RefinedNotions
