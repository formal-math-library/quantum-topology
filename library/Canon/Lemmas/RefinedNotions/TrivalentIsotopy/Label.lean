/-
The colours that number the vertices and the closed components of a trivalent tangle.
-/
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Colours for numbered trivalent tangles

The vertices of a signed trivalent tangle have numbers and signs, and its closed components have
numbers.  When the tangle is a ribbon graph, these are the colours of its coupons and ribbons.

## Main definition

* `RefinedNotions.TrivalentIsotopy.Label`: the category of these colours.
-/

open CategoryTheory MonoidalCategory

namespace RefinedNotions.TrivalentIsotopy

/-- The colours of the ribbons of a trivalent tangle.  The colours of the coupons are the morphisms
between them, which are multisets of numbers and signs: one number and one sign for a vertex. -/
inductive Label : Type
  /-- The colour of the edges that have ends. -/
  | edge
  /-- The colour of the closed component number `k`. -/
  | loop (k : ℕ)
  deriving DecidableEq

namespace Label

/-- The colours of coupons are multisets, and composites are sums. -/
instance category : Category Label where
  Hom _ _ := Multiset (ℕ × Bool)
  id _ := 0
  comp f g := f + g
  id_comp _ := zero_add _
  comp_id _ := add_zero _
  assoc _ _ _ := add_assoc _ _ _

/-- Any two colours of ribbons are isomorphic, by the empty multiset. -/
def iso (V W : Label) : V ≅ W :=
  ⟨(0 : Multiset (ℕ × Bool)), (0 : Multiset (ℕ × Bool)), add_zero (0 : Multiset (ℕ × Bool)),
    add_zero (0 : Multiset (ℕ × Bool))⟩

/-- The tensor product of colours of coupons is their sum. -/
instance monoidalCategory : MonoidalCategory Label where
  tensorObj _ _ := edge
  whiskerLeft _ _ _ f := f
  whiskerRight f _ := f
  tensorHom f g := show Multiset (ℕ × Bool) from
    (show Multiset (ℕ × Bool) from f) + (show Multiset (ℕ × Bool) from g)
  tensorUnit := edge
  associator _ _ _ := iso _ _
  leftUnitor _ := iso _ _
  rightUnitor _ := iso _ _
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := add_zero (0 : Multiset (ℕ × Bool))
  tensorHom_comp_tensorHom _ _ _ _ := add_add_add_comm (G := Multiset (ℕ × Bool)) _ _ _ _
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality _ _ _ :=
    (add_zero (M := Multiset (ℕ × Bool)) _).trans
      ((add_assoc (G := Multiset (ℕ × Bool)) _ _ _).trans
        (zero_add (M := Multiset (ℕ × Bool)) _).symm)
  leftUnitor_naturality _ :=
    (add_zero (M := Multiset (ℕ × Bool)) _).trans (zero_add (M := Multiset (ℕ × Bool)) _).symm
  rightUnitor_naturality _ :=
    (add_zero (M := Multiset (ℕ × Bool)) _).trans (zero_add (M := Multiset (ℕ × Bool)) _).symm
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- The dual of a colour of ribbons is `edge`. -/
instance rightRigidCategory : RightRigidCategory Label where
  rightDual _ :=
    { rightDual := edge
      exact :=
        { coevaluation' := (0 : Multiset (ℕ × Bool))
          evaluation' := (0 : Multiset (ℕ × Bool))
          coevaluation_evaluation' := show (0 : Multiset (ℕ × Bool)) + (0 + 0) = 0 + 0 from rfl
          evaluation_coevaluation' := show (0 : Multiset (ℕ × Bool)) + (0 + 0) = 0 + 0 from rfl } }

end Label

end RefinedNotions.TrivalentIsotopy
