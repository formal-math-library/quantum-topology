import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# Values of composite maps of simplicial sets

The value of a composite at a simplex is the value of the second map at that of the first.  In the
general statement for functors to types (`CategoryTheory.NatTrans.comp_app_apply`) the types of the
simplices are hidden under an identity function; here they are the simplices themselves.

## Main results

* `SSet.comp_app_apply`.
-/

universe u

open CategoryTheory

namespace SSet

/-- A composite takes a simplex where its second map takes the value of the first. -/
theorem comp_app_apply {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) {n : SimplexCategoryᵒᵖ}
    (x : X.obj n) : (f ≫ g).app n x = g.app n (f.app n x) :=
  rfl

end SSet
