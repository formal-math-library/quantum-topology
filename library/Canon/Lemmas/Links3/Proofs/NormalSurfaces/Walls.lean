/-
The walls of the proofs about conjugacy as walls of a set.
-/
import Canon.Lemmas.NormalSurfaces.Conjugacy.WallShift
import Canon.Published3.GroupTheory.Wall

/-!
# Walls with two sides

The proofs about conjugacy in the groups of 3-manifolds give a wall by the side on which it has each
place. Its half-spaces are the places on one side and on the other.

## Main results

* `Published3.Links.Walls.cross_iff`
* `Published3.Links.Walls.beyond_eq`
-/

open NormalSurfaces.Conjugacy

namespace Published3.Links.Walls

variable {W V : Type*} (side : W → V → Bool)

/-- **Two walls cross** if and only if the walls with their half-spaces do. -/
theorem cross_iff (U U' : W) :
    WallSpace.Cross side U U' ↔ WallsCross {v | side U v = true} {v | side U' v = true} := by
  simp [WallSpace.Cross, WallsCross, Set.Nonempty]
  tauto

/-- **The places beyond a wall** are the half-space that does not contain the given place. -/
theorem beyond_eq (x : V) (U : W) :
    WallSpace.beyond side x U = farHalfSpace {v | side U v = true} x :=
  Set.ext fun _ => not_congr Bool.eq_iff_iff

end Published3.Links.Walls
