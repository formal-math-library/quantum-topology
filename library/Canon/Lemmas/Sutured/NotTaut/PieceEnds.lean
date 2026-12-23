/-
The ends of a piece at the circles that bound it.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Closure

/-!
# The ends of a piece

A piece is an open set of a surface that is bounded by circles of two families.  It has one end at
a circle in its closure, and two when the circle is inside the closure, that is, when the piece is
on both sides.  The Euler characteristic of a piece and the number of its ends add to that of the
piece capped by discs.

## Main definitions

* `Sutured.pieceEnds`: the number of the ends.
-/

open Set

noncomputable section

namespace Sutured

variable {S : Type*} [TopologicalSpace S]

open scoped Classical in
/-- The number of the ends of `P` at the circle `W`. -/
def circleEnds (P W : Set S) : ℤ :=
  (if W ⊆ closure P then 1 else 0) + if W ⊆ interior (closure P) then 1 else 0

/-- The number of the ends of the piece `P` at the circles `Pl` of the first family and the
circles `Pu` of the second. -/
def pieceEnds {n : ℕ} (a b : Fin n → Circle → S) (Pl Pu : Finset (Fin n)) (P : Set S) : ℤ :=
  ∑ i ∈ Pl, circleEnds P (range (a i)) + ∑ j ∈ Pu, circleEnds P (range (b j))

end Sutured

end
