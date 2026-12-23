import Canon.Other.Proofs.Lemmas.Knot.Tangle.PieceCrossings
import Canon.Published3.Tangle.Writhe

/-!
# Signs of the crossings of sliced diagrams

`Canon.SlicedTangle.crossingUnit` is the sign of a crossing of a sliced diagram whose strand from
the lower left is `a` and whose strand from the lower right is `b`.  It is the sign
`Published3.ElementaryTangle.sign` of the elementary tangle with this crossing.

## Main result

* `Published3.Links.crossingUnit_eq_sign`: the two signs agree.
-/

universe u v

open Diagram.Layered

namespace Published3.Links

/-- The sign of a crossing of a sliced diagram is the sign of its elementary tangle, for all colours
and directions of the two strands and whichever of them passes over. -/
theorem crossingUnit_eq_sign {κ : Type u} {K : Type v} (a b : Canon.TangleEnd κ) (o : Bool) :
    Canon.SlicedTangle.crossingUnit a b o =
      ElementaryTangle.sign (Piece.cross a b o : ElementaryTangle κ K) := by
  obtain ⟨i, s⟩ := a
  obtain ⟨j, t⟩ := b
  cases o <;> cases s <;> cases t <;> rfl

end Published3.Links
