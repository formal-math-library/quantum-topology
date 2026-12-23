import Canon.Lemmas.Links3.Proofs.Tangle.SlicedTangle
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.SmoothedValue
import Canon.Published3.Tangle.CrossingSmoothing

/-!
# The smoothings of a crossing, slice by slice

The proofs about the state sum draw a smoothing of a crossing by two cups below its four ends.  The
ends of a crossing of a code have their numbers in counterclockwise order, so from left to right
they have the numbers `0`, `3`, `2` and `1`.  The two cups are the official smoothing of a crossing.

## Main results

* `Published3.Links.SmoothingWord.map_smoothingWord`: the two cups of a smoothing.
-/

namespace Published3.Links.SmoothingWord

open Canon.SlicedTangle (NoCoupon)

/-- The cups of a smoothing are those of the official smoothing with the same left ends. -/
theorem map_smoothingWord {κ : Type} (b : Bool) (u : Fin 4 → TangleEnd κ) :
    (Canon.LinkDiagram.smoothingWord b u).map simpleEquiv =
      (SlicedTangle.crossingSmoothing b (u 0) (if b then u 2 else u 3) :
        SlicedTangle (fun k : CouponName (NoCoupon κ) => k.1) (fun k => k.2.1) [] _).1 := by
  cases b <;> rfl

end Published3.Links.SmoothingWord
