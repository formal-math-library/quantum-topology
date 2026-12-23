import Canon.Other.Proofs.Knot.Tangle.SlicedMove

/-!
# Words for braidings

The words that carry one bundle of strands across another and that give a bundle a full twist.
-/

namespace Canon

universe u v

namespace SlicedTangle

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The word that carries the bundle `s` from the left of the bundle `t` to its right, on top of
it when `o` holds and under it otherwise. -/
def braidWord (o : Bool) : List (TangleEnd κ) → List (TangleEnd κ) → List (Slice κ Coupon)
  | [], _ => []
  | a :: s, t => (braidWord o s t).map (Slice.whisker · [a] []) ++
      (passRight a o t).map (Slice.whisker · [] s)

/-- The positive full twist of a bundle `s` of parallel strands, drawn as one loop of the whole
bundle to its right: create `s` and its dual on the right, pass `s` under the dual, close up on
the left. For one strand it is a curl of writhe `+1`. -/
def twistWord (s : List (TangleEnd κ)) : List (Slice κ Coupon) :=
  (cupsWord s).map (Slice.whisker · s []) ++
    ((braidWord false s (dualEnds s)).map (Slice.whisker · s []) ++
      (capsWord s).map (Slice.whisker · [] s))

end SlicedTangle

end Canon
