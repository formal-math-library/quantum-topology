/-
The braiding of two one-letter words in the category of framed tangles is the class of the
elementary framed crossing, and its inverse is the class of the crossing of the other sign.
-/
import Canon.Lemmas.Tangle.ColouredBraidColours

/-!
# The crossing as a braiding

The braiding of the category of framed tangles `TangleB.FT` is given, for two words, by bundles of
strands.  On two one-letter words it is the class of one framed crossing,
`FramedTangleB.crossing true`, and the inverse braiding is the class of
`FramedTangleB.crossing false`.  Habiro reads a tangle from its top line to its bottom line, so his
category is the opposite one; there the same two statements hold.

## Main results

* `FramedTangleB.crossing_true_isMember_braiding`, `FramedTangleB.crossing_false_isMember_braiding`:
  the crossings are members of the braiding and of its inverse.
* `FramedTangleB.crossing_true_isMember_braiding_op`,
  `FramedTangleB.crossing_false_isMember_braiding_op`: the same for tangles read downwards.
-/

open CategoryTheory MonoidalCategory

namespace FramedTangleB

open TangleB TangleB.FT

/-- The framed crossing in which the strand from the lower left is in front is a member of the
braiding of the two one-letter words of its strands. -/
theorem crossing_true_isMember_braiding (s t : Bool) :
    FT.IsMember (β_ (of [s]) (of [t])).hom (crossing true (!s) (!t)) := by
  have h : (β_ (of [s]) (of [t])).hom = FramedHom.crossing true s t := braid_singleton true s t
  rw [h]
  exact FramedHom.isClassOf_mk _ _

/-- The framed crossing in which the strand from the lower left is behind is a member of the
inverse of the braiding of the two one-letter words of its strands. -/
theorem crossing_false_isMember_braiding (s t : Bool) :
    FT.IsMember (β_ (of [t]) (of [s])).inv (crossing false (!s) (!t)) := by
  have h : (β_ (of [t]) (of [s])).inv = FramedHom.crossing false s t := braid_singleton false s t
  rw [h]
  exact FramedHom.isClassOf_mk _ _

/-- In the category of framed tangles read from the top line to the bottom line, the framed
crossing in which the strand from the lower left is in front is a member of the braiding of the
two one-letter words of its strands. -/
theorem crossing_true_isMember_braiding_op (s t : Bool) :
    FT.IsMember (β_ (Opposite.op (of [t])) (Opposite.op (of [s]))).hom.unop
      (crossing true (!s) (!t)) :=
  crossing_true_isMember_braiding s t

/-- In the category of framed tangles read from the top line to the bottom line, the framed
crossing in which the strand from the lower left is behind is a member of the inverse of the
braiding of the two one-letter words of its strands. -/
theorem crossing_false_isMember_braiding_op (s t : Bool) :
    FT.IsMember (β_ (Opposite.op (of [s])) (Opposite.op (of [t]))).inv.unop
      (crossing false (!s) (!t)) :=
  crossing_false_isMember_braiding s t

end FramedTangleB
