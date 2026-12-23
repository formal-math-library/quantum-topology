import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Knot.Families.RationalTangle

/-!
# Two-bridge and double twist links, twist knots

A two-bridge knot or link is drawn by the denominator closure of a rational tangle. Those with two
twist regions are the double twist knots and links; among them are the twist knots, with a clasp of
two crossings.
-/

noncomputable section

namespace Canon

open UnorientedVirtualTangleDiagram (rationalTangle denominatorClosure)

/-- The double twist diagram `J(k, l)`: a vertical band of `|k|` crossings and a horizontal band
of `|l|`, closed by the denominator closure. For positive entries both bands are right-handed.

-/
def doubleTwistDiagram (k l : ℤ) : UnorientedDiagram :=
  denominatorClosure (rationalTangle [0, k, -l])

namespace Link

/-- A two-bridge knot or link: one that has as a diagram the denominator closure of a rational
tangle.

-/
def IsTwoBridge (L : Link) : Prop :=
  ∃ l : List ℤ, (denominatorClosure (rationalTangle l)).Represents L

/-- A double twist knot or link of type `J(k, l)`: one that has the double twist diagram. It has
two components when `k` and `l` are both odd and is a knot otherwise.

-/
def IsDoubleTwist (k l : ℤ) (L : Link) : Prop := (doubleTwistDiagram k l).Represents L

end Link

namespace Knot

/-- A twist knot: a double twist knot in which one of the two regions is a clasp of two crossings.

-/
def IsTwistKnot (K : Knot) : Prop :=
  ∃ n : ℤ, K.1.IsDoubleTwist 2 n ∨ K.1.IsDoubleTwist (-2) n

/-- The knot `5₂`, in either of its mirror images.

-/
def IsFiveTwo (K : Knot) : Prop :=
  K.1.IsDoubleTwist 2 (-3) ∨ K.1.IsDoubleTwist (-2) 3

/-- The stevedore knot `6₁`, in either of its mirror images.

-/
def IsSixOne (K : Knot) : Prop :=
  K.1.IsDoubleTwist 2 (-4) ∨ K.1.IsDoubleTwist (-2) 4

end Knot

end Canon

end
