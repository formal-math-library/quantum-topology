/-
The knots that the proofs build from one-bridge braids are one-bridge braid knots.
-/
import Canon.Lemmas.Links5.Proofs.OneBridge.Knot
import Canon.Published5.OneBridgeBraid

/-!
# One-bridge braid knots, as defined and as used in the proofs

`Published5.IsOneBridgeBraidKnot w b t` defines the knots of one-bridge braids by their winding
number `w`, bridge width `b` and twist number `t`. The proofs use explicit smooth knots
`FloerLinks.Greene.SolidTorusBraid.braidKnot`, with other parameters: such a knot goes `w` times
around the solid torus along a line on the boundary, of slope just below `a / n`, and closes up
through the bridge. The number of passes that end on the far side of the bridge gives the bridge
width, and the number of whole turns about the meridian gives the twist number.

## Main result

* `Links5.isOneBridgeBraidKnot_braidKnot`
-/

open FloerLinks.Greene.SolidTorusBraid

namespace Links5

/-- **The knots of the proofs are one-bridge braid knots.** -/
theorem isOneBridgeBraidKnot_braidKnot {w n : ℕ} (hw : 0 < w) (hn : 0 < n) (a : ℤ) :
    Published5.IsOneBridgeBraidKnot w (w - 1 - outerCrossings w a n) (-longitudeTurns w a n - 1)
      (braidKnot hw hn a) :=
  isBraidClosureThrough_braidKnot hw hn a

end Links5
