import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Crossings
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Model

/-!
# The circles of the all-`A` state drawn in the plane

For a link in standard position over its crossings the circles of the all-`A` state follow the
shadow outside the diamonds at the crossings and cut across the two corners of each diamond that
the `A`-smoothing cuts off.

## Main definitions

* `Canon.StateSurface.Crossings.stateCurves`, `Canon.StateSurface.Crossings.stateCircle`
-/

noncomputable section

open Set

namespace Canon.StateSurface

/-- The coordinates in a square of the point at distance `2` from the crossing along a slot. -/
def slotCoord : Fin 4 → ℝ × ℝ := ![(0, 2), (2, 0), (0, -2), (-2, 0)]

namespace Crossings

variable {D : LinkDiagram} {L : Link} (X : Crossings D L)

/-- The chart of the square at a crossing. -/
abbrev square (c : Fin D.numCrossings) : ℝ × ℝ → ℝ × ℝ := X.toVisits.scaledChart X.radius c

/-- The open diamonds inscribed in the squares of half side `1`. -/
def diamonds : Set (ℝ × ℝ) := ⋃ c, X.square c '' {u : ℝ × ℝ | |u.1| + |u.2| < 1}

/-- The cuts across the corners of the diamonds that the `A`-smoothing cuts off. -/
def cuts : Set (ℝ × ℝ) :=
  ⋃ c, ⋃ σ, X.square c '' (cornerArc σ ∩ {u | |u.1| + |u.2| ≤ 1})

/-- The circles of the all-`A` state, as a subset of the plane. -/
def stateCurves : Set (ℝ × ℝ) :=
  ((⋃ i, range (L.shadow i)) \ X.diamonds) ∪ X.cuts

/-- The point of a square at distance `2` from the crossing along a slot. -/
def slotPoint (x : Fin D.numCrossings × Fin 4) : ℝ × ℝ :=
  X.square x.1 (slotCoord x.2)

/-- The circle of the all-`A` state through a slot. -/
def stateCircle (x : Fin D.numCrossings × Fin 4) : Set (ℝ × ℝ) :=
  connectedComponentIn X.stateCurves (X.slotPoint x)

end Crossings

end Canon.StateSurface
