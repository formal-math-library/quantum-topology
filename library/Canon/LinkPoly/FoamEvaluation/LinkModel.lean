/-
The graphs that occur as links of the points of a foam.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Set.Card

/-!
# Links of points of a foam

The three local models of a foam, a plane, three half planes along a line and the cone over the
one-skeleton of a tetrahedron, are cones over a circle, over a theta graph and over the complete
graph on four points.  In a triangulated foam these cones are seen in the link of a vertex, a
graph that is a subdivision of one of the three.  At a point of the boundary the link is a path or
a subdivided letter `Y`.

## Main definitions

* `GlFoam.IsInteriorLink`: a subdivided circle, theta graph or complete graph on four points.
* `GlFoam.IsBoundaryLink`: a path with two or more points, or a subdivided letter `Y`.
-/

namespace GlFoam

variable {V : Type}

/-- The points of a graph at which three edges meet. -/
def branchPoints (G : SimpleGraph V) : Set V :=
  {w | (G.neighborSet w).ncard = 3}

/-- The graph is the link of an interior point of a foam, that is, a subdivision of the circle, of
the theta graph or of the complete graph on four points: it is connected, two or three edges meet
at every point, no edge disconnects it, it has none, two or four branch points, and any two branch
points are joined by a path through no further branch point.  The three cases are those of a
regular point, of a binding point and of a singular point.

See more: robert-wagner-closed-formula-evaluation p.20
Convention: the local models are read off the link of a vertex in a triangulation. -/
def IsInteriorLink (G : SimpleGraph V) : Prop :=
  G.Connected ∧ (∀ w, (G.neighborSet w).ncard = 2 ∨ (G.neighborSet w).ncard = 3) ∧
    (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) ∧
    ((branchPoints G).ncard = 0 ∨ (branchPoints G).ncard = 2 ∨ (branchPoints G).ncard = 4) ∧
    ∀ u ∈ branchPoints G, ∀ w ∈ branchPoints G, u ≠ w →
      ∃ p : G.Walk u w, ∀ x ∈ p.support, x ∈ branchPoints G → x = u ∨ x = w

/-- The graph is the link of a boundary point of a foam: a tree with at least two points, at most
three edges at every point and at most one branch point, that is, a path, or a subdivided letter
`Y`.  The first case is that of a boundary point inside an edge of the boundary web, the second
that of a vertex of the web.  This is the local model at one point of the boundary only: the foam
with boundary two webs, with its collars, is `GlFoam.FoamBetween`.

See more: robert-wagner-closed-formula-evaluation p.39
Convention: a foam is a product near its boundary, read off the link of a vertex there; there it is a subdivided interval or tripod, so that a single point is left out, which is never the link of a vertex of a triangle. -/
def IsBoundaryLink (G : SimpleGraph V) : Prop :=
  G.IsTree ∧ 2 ≤ Nat.card V ∧ (∀ w, (G.neighborSet w).ncard ≤ 3) ∧
    (branchPoints G).ncard ≤ 1

end GlFoam
