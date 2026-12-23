/-
Coloured link diagrams drawn with straight segments.
-/
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Link diagrams drawn with segments

An oriented coloured link diagram is drawn with directed straight segments.  Every crossing is a
crossing of two segments, and the quadrilateral of their four ends contains nothing else of the
diagram, so that the resolutions of the crossing can be drawn inside it.

## Main definitions

* `GlFoam.DrawnDiagram`: such a diagram.
* `GlFoam.DrawnDiagram.IsPositive`: the sign of a crossing.
-/

namespace GlFoam

/-- The determinant of two plane vectors: positive when the second points to the left of the
first. -/
def det2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- An oriented link diagram with coloured components, drawn in the plane with `numEdges`
directed segments, the colour of a component being a positive integer `k`, which stands for the
exterior power `Λ^k` of the vector representation.  At each end point one segment arrives and one
leaves, of one colour.  Each of the `numCrossings` crossings is given by its over segment and its
under segment, which cross inside both; no segment takes part in two crossings, and two segments
that do not form a crossing meet at most in a common end point.  The quadrilateral spanned by the
four ends of a crossing meets the other segments, and the other such quadrilaterals, at most in
common end points.  A link diagram may be empty.

See more: khovanov-rozansky-matrix-factorizations-i p.104
See more: cdm-vassiliev-book p.21
Convention: diagrams are piecewise linear, with a quadrilateral of its own at each crossing, as any diagram with finitely many transversal double points can be drawn; a diagram is taken as drawn, with the blackboard framing; colours are any positive integers, bounds being separate conditions. -/
structure DrawnDiagram where
  /-- The number of segments. -/
  numEdges : ℕ
  /-- The point at which a segment starts. -/
  tail : Fin numEdges → ℝ × ℝ
  /-- The point at which a segment ends. -/
  head : Fin numEdges → ℝ × ℝ
  /-- The colour of a segment. -/
  colour : Fin numEdges → ℕ
  /-- Colours are positive. -/
  colour_pos : ∀ e, 0 < colour e
  /-- A segment is not a point. -/
  tail_ne_head : ∀ e, tail e ≠ head e
  /-- Each segment is followed by one segment. -/
  existsUnique_next : ∀ e, ∃! e', tail e' = head e
  /-- Each segment is preceded by one segment. -/
  existsUnique_prev : ∀ e, ∃! e', head e' = tail e
  /-- A component has one colour. -/
  colour_next : ∀ e e', tail e' = head e → colour e' = colour e
  /-- The number of crossings. -/
  numCrossings : ℕ
  /-- The segment that passes over at a crossing. -/
  overEdge : Fin numCrossings → Fin numEdges
  /-- The segment that passes under at a crossing. -/
  underEdge : Fin numCrossings → Fin numEdges
  /-- A segment takes part in one crossing at most. -/
  crossing_injective : Function.Injective (Sum.elim overEdge underEdge)
  /-- The two segments of a crossing cross transversally, inside both. -/
  crosses : ∀ c, det2 (head (overEdge c) - tail (overEdge c))
      (head (underEdge c) - tail (underEdge c)) ≠ 0 ∧
    (openSegment ℝ (tail (overEdge c)) (head (overEdge c)) ∩
      openSegment ℝ (tail (underEdge c)) (head (underEdge c))).Nonempty
  /-- Two segments that do not form a crossing meet at most in a common end point. -/
  meet : ∀ e e', e ≠ e' →
    (∀ c, ¬(overEdge c = e ∧ underEdge c = e') ∧ ¬(overEdge c = e' ∧ underEdge c = e)) →
    segment ℝ (tail e) (head e) ∩ segment ℝ (tail e') (head e') ⊆
      ({tail e, head e} : Set (ℝ × ℝ)) ∩ {tail e', head e'}
  /-- The quadrilateral of a crossing meets the other segments at most in common end points. -/
  quad_edge : ∀ c e, e ≠ overEdge c → e ≠ underEdge c →
    convexHull ℝ ({tail (overEdge c), head (overEdge c), tail (underEdge c),
        head (underEdge c)} : Set (ℝ × ℝ)) ∩ segment ℝ (tail e) (head e) ⊆
      ({tail (overEdge c), head (overEdge c), tail (underEdge c), head (underEdge c)} :
        Set (ℝ × ℝ)) ∩ {tail e, head e}
  /-- Two quadrilaterals meet at most in common end points. -/
  quad_quad : ∀ c c', c ≠ c' →
    convexHull ℝ ({tail (overEdge c), head (overEdge c), tail (underEdge c),
        head (underEdge c)} : Set (ℝ × ℝ)) ∩
      convexHull ℝ ({tail (overEdge c'), head (overEdge c'), tail (underEdge c'),
        head (underEdge c')} : Set (ℝ × ℝ)) ⊆
      ({tail (overEdge c), head (overEdge c), tail (underEdge c), head (underEdge c)} :
        Set (ℝ × ℝ)) ∩
        {tail (overEdge c'), head (overEdge c'), tail (underEdge c'), head (underEdge c')}

namespace DrawnDiagram

variable (D : DrawnDiagram)

/-- The crossing is positive: with both strands pointing up, the one that runs from the lower
left to the upper right passes over, that is, the under strand crosses the over strand from its
right to its left.

See more: cdm-vassiliev-book p.22
Convention: the plane has its standard orientation and a crossing is positive when the directions of its over and under branches form a positive basis, the local writhe being then +1; the branches are the two segments, each directed from tail to head. -/
def IsPositive (c : Fin D.numCrossings) : Prop :=
  0 < det2 (D.head (D.overEdge c) - D.tail (D.overEdge c))
    (D.head (D.underEdge c) - D.tail (D.underEdge c))

/-- The segment takes part in no crossing. -/
def IsPlain (e : Fin D.numEdges) : Prop :=
  ∀ c, D.overEdge c ≠ e ∧ D.underEdge c ≠ e

/-- All components carry the colour one: the diagram is that of a link coloured by the vector
representation. -/
def IsUncoloured : Prop :=
  ∀ e, D.colour e = 1

end DrawnDiagram

end GlFoam
