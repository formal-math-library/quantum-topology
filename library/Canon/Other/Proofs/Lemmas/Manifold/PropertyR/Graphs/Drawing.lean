import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.FaceSides.Trace
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.SphereGraph
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.LabelledMap.Basic
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.GoodLevel

/-!
# The two drawings of the arcs between a surgery sphere and a good level

The arcs in which a good level cuts the trace of a surgery sphere are drawn on the two spheres,
with the meridian discs of radius one half as fat vertices. The ends of the arcs are the pairs of
a mark and a point of the knot on the level, both numbered in circle order, so the two drawings are
labelled graphs with the same edges, each giving the signs of the other.

## Main definitions

* `Canon.PropertyR.SurgerySphere.GoodLevel.Drawing`
* `Canon.PropertyR.SurgerySphere.GoodLevel.Drawing.markMap`,
  `Canon.PropertyR.SurgerySphere.GoodLevel.Drawing.pointMap`: the labelled graphs.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff Real

attribute [local instance] finrank_real_complex_fact'

namespace Canon.PropertyR

/-- Angles numbering the points of a finite set of the circle in circle order: each point starts
an open arc free of the set and ending at the next, and these arcs fill the rest of the circle. -/
structure CircleGaps (Z : Finset Circle) (start stop : ZMod Z.card → ℝ) : Prop where
  bijOn : BijOn (fun i => Circle.exp (start i)) univ Z
  exp_stop : ∀ i, Circle.exp (stop i) = Circle.exp (start (i + 1))
  start_lt : ∀ i, start i < stop i ∧ stop i ≤ start i + 2 * π
  free : ∀ i, ∀ s ∈ Ioo (start i) (stop i), Circle.exp s ∉ Z
  disjoint : Pairwise fun i k =>
    Disjoint (Circle.exp '' Ioo (start i) (stop i)) (Circle.exp '' Ioo (start k) (stop k))
  cover : ∀ u, u ∉ Z → ∃ i, u ∈ Circle.exp '' Ioo (start i) (stop i)

namespace SurgerySphere.GoodLevel

variable {K : Knot} {S : SurgerySphere K} (L : S.GoodLevel)

/-- The points of the surgery sphere on the good level and off the new core. -/
def markZeros : Set Sphere2 :=
  {y | ∃ x ∈ S.planar, L.side x = 0 ∧ S.map x = S.collar (y, 0)}

/-- The points of the good level on the trace of the surgery sphere. -/
def pointZeros : Set Sphere2 := {y | L.collar (y, 0) ∈ S.planar}

/-- The two drawings of the arcs. -/
structure Drawing where
  /-- The angle of a mark. -/
  markAngle : ZMod S.marks.card → ℝ
  /-- The angle at which the gap after a mark ends. -/
  markStop : ZMod S.marks.card → ℝ
  marks_gaps : CircleGaps S.marks markAngle markStop
  /-- The angle of a point of the knot on the level. -/
  pointAngle : ZMod L.points.card → ℝ
  /-- The angle at which the gap after a point ends. -/
  pointStop : ZMod L.points.card → ℝ
  points_gaps : CircleGaps L.points pointAngle pointStop
  /-- Whether the labels run anticlockwise round a mark on the surgery sphere. -/
  markSide : ZMod S.marks.card → Bool
  /-- Whether the labels run anticlockwise round a point on the level. -/
  pointSide : ZMod L.points.card → Bool
  markSide_eq_iff : ∀ i k, markSide i = markSide k ↔
    S.markSign (Circle.exp (markAngle i)) = S.markSign (Circle.exp (markAngle k))
  pointSide_eq_iff : ∀ j l, pointSide j = pointSide l ↔
    (0 < deriv (fun t => L.side (S.tube (Circle.exp (pointAngle j) * Circle.exp t, 0))) 0 ↔
      0 < deriv (fun t => L.side (S.tube (Circle.exp (pointAngle l) * Circle.exp t, 0))) 0)
  /-- The drawing on the surgery sphere. -/
  markDraw : SphereGraph (ZMod S.marks.card) (GraphDart (ZMod S.marks.card) L.points.card)
  /-- The drawing on the level. -/
  pointDraw : SphereGraph (ZMod L.points.card) (GraphDart (ZMod L.points.card) S.marks.card)
  collar_markDraw : ∀ i, ∀ w ∈ ball (0 : ℂ) 2,
    S.collar (markDraw.chart i (mirror (markSide i) w), 0) =
      S.newTube (Circle.exp (markAngle i), w / 2)
  collar_pointDraw : ∀ j, ∀ w ∈ ball (0 : ℂ) 2,
    L.collar (pointDraw.chart j (mirror (pointSide j) w), 0) =
      S.tube (Circle.exp (pointAngle j), w / 2)
  base_markDraw : ∀ d, markDraw.base d = d.1
  base_pointDraw : ∀ d, pointDraw.base d = d.1
  point_markDraw : ∀ d,
    markDraw.point d = mirror (markSide d.1) (Circle.exp (pointAngle d.2) : ℂ)
  point_pointDraw : ∀ d,
    pointDraw.point d = mirror (pointSide d.1) (Circle.exp (markAngle d.2) : ℂ)
  rotation_markDraw : ∀ d,
    markDraw.rotation d = (d.1, if markSide d.1 then d.2 + 1 else d.2 - 1)
  rotation_pointDraw : ∀ d,
    pointDraw.rotation d = (d.1, if pointSide d.1 then d.2 + 1 else d.2 - 1)
  flip_swap : ∀ d, pointDraw.flip d = (markDraw.flip d.swap).swap
  parity : ∀ d, (markSide d.1 == pointSide d.2) ≠
    (markSide (markDraw.flip d).1 == pointSide (markDraw.flip d).2)
  arc_mem_planar : ∀ d, ∀ t ∈ Icc (0 : ℝ) 1, L.collar (pointDraw.arc d t, 0) ∈ S.planar
  map_arc : ∀ d, ∀ t ∈ Icc (0 : ℝ) 1,
    S.map (L.collar (pointDraw.arc d t, 0)) = S.collar (markDraw.arc d.swap t, 0)
  /-- Off the carrier the intersection runs in circles, which stay away from it. -/
  isClosed_markCircles : IsClosed (L.markZeros \ markDraw.carrier)
  isClosed_pointCircles : IsClosed (L.pointZeros \ pointDraw.carrier)

namespace Drawing

variable {L} (D : L.Drawing)

/-- The point of the new core at a vertex of the surgery sphere. -/
def mark (i : ZMod S.marks.card) : Circle := Circle.exp (D.markAngle i)

/-- The point of the knot at a vertex of the level. -/
def knotPoint (j : ZMod L.points.card) : Circle := Circle.exp (D.pointAngle j)

theorem mark_mem (i : ZMod S.marks.card) : D.mark i ∈ S.marks :=
    D.marks_gaps.bijOn.mapsTo (mem_univ i)

theorem knotPoint_mem (j : ZMod L.points.card) : D.knotPoint j ∈ L.points :=
  D.points_gaps.bijOn.mapsTo (mem_univ j)

/-- The labelled graph on the surgery sphere. -/
def markMap : LabelledGraph (ZMod S.marks.card) L.points.card where
  edge := D.markDraw.flip
  edge_edge := D.markDraw.flip_flip
  edge_ne := D.markDraw.flip_ne
  sign := D.markSide
  parity := D.pointSide
  parity_rule := D.parity

/-- The labelled graph on the level: the same edges, signs and parities exchanged. -/
def pointMap : LabelledGraph (ZMod L.points.card) S.marks.card where
  edge := D.pointDraw.flip
  edge_edge := D.pointDraw.flip_flip
  edge_ne := D.pointDraw.flip_ne
  sign := D.pointSide
  parity := D.markSide
  parity_rule d := by
    have h := D.parity d.swap
    rw [D.flip_swap, Prod.fst_swap, Prod.snd_swap]
    simp only [Prod.fst_swap, Prod.snd_swap] at h
    exact fun e => h (by rwa [Bool.beq_comm, Bool.beq_comm (a := D.pointSide _)] at e)

@[simp] theorem markMap_edge (d) : D.markMap.edge d = D.markDraw.flip d := rfl

@[simp] theorem pointMap_edge (d) : D.pointMap.edge d = D.pointDraw.flip d := rfl

@[simp] theorem markMap_sign (i) : D.markMap.sign i = D.markSide i := rfl

@[simp] theorem pointMap_sign (j) : D.pointMap.sign j = D.pointSide j := rfl

theorem before_rotation_markDraw (d) :
    D.markMap.before (D.markDraw.rotation d) = D.markMap.after d := by
  rw [D.rotation_markDraw]
  cases h : D.markSide d.1 <;> simp [LabelledGraph.before, LabelledGraph.after, h]

theorem before_rotation_pointDraw (d) :
    D.pointMap.before (D.pointDraw.rotation d) = D.pointMap.after d := by
  rw [D.rotation_pointDraw]
  cases h : D.pointSide d.1 <;> simp [LabelledGraph.before, LabelledGraph.after, h]

end Drawing

end SurgerySphere.GoodLevel

end Canon.PropertyR

end
