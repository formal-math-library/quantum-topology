import Canon.Other.Proofs.Lemmas.Knot.DiagramLayout.Lift
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Frame
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Realisation.Sides

/-!
# The two surfaces over the lattice of a layout

The squares of the lattice fall into regions separated by the drawn sides. A square of a box
around the drawing is cut into four triangles at its centre, and the border of the box is coned
to one point far below. At a crossing the triangles are lifted to the point above it along the
arms of the upper strand and to the point below along those of the lower one, and in each
quadrant a vertical triangle joins the two. The triangles of the regions at the white corners
make the white surface, the others the black one.

## Main definitions

* `Canon.UnorientedDiagram.Layout.SameRegion`: two squares lie in one region.
* `Canon.UnorientedDiagram.Layout.Spot`, `Canon.UnorientedDiagram.Layout.spotPoint`: the vertices
  of the surfaces in space.
* `Canon.UnorientedDiagram.Layout.whiteFace`, `Canon.UnorientedDiagram.Layout.blackFace`: the
  triangles over the region at a corner.
-/

noncomputable section

namespace Canon.UnorientedDiagram.Layout

variable {D : UnorientedDiagram} (P : D.Layout)

/-- The square of the lattice in a quadrant at a lattice point, by its lower left corner. Quadrant
`q` lies between the directions `q` and `q + 1`. -/
def squareAt (v : ℤ × ℤ) (q : Fin 4) : ℤ × ℤ :=
  v + ![(0, 0), (-1, 0), (-1, -1), (0, -1)] q

/-- The corner of a square at which it is the quadrant `q`. -/
def cornerPoint (s : ℤ × ℤ) (q : Fin 4) : ℤ × ℤ :=
  s - ![(0, 0), (-1, 0), (-1, -1), (0, -1)] q

/-- Two squares share a side that is not drawn. -/
def Beside (a b : ℤ × ℤ) : Prop :=
  ∃ v d, ¬P.IsSide v d ∧ a = squareAt v d ∧ b = squareAt v (d - 1)

/-- Two squares lie in one region. -/
def SameRegion : ℤ × ℤ → ℤ × ℤ → Prop := Relation.EqvGen P.Beside

/-- The far end of the box around the drawing. -/
def boxEnd (D : UnorientedDiagram) : ℤ := 20 * D.numCrossings + 4

/-- The squares of the box. -/
def box (D : UnorientedDiagram) : Finset (ℤ × ℤ) :=
  Finset.Ico (-4) (boxEnd D) ×ˢ Finset.Ico (-4) (boxEnd D)

/-- The vertices of the surfaces: lattice points, centres of squares, the point below and the
points above and below the crossings. -/
inductive Spot (D : UnorientedDiagram) : Type
  | point (v : ℤ × ℤ)
  | centre (s : ℤ × ℤ)
  | apex
  | over (c : Fin D.numCrossings)
  | under (c : Fin D.numCrossings)
  deriving DecidableEq

/-- The place of a vertex in space. -/
def spotPoint : Spot D → EuclideanSpace ℝ (Fin 3)
  | .point v => spacePoint (toPlane v) 0
  | .centre s => spacePoint ((s.1 : ℝ) + 1 / 2, (s.2 : ℝ) + 1 / 2) 0
  | .apex => spacePoint ((boxEnd D - 4 : ℝ) / 2, (boxEnd D - 4 : ℝ) / 2) (-boxEnd D - 4)
  | .over c => spacePoint (toPlane (P.crossingPoint c)) 1
  | .under c => spacePoint (toPlane (P.crossingPoint c)) (-1)

open Classical in
/-- The vertex over a lattice point seen from its side in the direction `d`: at a crossing the
point above it for an arm of the upper strand and the point below it for the lower one. -/
def spotAt (v : ℤ × ℤ) (d : Fin 4) : Spot D :=
  if h : ∃ c, v = P.crossingPoint c then
    if ((P.first h.choose + d + 2 : Fin 4) : ℕ) % 2 = 1 then .over h.choose else .under h.choose
  else .point v

/-- The middle vertex of a square: its centre in the box, the point below outside. -/
def hub (D : UnorientedDiagram) (s : ℤ × ℤ) : Spot D := if s ∈ box D then .centre s else .apex

/-- The triangle on the side of a square that starts at its corner `q` in the direction `q`. -/
def sideTriangle (a : (ℤ × ℤ) × Fin 4) : Finset (Spot D) :=
  {hub D a.1, P.spotAt (cornerPoint a.1 a.2) a.2, P.spotAt (cornerPoint a.1 (a.2 + 1)) (a.2 + 2)}

/-- The vertical triangle in a quadrant at a crossing. -/
def wallTriangle (k : Fin D.numCrossings × Fin 4) : Finset (Spot D) :=
  {hub D (squareAt (P.crossingPoint k.1) k.2), .over k.1, .under k.1}

/-- The sides that carry a triangle: those of the squares of the box, and for the squares
outside those on the border of the box. -/
def cells (D : UnorientedDiagram) : Finset ((ℤ × ℤ) × Fin 4) :=
  (Finset.Ico (-5) (boxEnd D + 1) ×ˢ Finset.Ico (-5) (boxEnd D + 1) ×ˢ Finset.univ).map
      (Equiv.prodAssoc _ _ _).symm.toEmbedding |>.filter fun a =>
    a.1 ∈ box D ∨ squareAt (cornerPoint a.1 a.2) (a.2 - 1) ∈ box D

open Classical in
/-- The triangles over the region of a square. -/
def regionTriangles (s : ℤ × ℤ) : Finset (Finset (Spot D)) :=
  ((cells D).filter fun a => P.SameRegion a.1 s).image P.sideTriangle ∪
    (Finset.univ.filter fun k : Fin D.numCrossings × Fin 4 =>
      P.SameRegion (squareAt (P.crossingPoint k.1) k.2) s).image P.wallTriangle

/-- The square of a quadrant at a crossing, named by the slot at which it starts anticlockwise. -/
def sectorSquare (x : Fin D.numCrossings × Fin 4) : ℤ × ℤ :=
  squareAt (P.crossingPoint x.1) (P.armDirection x)

/-- The square at a white corner: that before the slot at which the corner leaves. -/
def whiteSquare (k : Fin D.numCrossings × Bool) : ℤ × ℤ :=
  P.sectorSquare (k.1, if k.2 then 1 else 3)

/-- The square at a black corner. -/
def blackSquare (k : Fin D.numCrossings × Bool) : ℤ × ℤ :=
  P.sectorSquare (k.1, if k.2 then 2 else 0)

/-- The triangles of the face at a white corner. -/
def whiteFace (k : Fin D.numCrossings × Bool) : Finset (Finset (Spot D)) :=
  P.regionTriangles (P.whiteSquare k)

/-- The triangles of the face at a black corner. -/
def blackFace (k : Fin D.numCrossings × Bool) : Finset (Finset (Spot D)) :=
  P.regionTriangles (P.blackSquare k)

end Canon.UnorientedDiagram.Layout
