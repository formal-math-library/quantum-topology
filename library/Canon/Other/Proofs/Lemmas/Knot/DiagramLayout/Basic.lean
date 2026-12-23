import Canon.Other.Proofs.Knot.Diagram.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Int.Order.Basic
import Mathlib.Logic.Function.Iterate

/-!
# Layouts of codes and their lattice polygons

A layout places a code in the plane by columns and rows. Every slot has a column. At the row of
its birth a crossing is a horizontal piece, between its first slot and the opposite one, crossed by
a piece that dips below it between the other two; the edges rise from the crossings in their
columns and are closed in pairs by horizontal pieces at the rows of their caps. All conditions on
a layout are local and decidable.

A layout of a knot code gives a closed polygon of integer points with unit steps: it follows the
knot from slot `0` of crossing `0` and lifts the upper piece at each crossing to height `1` and the
lower one to height `-1`, by vertical steps inside straight runs. Columns and rows are spread by a
factor of four, so that there is room for these steps.

## Main definitions

* `Canon.UnorientedDiagram.Layout`, `Canon.UnorientedDiagram.Layout.IsValid`.
* `Canon.UnorientedDiagram.Layout.corner`: the corners of the polygon.
* `Canon.UnorientedDiagram.Layout.latticePolygon`: the polygon.
-/

namespace Canon.UnorientedDiagram

/-- The columns and rows that place a code in the plane. -/
structure Layout (D : UnorientedDiagram) where
  /-- The column of each slot. -/
  column : Fin D.numCrossings × Fin 4 → ℕ
  /-- The leftmost slot of each crossing. -/
  first : Fin D.numCrossings → Fin 4
  /-- The row at which each crossing is drawn. -/
  birth : Fin D.numCrossings → ℕ
  /-- The row at which the edge of each slot is closed. -/
  cap : Fin D.numCrossings × Fin 4 → ℕ

namespace Layout

variable {D : UnorientedDiagram} (P : D.Layout)

/-- The column of `z` lies strictly between those of `x` and `y`. -/
def Between (x y z : Fin D.numCrossings × Fin 4) : Prop :=
  min (P.column x) (P.column y) < P.column z ∧ P.column z < max (P.column x) (P.column y)

/-- The layout draws the code: the slots of a crossing are in clockwise order from the first one,
an edge has one row, above both its crossings, and no edge that stands in a row crosses a piece
drawn in that row. -/
structure IsValid : Prop where
  column_injective : Function.Injective P.column
  column_lt : ∀ x, P.column x < 4 * D.numCrossings
  cap_lt : ∀ x, P.cap x < 5 * D.numCrossings
  birth_lt_cap : ∀ x : Fin D.numCrossings × Fin 4, P.birth x.1 < P.cap x
  cap_edge : ∀ x, P.cap (D.edge x) = P.cap x
  column_order : ∀ c, P.column (c, P.first c) < P.column (c, P.first c + 3) ∧
    P.column (c, P.first c + 3) < P.column (c, P.first c + 2) ∧
    P.column (c, P.first c + 2) < P.column (c, P.first c + 1)
  cap_clear : ∀ x z, P.Between x (D.edge x) z → ¬(P.birth z.1 ≤ P.cap x ∧ P.cap x ≤ P.cap z)
  birth_clear : ∀ c z, z.1 ≠ c → P.Between (c, P.first c) (c, P.first c + 1) z →
    ¬(P.birth z.1 ≤ P.birth c ∧ P.birth c ≤ P.cap z)

/-- The slot by which the knot enters the `i`-th crossing after it enters at `x`. -/
def visit (x : Fin D.numCrossings × Fin 4) (i : ℕ) : Fin D.numCrossings × Fin 4 :=
  (fun y => D.edge (D.opposite y))^[i] x

/-- The integer abscissa of a slot. -/
def abscissa (x : Fin D.numCrossings × Fin 4) : ℤ := 4 * P.column x

/-- The height at which the edge of a slot is closed. -/
def top (x : Fin D.numCrossings × Fin 4) : ℤ := 4 * P.cap x

/-- The height of the bottom of the piece through a slot: the piece of the first slot is straight
at the row of the crossing and the other one dips below it. -/
def bottom (x : Fin D.numCrossings × Fin 4) : ℤ :=
  if x.2 = P.first x.1 ∨ x.2 = P.first x.1 + 2 then 4 * P.birth x.1 else 4 * P.birth x.1 - 2

/-- The four corners of the passage that enters a crossing at `x`: down, across and up, with the
last one at the cap of the edge that leads on. -/
def passageCorner (x : Fin D.numCrossings × Fin 4) : ℕ → ℤ × ℤ
  | 0 => (P.abscissa x, P.top x)
  | 1 => (P.abscissa x, P.bottom x)
  | 2 => (P.abscissa (D.opposite x), P.bottom x)
  | 3 => (P.abscissa (D.opposite x), P.top (D.opposite x))
  | _ => (P.abscissa (D.edge (D.opposite x)), P.top (D.opposite x))

/-- The point of the plane at which a crossing is drawn. -/
def crossingPoint (c : Fin D.numCrossings) : ℤ × ℤ :=
  (P.abscissa (c, P.first c + 3), 4 * P.birth c)

/-- Which of the straight pieces of the passage at `x` runs through the crossing. -/
def crossingSide (x : Fin D.numCrossings × Fin 4) : ℕ :=
  if x.2 = P.first x.1 + 3 then 0 else if x.2 = P.first x.1 + 1 then 2 else 1

/-- The unit vector along the straight piece that runs through the crossing. -/
def direction (x : Fin D.numCrossings × Fin 4) : ℤ × ℤ :=
  ((((P.passageCorner x (P.crossingSide x + 1)).1 - (P.passageCorner x (P.crossingSide x)).1).sign),
    ((P.passageCorner x (P.crossingSide x + 1)).2 - (P.passageCorner x (P.crossingSide x)).2).sign)

/-- The height of the piece at `x` over its crossing: `1` when it is the upper one, else `-1`. -/
def height (x : Fin D.numCrossings × Fin 4) : ℤ :=
  if (x.2 : ℕ) % 2 = 1 then 1 else -1

/-- The eight corners in space of a passage: those in the plane, and at the crossing a step off
the plane one unit before it and a step back one unit after it. -/
def passageVertex (x : Fin D.numCrossings × Fin 4) (r : ℕ) : ℤ × ℤ × ℤ :=
  let g := P.crossingSide x
  let p := P.crossingPoint x.1
  let d := P.direction x
  if r ≤ g then ((P.passageCorner x r).1, (P.passageCorner x r).2, 0)
  else if r = g + 1 then (p.1 - d.1, p.2 - d.2, 0)
  else if r = g + 2 then (p.1 - d.1, p.2 - d.2, height x)
  else if r = g + 3 then (p.1 + d.1, p.2 + d.2, height x)
  else if r = g + 4 then (p.1 + d.1, p.2 + d.2, 0)
  else ((P.passageCorner x (r - 4)).1, (P.passageCorner x (r - 4)).2, 0)

/-- The corners of the polygon that follows the knot from the slot `x`: eight for each passage. -/
def corner (x : Fin D.numCrossings × Fin 4) (k : ℕ) : ℤ × ℤ × ℤ :=
  P.passageVertex (visit x (k / 8)) (k % 8)

/-- The integer points of a straight run parallel to an axis, without its last point. -/
def latticeSegment (a b : ℤ × ℤ × ℤ) : List (ℤ × ℤ × ℤ) :=
  (List.range ((b.1 - a.1).natAbs + (b.2.1 - a.2.1).natAbs + (b.2.2 - a.2.2).natAbs)).map fun l : ℕ =>
    (a.1 + l * (b.1 - a.1).sign, a.2.1 + l * (b.2.1 - a.2.1).sign,
      a.2.2 + l * (b.2.2 - a.2.2).sign)

/-- The lattice polygon of a layout of a knot code, from slot `0` of crossing `0`. -/
def latticePolygon : List (ℤ × ℤ × ℤ) :=
  if h : 0 < D.numCrossings then
    (List.range (16 * D.numCrossings)).flatMap fun k =>
      latticeSegment (P.corner (⟨0, h⟩, 0) k) (P.corner (⟨0, h⟩, 0) (k + 1))
  else []

end Layout

end Canon.UnorientedDiagram
