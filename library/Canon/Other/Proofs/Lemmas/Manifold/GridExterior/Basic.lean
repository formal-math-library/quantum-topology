import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.Kuhn
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The grid exterior of a lattice polygon

Every unit interval between integers is cut at three places, so that a closed polygon of integer
points with unit steps passes through a chain of grid cells: one about each of its points and two
on each step. These cells are removed from a box about the polygon, and the Kuhn complex of the
other cells is the exterior. The real positions of the planes of the grid depend on two parameters,
the half width `ε` of the cells about the points and the place `θ` of the plane between two cells
of a step; the complex does not depend on them. The square at `θ` on each step is a meridian.

## Main definitions

* `Canon.IsLatticePolygon`: a closed polygon of integer points with unit steps, none repeated.
* `Canon.LatticePolygon.tubeCell`, `Canon.LatticePolygon.tubeCells`: the cells of the tube.
* `Canon.LatticePolygon.exterior`: the complex of the other cells of the box.
* `Canon.LatticePolygon.meridian`, `Canon.LatticePolygon.meridians`: the rims of the middle squares.
* `Canon.GridPoint.place`: the position in space of a vertex.
-/

-- the instances on nested products of the vertices need a longer search
set_option synthInstance.maxSize 500

namespace Canon

open Finset

/-- A closed polygon of integer points, none repeated, each one unit step from the next and the
last one from the first. -/
structure IsLatticePolygon (L : List (ℤ × ℤ × ℤ)) : Prop where
  nodup : L.Nodup
  four_le : 4 ≤ L.length
  step : ∀ k < L.length,
    |(L.getD ((k + 1) % L.length) 0).1 - (L.getD k 0).1| +
      |(L.getD ((k + 1) % L.length) 0).2.1 - (L.getD k 0).2.1| +
      |(L.getD ((k + 1) % L.length) 0).2.2 - (L.getD k 0).2.2| = 1

namespace LatticePolygon

variable (L : List (ℤ × ℤ × ℤ))

/-- The points of the polygon as grid points, repeated periodically. -/
def point (k : ℕ) : GridPoint :=
  toLex ((L.getD (k % L.length) 0).1,
    toLex ((L.getD (k % L.length) 0).2.1, (L.getD (k % L.length) 0).2.2))

/-- The `k`-th cell of the tube in the grid of thrice the density: the cell about a point, then
the two cells on the step that follows it. -/
def tubeCell (k : ℕ) : GridPoint :=
  GridPoint.ofCoord fun i => 3 * GridPoint.coord (point L (k / 3)) i +
    (k % 3 : ℕ) * (GridPoint.coord (point L (k / 3 + 1)) i - GridPoint.coord (point L (k / 3)) i)

/-- The cells of the tube. -/
def tubeCells : Finset GridPoint := (range (3 * L.length)).image (tubeCell L)

/-- A bound for the coordinates of the polygon. -/
def radius : ℕ := L.foldr (fun v m => max m (max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs))) 0

/-- The cells of the box about the polygon. -/
def boxCells : Finset GridPoint :=
  let I := (range (6 * radius L + 5)).image fun m : ℕ => (m : ℤ) - (3 * radius L + 2)
  (I ×ˢ I ×ˢ I).image fun v => toLex (v.1, toLex (v.2.1, v.2.2))

/-- The cells of the exterior. -/
def exteriorCells : Finset GridPoint := boxCells L \ tubeCells L

/-- The exterior of the polygon: the Kuhn complex of the cells of the box off the tube. -/
def exterior : TetraComplex GridPoint := GridPoint.kuhnComplex (exteriorCells L)

/-- The rim of the middle square of the `k`-th step: the common face of the two cells on it. -/
def meridian (k : ℕ) : Finset (Finset GridPoint) :=
  univ.filter (fun i => GridPoint.coord (point L (k + 1)) i ≠ GridPoint.coord (point L k) i)
    |>.biUnion (GridPoint.squareRim (min (tubeCell L (3 * k + 1)) (tubeCell L (3 * k + 2))))

/-- The meridians, one for each step. -/
def meridians : Finset (Finset (Finset GridPoint)) := (range L.length).image (meridian L)

end LatticePolygon

namespace GridPoint

/-- The position of the `m`-th plane of the grid: `n - ε`, `n + ε` and `n + θ` for `m` equal to
`3 n`, `3 n + 1` and `3 n + 2`. -/
noncomputable def plane (θ ε : ℝ) (m : ℤ) : ℝ :=
  (m / 3 : ℤ) + if m % 3 = 0 then -ε else if m % 3 = 1 then ε else θ

/-- The position in space of a vertex of the grid. -/
noncomputable def place (θ ε : ℝ) (a : GridPoint) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => plane θ ε (coord a i)

end GridPoint

end Canon
