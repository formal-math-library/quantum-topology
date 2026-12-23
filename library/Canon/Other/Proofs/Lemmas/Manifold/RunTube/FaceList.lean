import Canon.Other.Proofs.Lemmas.Manifold.ListedTetrahedra.Basic
import Canon.Other.Proofs.Lemmas.Manifold.RunTube.Basic

/-!
# A list of faces for the exterior of a tube of runs

The planes at the integers moved by `1 / 8` to either side are numbered by the integers, so that
the tube of a run is an open box between planes `2 * min` and `2 * max + 1`. In a square about
the runs the cells with one column of membership in the tube are gathered in blocks: maximal
intervals of a row, joined with the equal intervals of the following rows. A block is cut into
triangles from its centre, with a side between any two neighbouring corners of blocks on its
boundary. These triangles times the eight levels of heights give prisms of three tetrahedra;
those in the tube are left out, and the boundary of the cube is coned from a last vertex, which
stands for infinity. The runs are meant to have heights in `{-1, 0, 1}`.

Everything here is computed by maps and filters over lists of planes.

## Main definitions

* `Canon.RunTube.blocks`, `Canon.RunTube.corners`: the rectangles and their corners.
* `Canon.RunTube.tetrahedra`: the tetrahedra, as increasing lists of vertex numbers.
* `Canon.RunTube.faceList`: their faces, on the vertices that occur.
-/

namespace Canon.RunTube

/-- A rectangle of cells `[a, b) × [c, d)`, as `(a, b, c, d)`. -/
abbrev Block : Type := ℤ × ℤ × ℤ × ℤ

/-- The largest absolute value of a coordinate of the runs. -/
def coordBound (R : List Run) : ℕ :=
  R.foldr (fun r m => max m (max (max r.1.1.natAbs r.1.2.1.natAbs)
    (max (max r.1.2.2.natAbs r.2.1.natAbs) (max r.2.2.1.natAbs r.2.2.2.natAbs)))) 0

/-- The half side of the cube, counted in planes. -/
def boxRadius (R : List Run) : ℕ := 2 * coordBound R + 4

/-- The planes of the cube. -/
def planes (R : List Run) : List ℤ :=
  (List.range (2 * boxRadius R + 1)).map fun m : ℕ => (m : ℤ) - boxRadius R

/-- The planes of constant height that are used, from below. -/
def levels (R : List Run) : List ℤ :=
  [-(boxRadius R : ℤ), -2, -1, 0, 1, 2, 3, (boxRadius R : ℤ)]

/-- In one coordinate, the cell numbered `i` lies in the tube of a run from `a` to `b`. -/
def coversPlane (a b i : ℤ) : Bool := decide (2 * min a b ≤ i) && decide (i ≤ 2 * max a b)

/-- The cell with least corner `(i, j, k)` lies in the tube. -/
def cellInTube (R : List Run) (i j k : ℤ) : Bool :=
  R.any fun r => coversPlane r.1.1 r.2.1 i && coversPlane r.1.2.1 r.2.2.1 j &&
    coversPlane r.1.2.2 r.2.2.2 k

/-- Which of the seven cells over a cell of the square lie in the tube; nothing outside the
square. -/
def cellProfile (R : List Run) (i j : ℤ) : List Bool :=
  if -(boxRadius R : ℤ) ≤ i ∧ i < boxRadius R ∧ -(boxRadius R : ℤ) ≤ j ∧ j < boxRadius R then
    (List.range 7).map fun k => cellInTube R i j ((levels R).getD k 0)
  else []

/-- In the row `y` the interval `[a, b)` is a maximal one of profile `p`. -/
def isSpan (R : List Run) (a b y : ℤ) (p : List Bool) : Bool :=
  ((planes R).all fun x => !(decide (a ≤ x) && decide (x < b)) || cellProfile R x y == p) &&
    !(cellProfile R (a - 1) y == p) && !(cellProfile R b y == p)

/-- The interval `[a, b)` is maximal of one profile in the rows `[c, d)` and in neither of the
two rows next to them. -/
def isBlock (R : List Run) (a b c d : ℤ) : Bool :=
  decide (a < b) && decide (c < d) &&
    ((planes R).all fun y =>
      !(decide (c ≤ y) && decide (y < d)) || isSpan R a b y (cellProfile R a c)) &&
    !(isSpan R a b (c - 1) (cellProfile R a c)) && !(isSpan R a b d (cellProfile R a c))

/-- The blocks of the square. -/
def blocks (R : List Run) : List Block :=
  (planes R).flatMap fun a => (planes R).flatMap fun b => (planes R).flatMap fun c =>
    ((planes R).filter (isBlock R a b c)).map fun d => (a, b, c, d)

/-- A point is a corner of a block. -/
def isCorner (R : List Run) (x y : ℤ) : Bool :=
  (blocks R).any fun B => (x == B.1 || x == B.2.1) && (y == B.2.2.1 || y == B.2.2.2)

/-- The corners of the blocks in lexicographic order. -/
def corners (R : List Run) : List (ℤ × ℤ) :=
  (planes R).flatMap fun x => ((planes R).filter (isCorner R x)).map fun y => (x, y)

/-- The point at `x` on the vertical or horizontal line numbered `h`. -/
def linePoint (vertical : Bool) (h x : ℤ) : ℤ × ℤ := if vertical then (h, x) else (x, h)

/-- The pairs of neighbouring corners from `lo` to `hi` on a line. -/
def sideSegments (R : List Run) (vertical : Bool) (h lo hi : ℤ) : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (planes R).flatMap fun x =>
    ((planes R).filter fun x' =>
      decide (lo ≤ x) && decide (x < x') && decide (x' ≤ hi) &&
        (corners R).contains (linePoint vertical h x) &&
        (corners R).contains (linePoint vertical h x') &&
        (planes R).all fun z => !(decide (x < z) && decide (z < x')) ||
          !((corners R).contains (linePoint vertical h z))).map
      fun x' => (linePoint vertical h x, linePoint vertical h x')

/-- The segments round a rectangle. -/
def rimSegments (R : List Run) (B : Block) : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  sideSegments R false B.2.2.1 B.1 B.2.1 ++ sideSegments R false B.2.2.2 B.1 B.2.1 ++
    sideSegments R true B.1 B.2.2.1 B.2.2.2 ++ sideSegments R true B.2.1 B.2.2.1 B.2.2.2

/-- The number of a corner in the plane: the centres of the blocks come first. -/
def cornerNumber (R : List Run) (p : ℤ × ℤ) : ℕ := (blocks R).length + (corners R).idxOf p

/-- The triangles of a block, each by three increasing numbers. -/
def blockTriangles (R : List Run) (B : Block) : List (ℕ × ℕ × ℕ) :=
  (rimSegments R B).map fun s =>
    ((blocks R).idxOf B, cornerNumber R s.1, cornerNumber R s.2)

/-- The number of the vertex over a vertex of the plane at a level. -/
def levelVertex (v k : ℕ) : ℕ := 8 * v + k

/-- The three tetrahedra of the prism on a triangle between two levels. -/
def prism (t : ℕ × ℕ × ℕ) (k : ℕ) : List (List ℕ) :=
  [[levelVertex t.1 k, levelVertex t.1 (k + 1), levelVertex t.2.1 (k + 1),
      levelVertex t.2.2 (k + 1)],
    [levelVertex t.1 k, levelVertex t.2.1 k, levelVertex t.2.1 (k + 1),
      levelVertex t.2.2 (k + 1)],
    [levelVertex t.1 k, levelVertex t.2.1 k, levelVertex t.2.2 k, levelVertex t.2.2 (k + 1)]]

/-- The number of the vertex at infinity. -/
def poleVertex (R : List Run) : ℕ := 8 * ((blocks R).length + (corners R).length)

/-- The tetrahedra of the prisms off the tube. -/
def prismTetrahedra (R : List Run) : List (List ℕ) :=
  (blocks R).flatMap fun B =>
    ((List.range 7).filter fun k => !cellInTube R B.1 B.2.2.1 ((levels R).getD k 0)).flatMap
      fun k => (blockTriangles R B).flatMap fun t => prism t k

/-- The cone from infinity over the bottom and the top of the cube. -/
def capCone (R : List Run) : List (List ℕ) :=
  (blocks R).flatMap fun B => (blockTriangles R B).flatMap fun t =>
    [[levelVertex t.1 0, levelVertex t.2.1 0, levelVertex t.2.2 0, poleVertex R],
      [levelVertex t.1 7, levelVertex t.2.1 7, levelVertex t.2.2 7, poleVertex R]]

/-- The cone from infinity over the four sides of the cube. -/
def sideCone (R : List Run) : List (List ℕ) :=
  (rimSegments R (-(boxRadius R : ℤ), (boxRadius R : ℤ), -(boxRadius R : ℤ),
      (boxRadius R : ℤ))).flatMap fun s => (List.range 7).flatMap fun k =>
    [[levelVertex (cornerNumber R s.1) k, levelVertex (cornerNumber R s.1) (k + 1),
        levelVertex (cornerNumber R s.2) (k + 1), poleVertex R],
      [levelVertex (cornerNumber R s.1) k, levelVertex (cornerNumber R s.2) k,
        levelVertex (cornerNumber R s.2) (k + 1), poleVertex R]]

/-- The tetrahedra of the exterior. -/
def tetrahedra (R : List Run) : List (List ℕ) := prismTetrahedra R ++ capCone R ++ sideCone R

/-- The number of vertices and the faces of the triangulation of the exterior. -/
def faceList (R : List Run) : ℕ × List (List ℕ) :=
  compactFaceList (poleVertex R + 1) (tetrahedra R)

end Canon.RunTube
