/-
The combinatorics of an expansion of the cellular chains of the triangulated three-torus.
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Basic
import Mathlib.Algebra.Group.Int.Defs

/-!
# Lifted cells of the torus cut into cubes and simplices

The points of `{0, 1, 2, 3}³` are numbered by `x + 4 y + 16 z`.  A lifted simplex of the torus cut
into `27` cubes and `162` tetrahedra is an increasing list of such points, with successive
differences the indicators of disjoint sets of coordinates, that lies in no plane `x j = 0`; the
lifts are in bijection with the simplices of the torus.  A coordinate is named by the number
`1`, `4` or `16` of its unit vector, a set of coordinates by the sum of these numbers.

The simplices inside a cube are matched by the shuffle rule, leaving one simplex in each cube;
the cubes are matched one coordinate after the other, leaving one for each set of coordinates.
The columns of the matching are those of an expansion of the complex with one cell in each set
of coordinates, and they form a triangular matrix for the ranks `rank`.

The properties that are checked cell by cell are in `TorusKuhnColumns`, `TorusKuhnCubeBoundary`,
`TorusKuhnCellVertices` and `TorusKuhnCellFaces`.

## Main definitions

* `TorusKuhn.LiftedCell.cells n`: the lifted simplices of dimension `n`, critical cells first.
* `TorusKuhn.LiftedCell.column c`: the chain which is the column of the cell `c`.
* `TorusKuhn.LiftedCell.coarseChain F`: the sum of the simplices of the face `F` of the cube.
-/

namespace TorusKuhn.LiftedCell

/-- The numbers of the unit vectors. -/
def axes : List ℕ := [1, 4, 16]

/-- The coordinate of the point `v` along the unit vector `a`. -/
def coord (v a : ℕ) : ℕ := v / a % 4

/-- The vertex of the torus below a point, numbered as by `finFunctionFinEquiv`. -/
def vertexCode (v : ℕ) : ℕ := coord v 1 % 3 + 3 * (coord v 4 % 3) + 9 * (coord v 16 % 3)

/-- The first coordinate in which the step `d` is not zero. -/
def lowAxis (d : ℕ) : ℕ := if d % 4 ≠ 0 then 1 else if d % 16 ≠ 0 then 4 else 16

/-- The position of a simplex in the shuffle matching of the simplices of a cube. -/
inductive Shuffle where
  /-- The simplex is a face of the simplex `mate` to which it is matched. -/
  | lower (mate : List ℕ)
  /-- The simplex is matched to one of its faces. -/
  | upper
  /-- The simplex is not matched. -/
  | free
deriving DecidableEq

/-- The shuffle matching: the first step that is either composite or before a step with a larger
first coordinate decides. -/
def shuffle : List ℕ → Shuffle
  | a :: b :: rest =>
    if lowAxis (b - a) ≠ b - a then .lower (a :: (a + lowAxis (b - a)) :: b :: rest)
    else match rest with
      | c :: _ =>
        if b - a < lowAxis (c - b) then .upper
        else match shuffle (b :: rest) with
          | .lower mate => .lower (a :: mate)
          | r => r
      | [] => .free
  | _ => .free

/-- The number of inversions of a list. -/
def inversions : List ℕ → ℕ
  | [] => 0
  | a :: l => l.countP (· < a) + inversions l

/-- The coordinates in a set of coordinates. -/
def axesOf (F : ℕ) : List ℕ := axes.filter fun a => coord F a = 1

/-- The simplices of the face with lowest point `w` along the coordinates `F`, with the signs by
which, their vertices ordered as in the torus, they add up to the oriented face. -/
def cubeChain (w F : ℕ) : List (List ℕ × ℤ) :=
  (axesOf F).permutations'.map fun o =>
    (o.scanl (· + ·) w,
      (-1) ^ (inversions o + inversions ((o.scanl (· + ·) w).map vertexCode)))

/-- The simplex of a face that the shuffle matching leaves. -/
def pivot (w F : ℕ) : List ℕ := (axesOf F).reverse.scanl (· + ·) w

/-- The period by which the points of a list are translated to leave the planes `x j = 0`. -/
def shift (r : List ℕ) : ℕ := (axes.filter fun a => r.all fun v => coord v a = 0).sum

/-- A chain of lifted cells as a chain of cells with periods. -/
def toTerms (q : List (List ℕ × ℤ)) : List ((List ℕ × ℕ) × ℤ) := q.map fun p => ((p.1, 0), p.2)

/-- The faces of a lifted cell, as lifted cells with periods, and their signs. -/
def boundaryTerms (c : List ℕ) : List ((List ℕ × ℕ) × ℤ) :=
  c.map fun v => (((c.erase v).map (· + 3 * shift (c.erase v)), shift (c.erase v)),
    (-1) ^ c.countP fun v' => vertexCode v' < vertexCode v)

/-- The boundary of a chain of lifted cells. -/
def boundary (q : List (List ℕ × ℤ)) : List ((List ℕ × ℕ) × ℤ) :=
  q.flatMap fun p => (boundaryTerms p.1).map fun t => (t.1, p.2 * t.2)

/-- The sum of the small faces which make up the face along the coordinates `F` of the cube
`[0, 3]³`, at the level `3` in the other coordinates. -/
def coarseChain (F : ℕ) : List (List ℕ × ℤ) :=
  ((List.range 64).filter fun w => axes.all fun a =>
    if coord F a = 1 then coord w a < 3 else coord w a = 3).flatMap (cubeChain · F)

/-- The boundary of a face of the cube `[0, 3]³`, written in the faces of one dimension less. -/
def coarseBoundary (F : ℕ) : List ((List ℕ × ℕ) × ℤ) :=
  (axesOf F).zipIdx.flatMap fun a => (coarseChain (F - a.1)).flatMap fun p =>
    [((p.1, 0), (-1) ^ a.2 * p.2), ((p.1, a.1), -((-1) ^ a.2 * p.2))]

/-- The position of a lifted cell in the two matchings. -/
inductive Role where
  /-- The cell is matched to the cell `mate`, whose column is the chain `q`. -/
  | lower (mate : List ℕ) (q : List (List ℕ × ℤ))
  /-- The cell is matched to a cell of lower dimension; its column is the chain `q`. -/
  | upper (q : List (List ℕ × ℤ))
  /-- The cell stands for the face along the coordinates `F` of the cube `[0, 3]³`. -/
  | critical (F : ℕ)
deriving DecidableEq

/-- The position of a lifted cell: the shuffle matching inside a cube, then the matching of the
cubes along the first coordinate in which the cube is not in last position. -/
def role (c : List ℕ) : Role :=
  match shuffle c with
  | .lower mate => .lower mate [(mate, 1)]
  | .upper => .upper [(c, 1)]
  | .free =>
    let w := c.headD 0
    let F := c.getLastD 0 - w
    match axes.find? fun a => if coord F a = 1 then coord w a ≠ 2 else coord w a ≠ 3 with
    | none => .critical F
    | some a =>
      if coord F a = 1 then .upper (cubeChain w F)
      else .lower (pivot (w - a) (F + a)) (cubeChain (w - a) (F + a))

/-- The cell to which a lower cell is matched. -/
def mate (c : List ℕ) : List ℕ :=
  match role c with
  | .lower m _ => m
  | _ => []

/-- The chain of a lower cell, one dimension higher. -/
def mateChain (c : List ℕ) : List (List ℕ × ℤ) :=
  match role c with
  | .lower _ q => q
  | _ => []

/-- The column of a cell in the expansion. -/
def column (c : List ℕ) : List ((List ℕ × ℕ) × ℤ) :=
  match role c with
  | .lower _ q => boundary q
  | .upper q => toTerms q
  | .critical F => toTerms (coarseChain F)

/-- The lists of `n + 1` points that start at `w` and take steps in disjoint subsets of
`avail`. -/
def extensions : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, w, _ => [[w]]
  | n + 1, w, avail =>
    (([1, 4, 5, 16, 17, 20, 21].filter fun g => axes.all fun a => coord g a ≤ coord avail a)
      ).flatMap fun g => (extensions n (w + g) (avail - g)).map (w :: ·)

/-- All lifted cells of dimension `n`. -/
def allCells (n : ℕ) : List (List ℕ) :=
  if 3 < n then [] else
    ((List.range 64).flatMap fun w =>
      extensions n w (axes.filter fun a => coord w a < 3).sum).filter fun c => shift c = 0

/-- The sets of `n` coordinates, in the order used for the faces of the cube. -/
def faceSets : ℕ → List ℕ
  | 0 => [0]
  | 1 => [1, 4, 16]
  | 2 => [20, 17, 5]
  | 3 => [21]
  | _ => []

/-- The lifted cells of dimension `n` matched to cells of dimension `n + 1`. -/
def lowerCells (n : ℕ) : List (List ℕ) :=
  (allCells n).filter fun c => match role c with
    | .lower _ _ => true
    | _ => false

/-- The critical cells of dimension `n`. -/
def criticalCells (n : ℕ) : List (List ℕ) := (faceSets n).map fun F => pivot (63 - F) F

/-- The lifted cells of dimension `n`: the critical cells, the lower cells and the mates of the
lower cells of dimension `n - 1`. -/
def cells : ℕ → List (List ℕ)
  | 0 => criticalCells 0 ++ lowerCells 0
  | n + 1 => criticalCells (n + 1) ++ (lowerCells (n + 1) ++ (lowerCells n).map mate)

/-- There are no lower cells above dimension `3`. -/
theorem lowerCells_eq_nil {n : ℕ} (hn : 3 < n) : lowerCells n = [] := by
  simp [lowerCells, allCells, hn]

/-- The rank of a lifted cell for which the columns are triangular. -/
def rank (c : List ℕ) : ℕ :=
  let w := c.headD 0
  let F := c.getLastD 0 - w
  match role c, shuffle c with
  | .upper _, .upper => 10002
  | .upper _, _ => 10001
  | .critical _, _ => 10000
  | .lower _ _, .free => (3 - (axesOf F).length) * 200 + cubeRank w F
  | .lower _ _, _ => (3 - (axesOf F).length) * 200 +
      match c with
      | a :: b :: _ => if coord (b - a) 1 = 1 then 2 else if lowAxis (b - a) = b - a then 1 else 0
      | _ => 0
where
  /-- The rank of a cube among the cubes of its dimension. -/
  cubeRank (w F : ℕ) : ℕ :=
    (axes.map fun a => (16 / a) * if coord F a = 1 then (if coord w a = 2 then 0 else 3)
      else if coord w a = 3 then 4 else if coord w a = 2 then 1 else 2).sum

set_option maxRecDepth 100000 in
/-- There are no lower cells of dimension `3`. -/
theorem lowerCells_three : lowerCells 3 = [] := by
  decide +kernel

/-- There are no cells above dimension `3`. -/
theorem cells_eq_nil : ∀ {n : ℕ}, 3 < n → cells n = []
  | 4, _ => by simp [cells, criticalCells, faceSets, lowerCells_eq_nil, lowerCells_three]
  | n + 5, _ => by
    simp [cells, criticalCells, faceSets, lowerCells_eq_nil (show 3 < n + 5 by omega),
      lowerCells_eq_nil (show 3 < n + 4 by omega)]

/-- The coefficient of `k` in a list of terms. -/
def coeff {κ : Type*} [DecidableEq κ] (l : List (κ × ℤ)) (k : κ) : ℤ :=
  ((l.filter fun p => p.1 = k).map Prod.snd).sum

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 1000 in
/-- The columns of the critical cells are the faces of the cube. -/
theorem column_criticalCell : ∀ n < 4, ∀ F ∈ faceSets n,
    column (pivot (63 - F) F) = toTerms (coarseChain F) := by
  decide +kernel

end TorusKuhn.LiftedCell
