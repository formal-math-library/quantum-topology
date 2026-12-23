/-
The snake graph of a path of triangles, its matchings and their heights.
-/
import Canon.MarkedSurface.SnakeGraph.CrossingPath
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Ring.Parity

/-!
# Snake graphs

Each crossing of a path of triangles gives a tile: the two triangles at the crossed arc, glued
along it, form a square with a diagonal, and the diagonal is forgotten. Consecutive tiles are
glued along the third side of the triangle that they have in common.

The corners of the tile `j` are numbered `0, …, 3` and its edge `i` joins the corners `i` and
`i + 1`. With `k` the side by which `face j` is left and `l` the side by which `face (j + 1)` is
entered, the corners are the vertices `k + 1`, `k + 2`, `k` of the first triangle, the last being
also `l + 1` of the second, and the vertex `l + 2` of the second. So the edges `0`, `1` are the
sides `k + 1`, `k + 2` of the first triangle and the edges `2`, `3` the sides `l + 1`, `l + 2` of
the second.

## Main definitions

* `MarkedSurface.CrossingPath.SnakeVertex`, `SnakeEdge`, `edgeEnds`, `edgeLabel`: the snake graph.
* `MarkedSurface.CrossingPath.IsPerfectMatching`: perfect matchings of the snake graph.
* `MarkedSurface.CrossingPath.IsMinimalMatching`: the matching `P₋`.
* `MarkedSurface.CrossingPath.IsHeightSet`: the tiles `J` enclosed by `P ⊖ P₋`.
* `MarkedSurface.CrossingPath.matchingWeight`: the weight of a matching.
-/

open scoped Classical

noncomputable section

namespace MarkedSurface

variable {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E} {d : ℕ}

namespace CrossingPath

variable (c : CrossingPath side d)

/-- The edge of the tile `j` that is shared with the next tile, in the numbering of the tile `j`:
it is the third side of the triangle between the crossings `j` and `j + 1`, so the edge `3` if
that triangle is left by the side after the entry side, and the edge `2` otherwise. -/
def sharedOut (j j' : Fin d) : Fin 4 :=
  if c.exit j' = c.entry j + 1 then 3 else 2

/-- The same edge in the numbering of the tile `j + 1`. -/
def sharedIn (j j' : Fin d) : Fin 4 :=
  if c.exit j' = c.entry j + 1 then 0 else 1

/-- The corner `p` of a tile is matched with the corner `q` of the next tile: they are the ends of
the shared edge, joined through the vertices of the common triangle. -/
def CornerGlued (p q : Fin d × Fin 4) : Prop :=
  (p.1 : ℕ) + 1 = q.1 ∧
    ((p.2 = c.sharedOut p.1 q.1 ∧ q.2 = c.sharedIn p.1 q.1) ∨
      (p.2 = c.sharedOut p.1 q.1 + 1 ∧ q.2 = c.sharedIn p.1 q.1 + 1))

/-- The *vertices of the snake graph*: the corners of the tiles, each end of the edge shared by two
consecutive tiles being one vertex of both.

See more: msw-positivity-cluster-algebras p.18
See more: msw-positivity-cluster-algebras p.17
Convention: the graph is given as vertices and edges without a planar embedding; corners are glued only along the edge shared by consecutive tiles, so corners of non-consecutive tiles at one marked point stay apart; in a triple tile that edge is the radius, which is two sides of its self-folded triangle. -/
def SnakeVertex : Type :=
  Quot c.CornerGlued

/-- The *edges of the snake graph*: the sides of the tiles, a shared edge being counted in the
first of its two tiles only.

See more: msw-positivity-cluster-algebras p.15 -/
def SnakeEdge : Type :=
  {p : Fin d × Fin 4 // ∀ j : Fin d, (j : ℕ) + 1 = p.1 → p.2 ≠ c.sharedIn j p.1}

instance : Fintype c.SnakeEdge :=
  inferInstanceAs (Fintype {p : Fin d × Fin 4 // _})

/-- The two ends of an edge of the snake graph. -/
def edgeEnds (e : c.SnakeEdge) : Sym2 c.SnakeVertex :=
  s(Quot.mk _ e.1, Quot.mk _ (e.1.1, e.1.2 + 1))

/-- The arc or boundary segment that labels an edge of the snake graph: the side of the first or
of the second triangle of the tile which the edge is.

See more: msw-positivity-cluster-algebras p.15 -/
def edgeLabel (e : c.SnakeEdge) : ι ⊕ E :=
  ![side (c.face e.1.1.castSucc) (c.exit e.1.1 + 1),
    side (c.face e.1.1.castSucc) (c.exit e.1.1 + 2),
    side (c.face e.1.1.succ) (c.entry e.1.1 + 1),
    side (c.face e.1.1.succ) (c.entry e.1.1 + 2)] e.1.2

/-- The side `i` of the tile `j` is the edge `e`: the edge itself, or, for an edge shared with the
tile before, the copy in that tile. -/
def IsTileEdge (j : Fin d) (i : Fin 4) (e : c.SnakeEdge) : Prop :=
  e.1 = (j, i) ∨
    ((e.1.1 : ℕ) + 1 = j ∧ i = c.sharedIn e.1.1 j ∧ e.1.2 = c.sharedOut e.1.1 j)

/-- A *perfect matching* of the snake graph: a set of edges such that every vertex is an end of
exactly one of them.

See more: msw-positivity-cluster-algebras p.16 -/
def IsPerfectMatching (P : Finset c.SnakeEdge) : Prop :=
  ∀ v, ∃! e, e ∈ P ∧ v ∈ c.edgeEnds e

/-- The *perfect matchings* of the snake graph, as a finite set.

See more: msw-positivity-cluster-algebras p.16 -/
def perfectMatchings : Finset (Finset c.SnakeEdge) :=
  Finset.univ.filter c.IsPerfectMatching

/-- The *minimal matching* `P₋`: a perfect matching made of boundary edges, that is edges shared
by no two tiles, which contains the side of `face 0` immediately after its exit side in clockwise
order, the edge `1` of the first tile. Equivalently, it avoids the two sides that follow the
diagonal of the first tile counterclockwise in its two triangles, the edges `0` and `2`.

See more: msw-positivity-cluster-algebras p.18
Convention: sides are numbered counterclockwise in the orientation of the surface; containing the edge 1 of the first tile is, for a perfect matching of boundary edges, the same as avoiding the two edges counterclockwise from its diagonal. -/
def IsMinimalMatching (P : Finset c.SnakeEdge) : Prop :=
  c.IsPerfectMatching P ∧
    (∀ e ∈ P, ∀ j : Fin d, (e.1.1 : ℕ) + 1 = j → e.1.2 ≠ c.sharedOut e.1.1 j) ∧
    ∃ e ∈ P, (e.1.1 : ℕ) = 0 ∧ e.1.2 = 1

/-- The *height set* of a perfect matching `P`: the index set `J` of the tiles enclosed by the
cycles of `P ⊖ P₋`, for the minimal matching `P₋`. An edge lies in exactly one of the two matchings
if and only if it is a side of an odd number of the tiles of `J`.

See more: msw-positivity-cluster-algebras p.19
Convention: enclosing is read modulo two, the symmetric difference being the sum of the boundary cycles of the tiles of `J`; there is exactly one such `J`; the height monomial is no part of `J`: it is the product over `J` of the variables of the diagonals, formed where it is used. -/
def IsHeightSet (Pmin P : Finset c.SnakeEdge) (J : Finset (Fin d)) : Prop :=
  c.IsMinimalMatching Pmin ∧ c.IsPerfectMatching P ∧
    ∀ e, ¬ (e ∈ P ↔ e ∈ Pmin) ↔ Odd (J.filter fun j => ∃ i, c.IsTileEdge j i e).card

/-- The *weight* `x(P)` of a set of edges of the snake graph, for variables `w` of the arcs: the
product over the edges of `P` of the variable of the arc that labels the edge, a boundary segment
having the variable `1`.

See more: msw-positivity-cluster-algebras p.19
See more: msw-positivity-cluster-algebras p.18
Convention: `ι` labels arcs and `E` boundary segments, `E` by a law of `CrossingPath`; `w` may be any family in a commutative monoid, and for the cluster variables `x` of a seed it is `arcWeight T x`, which gives a loop round a puncture the product of the variables of its radius plain and notched. -/
def matchingWeight {A : Type*} [CommMonoid A] (w : ι → A) (P : Finset c.SnakeEdge) : A :=
  ∏ e ∈ P, Sum.elim w (fun _ => 1) (c.edgeLabel e)

end CrossingPath

end MarkedSurface
