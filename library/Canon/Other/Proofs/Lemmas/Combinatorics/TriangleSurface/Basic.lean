import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Rotate
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Logic.Relation

/-!
# Surfaces made of triangles

A finite set of three-element sets is read as a two-dimensional complex. The edges, the boundary
and the Euler characteristic of such a set, surfaces, discs and the rim of a disc.
-/

namespace Canon.TriangleSurface

variable {α : Type*} [DecidableEq α]

/-- The vertices of a set of triangles. -/
def vertices (T : Finset (Finset α)) : Finset α :=
  T.biUnion id

/-- The edges of a set of triangles. -/
def edges (T : Finset (Finset α)) : Finset (Finset α) :=
  T.biUnion fun t => t.powersetCard 2

/-- The number of triangles that contain a given edge. -/
def degree (T : Finset (Finset α)) (e : Finset α) : ℕ :=
  (T.filter fun t => e ⊆ t).card

/-- The edges which lie in a single triangle. -/
def boundary (T : Finset (Finset α)) : Finset (Finset α) :=
  (edges T).filter fun e => degree T e = 1

/-- The number of vertices less that of edges plus that of triangles. -/
def eulerChar (T : Finset (Finset α)) : ℤ :=
  (vertices T).card - (edges T).card + T.card

/-- Two triangles of the set share an edge for which `P` holds. -/
def Adj (T : Finset (Finset α)) (P : Finset α → Prop) (s t : Finset α) : Prop :=
  s ∈ T ∧ t ∈ T ∧ ∃ e ∈ edges T, P e ∧ e ⊆ s ∧ e ⊆ t

/-- Any two triangles of the set are joined by triangles sharing edges. -/
def IsConnected (T : Finset (Finset α)) : Prop :=
  T.Nonempty ∧ ∀ s ∈ T, ∀ t ∈ T, Relation.ReflTransGen (Adj T fun _ => True) s t

/-- A surface with boundary: triangles, each edge in at most two of them, and around each vertex
the triangles are joined through edges at that vertex. -/
structure IsSurface (T : Finset (Finset α)) : Prop where
  card_eq : ∀ t ∈ T, t.card = 3
  degree_le : ∀ e ∈ edges T, degree T e ≤ 2
  star_connected : ∀ v, ∀ s ∈ T, v ∈ s → ∀ t ∈ T, v ∈ t →
    Relation.ReflTransGen (Adj T (v ∈ ·)) s t

/-- A disc: a connected surface with boundary of Euler characteristic one. -/
structure IsDisc (T : Finset (Finset α)) : Prop extends IsSurface T where
  connected : IsConnected T
  boundary_nonempty : (boundary T).Nonempty
  eulerChar_eq : eulerChar T = 1

/-- The consecutive pairs of a cyclic list. -/
def cyclicPairs (l : List α) : List (α × α) :=
  l.zip (l.rotate 1)

/-- A cyclic list of distinct vertices that runs once along the boundary. -/
structure IsRim (T : Finset (Finset α)) (l : List α) : Prop where
  nodup : l.Nodup
  three_le : 3 ≤ l.length
  toFinset_eq : ((cyclicPairs l).map fun p => ({p.1, p.2} : Finset α)).toFinset = boundary T

/-- The product of the labels along a cyclic list. -/
def rimProd {G : Type*} [Monoid G] (ℓ : α → α → G) (l : List α) : G :=
  ((cyclicPairs l).map fun p => ℓ p.1 p.2).prod

end Canon.TriangleSurface
