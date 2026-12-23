/-
Cut systems of a surface: finitely many cells and edges given by charts of the plane.
-/
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Cut systems of a surface

Bullock's proof that the Kauffman bracket skein algebra of a surface is finitely generated cuts
the surface along finitely many edges into finitely many cells, and counts how often a curve
crosses the edges.  This file fixes the form in which such a decomposition is handed from the
construction on the surface to the argument in the skein algebra.

Everything is given by *plane charts*: injective local diffeomorphisms `ε : ℝ × ℝ → F` of the
whole plane into the surface.  A cell is the image of a plane chart.  An edge is the image of the
segment `[-1, 1] × {0}` under a plane chart, or of the half-line `[-1, ∞) × {0}` for an edge that
runs out to the boundary or to an end of the surface (a *ray*); the chart is a bicollar of the
edge, which extends beyond its end points.

## Main definitions

* `Skein.IsPlaneChart I ε`: the map `ε : ℝ × ℝ → F` is a plane chart of the surface `F`.
* `Skein.CutPiece I F`: finitely many cells and edges in `F`, the cells pairwise disjoint and
  disjoint from the edges, two different edges meeting at most in end points of both.
* `Skein.CutPiece.carrier`: the part of the surface covered by the cells and the edges.
* `Skein.CutPiece.IsVertex`: a point which no edge contains as an inner point.
* `Skein.CutPiece.union`: two pieces which meet only in common vertices form one piece.
* `Skein.CutSystem I F`: a piece which covers the interior of `F`, the edges being closed in the
  interior.

## Main results

* `Skein.CutPiece.carrier_union`: the part covered by a union.
* `Skein.CutPiece.isVertex_union_iff`: the vertices of a union.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (F : Type*) [TopologicalSpace F] [ChartedSpace H F]

variable {F} in
/-- The map `ε : ℝ × ℝ → F` is a **plane chart** of the surface `F`: an injective local
diffeomorphism of the whole plane into `F`. -/
def IsPlaneChart (ε : ℝ × ℝ → F) : Prop :=
  Injective ε ∧ IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) I ∞ ε

/-- The parameters of an edge: the segment `[-1, 1]`, or the half-line `[-1, ∞)` for a ray. -/
def edgeDom (ray : Bool) : Set ℝ :=
  bif ray then Ici (-1) else Icc (-1) 1

/-- The parameters of a segment. -/
@[simp]
theorem edgeDom_false : edgeDom false = Icc (-1) 1 := rfl

/-- The parameters of a ray. -/
@[simp]
theorem edgeDom_true : edgeDom true = Ici (-1) := rfl

/-- The parameters of the end points of an edge: `-1` and `1` for a segment, `-1` for a ray. -/
def edgeEnds (ray : Bool) : Set ℝ :=
  bif ray then {-1} else {-1, 1}

/-- The end points of a segment. -/
@[simp]
theorem edgeEnds_false : edgeEnds false = {-1, 1} := rfl

/-- The end point of a ray. -/
@[simp]
theorem edgeEnds_true : edgeEnds true = {-1} := rfl

/-- The parameters of the end points of an edge are parameters of the edge. -/
theorem edgeEnds_subset_edgeDom (ray : Bool) : edgeEnds ray ⊆ edgeDom ray := by
  cases ray
  · rintro x (rfl | rfl) <;> simp
  · rintro x rfl
    simp

/-- A **piece of a cut system** of the surface `F`: finitely many *cells*, the images of plane
charts, and finitely many *edges*, each the image of the segment `[-1, 1] × {0}`, or of the
half-line `[-1, ∞) × {0}` for a ray, under a plane chart.  The cells are pairwise disjoint and
disjoint from the edges, and two different edges meet at most in end points of both. -/
structure CutPiece where
  /-- The type of the cells. -/
  Cell : Type
  /-- The type of the edges. -/
  Edge : Type
  /-- There are finitely many cells. -/
  [finiteCell : Finite Cell]
  /-- There are finitely many edges. -/
  [finiteEdge : Finite Edge]
  /-- The chart of a cell. -/
  cell : Cell → ℝ × ℝ → F
  /-- The chart around an edge. -/
  edge : Edge → ℝ × ℝ → F
  /-- Whether an edge is a ray. -/
  ray : Edge → Bool
  /-- The charts of the cells are plane charts. -/
  isPlaneChart_cell : ∀ j, IsPlaneChart I (cell j)
  /-- The charts around the edges are plane charts. -/
  isPlaneChart_edge : ∀ a, IsPlaneChart I (edge a)
  /-- Different cells are disjoint. -/
  disjoint_cell : ∀ i j, i ≠ j → Disjoint (range (cell i)) (range (cell j))
  /-- The cells are disjoint from the edges. -/
  disjoint_cell_edge : ∀ j a, Disjoint (range (cell j)) (edge a '' (edgeDom (ray a) ×ˢ {0}))
  /-- Two different edges meet at most in end points of both. -/
  mem_edgeEnds_of_edge_eq : ∀ a b, a ≠ b → ∀ x ∈ edgeDom (ray a), ∀ x' ∈ edgeDom (ray b),
    edge a (x, 0) = edge b (x', 0) → x ∈ edgeEnds (ray a) ∧ x' ∈ edgeEnds (ray b)

namespace CutPiece

variable {I F}
variable (P : CutPiece I F)

/-- A piece has finitely many cells. -/
instance instFiniteCell : Finite P.Cell :=
  P.finiteCell

/-- A piece has finitely many edges. -/
instance instFiniteEdge : Finite P.Edge :=
  P.finiteEdge

/-- The parameters of an edge of a piece. -/
def dom (a : P.Edge) : Set ℝ :=
  edgeDom (P.ray a)

/-- The set of points of an edge. -/
def edgeSet (a : P.Edge) : Set F :=
  P.edge a '' (P.dom a ×ˢ {0})

/-- A point of an edge, through its parameter. -/
theorem mem_edgeSet_iff {a : P.Edge} {z : F} :
    z ∈ P.edgeSet a ↔ ∃ x ∈ P.dom a, P.edge a (x, 0) = z := by
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    rw [mem_singleton_iff] at hy
    subst hy
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x, 0), ⟨hx, rfl⟩, rfl⟩

/-- The part of the surface covered by a piece: the union of its cells and of its edges. -/
def carrier : Set F :=
  (⋃ j, range (P.cell j)) ∪ ⋃ a, P.edgeSet a

/-- A point is a **vertex** of a piece when no edge contains it as an inner point: it is the
image of a parameter of an edge only if the parameter is an end point. -/
def IsVertex (z : F) : Prop :=
  ∀ a, ∀ x ∈ P.dom a, P.edge a (x, 0) = z → x ∈ edgeEnds (P.ray a)

/-- Two pieces **fit**: a point covered by both lies in no cell of either and is a vertex of
both. -/
def Fits (P Q : CutPiece I F) : Prop :=
  ∀ z ∈ P.carrier ∩ Q.carrier, (∀ j, z ∉ range (P.cell j)) ∧ (∀ j, z ∉ range (Q.cell j)) ∧
    P.IsVertex z ∧ Q.IsVertex z

variable {P}

/-- A point of a cell is covered by the piece. -/
theorem mem_carrier_of_mem_cell {j : P.Cell} {z : F} (hz : z ∈ range (P.cell j)) :
    z ∈ P.carrier :=
  Or.inl (mem_iUnion.2 ⟨j, hz⟩)

/-- A point of an edge is covered by the piece. -/
theorem mem_carrier_of_mem_edgeSet {a : P.Edge} {z : F} (hz : z ∈ P.edgeSet a) :
    z ∈ P.carrier :=
  Or.inr (mem_iUnion.2 ⟨a, hz⟩)

/-- **The union of two pieces which fit**: the cells and the edges of both. -/
def union (P Q : CutPiece I F) (h : P.Fits Q) : CutPiece I F where
  Cell := P.Cell ⊕ Q.Cell
  Edge := P.Edge ⊕ Q.Edge
  cell := Sum.elim P.cell Q.cell
  edge := Sum.elim P.edge Q.edge
  ray := Sum.elim P.ray Q.ray
  isPlaneChart_cell := by
    rintro (j | j)
    · exact P.isPlaneChart_cell j
    · exact Q.isPlaneChart_cell j
  isPlaneChart_edge := by
    rintro (a | a)
    · exact P.isPlaneChart_edge a
    · exact Q.isPlaneChart_edge a
  disjoint_cell := by
    rintro (i | i) (j | j) hij
    · exact P.disjoint_cell i j fun hh => hij (by rw [hh])
    · refine disjoint_left.2 fun z hz hz' => ?_
      exact (h z ⟨mem_carrier_of_mem_cell hz, mem_carrier_of_mem_cell hz'⟩).1 i hz
    · refine disjoint_left.2 fun z hz hz' => ?_
      exact (h z ⟨mem_carrier_of_mem_cell hz', mem_carrier_of_mem_cell hz⟩).1 j hz'
    · exact Q.disjoint_cell i j fun hh => hij (by rw [hh])
  disjoint_cell_edge := by
    rintro (j | j) (a | a)
    · exact P.disjoint_cell_edge j a
    · refine disjoint_left.2 fun z hz hz' => ?_
      exact (h z ⟨mem_carrier_of_mem_cell hz, mem_carrier_of_mem_edgeSet hz'⟩).1 j hz
    · refine disjoint_left.2 fun z hz hz' => ?_
      exact (h z ⟨mem_carrier_of_mem_edgeSet hz', mem_carrier_of_mem_cell hz⟩).2.1 j hz
    · exact Q.disjoint_cell_edge j a
  mem_edgeEnds_of_edge_eq := by
    rintro (a | a) (b | b) hab x hx x' hx' hxx'
    · exact P.mem_edgeEnds_of_edge_eq a b (fun hh => hab (by rw [hh])) x hx x' hx' hxx'
    · have hz : P.edge a (x, 0) ∈ P.carrier ∩ Q.carrier :=
        ⟨mem_carrier_of_mem_edgeSet (P.mem_edgeSet_iff.2 ⟨x, hx, rfl⟩),
          mem_carrier_of_mem_edgeSet (Q.mem_edgeSet_iff.2 ⟨x', hx', hxx'.symm⟩)⟩
      exact ⟨(h _ hz).2.2.1 a x hx rfl, (h _ hz).2.2.2 b x' hx' hxx'.symm⟩
    · have hz : Q.edge a (x, 0) ∈ P.carrier ∩ Q.carrier :=
        ⟨mem_carrier_of_mem_edgeSet (P.mem_edgeSet_iff.2 ⟨x', hx', hxx'.symm⟩),
          mem_carrier_of_mem_edgeSet (Q.mem_edgeSet_iff.2 ⟨x, hx, rfl⟩)⟩
      exact ⟨(h _ hz).2.2.2 a x hx rfl, (h _ hz).2.2.1 b x' hx' hxx'.symm⟩
    · exact Q.mem_edgeEnds_of_edge_eq a b (fun hh => hab (by rw [hh])) x hx x' hx' hxx'

/-- A union of two pieces covers what the two pieces cover. -/
theorem carrier_union {P Q : CutPiece I F} (h : P.Fits Q) :
    (P.union Q h).carrier = P.carrier ∪ Q.carrier := by
  ext z
  simp only [carrier, mem_union, mem_iUnion]
  constructor
  · rintro (⟨j | j, hz⟩ | ⟨a | a, hz⟩)
    · exact Or.inl (Or.inl ⟨j, hz⟩)
    · exact Or.inr (Or.inl ⟨j, hz⟩)
    · exact Or.inl (Or.inr ⟨a, hz⟩)
    · exact Or.inr (Or.inr ⟨a, hz⟩)
  · rintro ((⟨j, hz⟩ | ⟨a, hz⟩) | (⟨j, hz⟩ | ⟨a, hz⟩))
    · exact Or.inl ⟨Sum.inl j, hz⟩
    · exact Or.inr ⟨Sum.inl a, hz⟩
    · exact Or.inl ⟨Sum.inr j, hz⟩
    · exact Or.inr ⟨Sum.inr a, hz⟩

/-- A point is a vertex of a union exactly when it is a vertex of both pieces. -/
theorem isVertex_union_iff {P Q : CutPiece I F} (h : P.Fits Q) (z : F) :
    (P.union Q h).IsVertex z ↔ P.IsVertex z ∧ Q.IsVertex z := by
  constructor
  · intro hz
    exact ⟨fun a x hx hxz => hz (Sum.inl a) x hx hxz, fun a x hx hxz => hz (Sum.inr a) x hx hxz⟩
  · rintro ⟨hP, hQ⟩ (a | a) x hx hxz
    · exact hP a x hx hxz
    · exact hQ a x hx hxz

/-- A point which a piece does not cover is a vertex of it. -/
theorem isVertex_of_notMem_carrier {z : F} (hz : z ∉ P.carrier) : P.IsVertex z :=
  fun _ x hx hxz =>
    absurd (mem_carrier_of_mem_edgeSet (P.mem_edgeSet_iff.2 ⟨x, hx, hxz⟩)) hz

end CutPiece

/-- A **cut system** of the surface `F`: a piece which covers exactly the interior of `F`, each
edge being closed in the interior: the limit points of an edge which are not on the edge are
boundary points of `F`.  (For a ray this says that it runs out to the boundary or to an end of
the surface.) -/
structure CutSystem extends CutPiece I F where
  /-- The cells and the edges cover the interior of the surface. -/
  carrier_eq : toCutPiece.carrier = I.interior F
  /-- The edges are closed in the interior of the surface. -/
  closure_edgeSet_subset : ∀ a, closure (toCutPiece.edgeSet a) ⊆ toCutPiece.edgeSet a ∪ I.boundary F

end Skein
