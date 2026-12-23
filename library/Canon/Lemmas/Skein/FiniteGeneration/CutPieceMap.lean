/-
Transport of a piece of a cut system along an injective map of surfaces.
-/
import Canon.Lemmas.Skein.FiniteGeneration.CutSystem

/-!
# Transport of pieces of cut systems

A piece of a cut system of a surface `F` is carried to a surface `F'` by an injective map
`j : F → F'` which is a local diffeomorphism at the points of the charts of the piece: the new
charts are the old ones followed by `j`.  This is how the pieces of two bordisms are placed in
their gluing, and how a piece is carried along a diffeomorphism.

## Main definitions and results

* `Skein.IsPlaneChart.comp_left`: a plane chart followed by such a map is a plane chart.
* `Skein.CutPiece.map`: the transported piece.
* `Skein.CutPiece.carrier_map`: it covers the image of what the piece covers.
* `Skein.CutPiece.isVertex_map_iff`: its vertices in the image are the images of the vertices.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F']

/-- A plane chart followed by an injective map which is a local diffeomorphism at the points of
the chart is a plane chart. -/
theorem IsPlaneChart.comp_left {ε : ℝ × ℝ → F} (hε : IsPlaneChart I ε) {j : F → F'}
    (hj : Injective j) (hloc : ∀ p, IsLocalDiffeomorphAt I I' ∞ j (ε p)) :
    IsPlaneChart I' (j ∘ ε) :=
  ⟨hj.comp hε.1, fun p => (hε.2 p).comp I' F' (hloc p)⟩

namespace CutPiece

/-- **Transport of a piece** along an injective map `j` which is a local diffeomorphism at the
points of the charts of the cells and of the edges: the same cells and edges, with the charts
followed by `j`. -/
def map (P : CutPiece I F) (j : F → F') (hj : Injective j)
    (hcell : ∀ i p, IsLocalDiffeomorphAt I I' ∞ j (P.cell i p))
    (hedge : ∀ a p, IsLocalDiffeomorphAt I I' ∞ j (P.edge a p)) : CutPiece I' F' where
  Cell := P.Cell
  Edge := P.Edge
  cell i := j ∘ P.cell i
  edge a := j ∘ P.edge a
  ray := P.ray
  isPlaneChart_cell i := (P.isPlaneChart_cell i).comp_left hj (hcell i)
  isPlaneChart_edge a := (P.isPlaneChart_edge a).comp_left hj (hedge a)
  disjoint_cell i i' hii' := by
    rw [range_comp, range_comp]
    exact (disjoint_image_iff hj).2 (P.disjoint_cell i i' hii')
  disjoint_cell_edge i a := by
    rw [range_comp, image_comp]
    exact (disjoint_image_iff hj).2 (P.disjoint_cell_edge i a)
  mem_edgeEnds_of_edge_eq a b hab x hx x' hx' hxx' :=
    P.mem_edgeEnds_of_edge_eq a b hab x hx x' hx' (hj hxx')

variable (P : CutPiece I F) (j : F → F') (hj : Injective j)
  (hcell : ∀ i p, IsLocalDiffeomorphAt I I' ∞ j (P.cell i p))
  (hedge : ∀ a p, IsLocalDiffeomorphAt I I' ∞ j (P.edge a p))

/-- The cells of a transported piece are the images of the cells. -/
theorem range_cell_map (i : P.Cell) :
    range ((P.map j hj hcell hedge).cell i) = j '' range (P.cell i) :=
  range_comp j (P.cell i)

/-- The edges of a transported piece are the images of the edges. -/
theorem edgeSet_map (a : P.Edge) :
    (P.map j hj hcell hedge).edgeSet a = j '' P.edgeSet a :=
  image_comp j (P.edge a) _

/-- A transported piece covers the image of what the piece covers. -/
theorem carrier_map : (P.map j hj hcell hedge).carrier = j '' P.carrier := by
  unfold carrier
  rw [image_union, image_iUnion, image_iUnion]
  congr 1
  · exact iUnion_congr fun i => P.range_cell_map j hj hcell hedge i
  · exact iUnion_congr fun a => P.edgeSet_map j hj hcell hedge a

/-- The image of a point is a vertex of the transported piece exactly when the point is a vertex
of the piece. -/
theorem isVertex_map_iff (z : F) : (P.map j hj hcell hedge).IsVertex (j z) ↔ P.IsVertex z := by
  constructor
  · intro h a x hx hxz
    exact h a x hx (congrArg j hxz)
  · intro h a x hx hxz
    exact h a x hx (hj hxz)

end CutPiece

end Skein
