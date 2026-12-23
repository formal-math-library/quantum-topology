/-
Pieces of cut systems in open parts of a surface; cut systems of closed surfaces.
-/
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Canon.Lemmas.Skein.FiniteGeneration.CutTransport

/-!
# Pieces of cut systems in an open part of a surface

A piece of a cut system of a surface `F` all of whose charts take their values in an open subset
`U` of `F` is a piece of `U`, with the same cells and edges.  This is how the cut system of a
compact surface with boundary, a bordism, is handed to an open part of a surface of finite type.
A compact surface without boundary is itself a bordism between empty manifolds, and a cut system
of that bordism is a cut system of the surface.

## Main definitions

* `Skein.CutPiece.restrictOpens P U hcell hedge`: a piece of a cut system of `F` whose charts
  take their values in the open subset `U`, as a piece of `U`.
* `Skein.CutSystem.ofClosed C`: a cut system of the bordism of a closed surface, as a cut system
  of the surface.

## Main results

* `Skein.IsPlaneChart.codRestrict`: a plane chart with values in an open subset is a plane chart
  of the open subset.
* `Skein.CutPiece.carrier_restrictOpens`: the part of the open subset covered by a restricted
  piece.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- A plane chart of a surface all of whose values lie in an open subset is a plane chart of the
open subset. -/
theorem IsPlaneChart.codRestrict {ε : ℝ × ℝ → F} (hε : IsPlaneChart I ε) (U : Opens F)
    (hU : ∀ p, ε p ∈ U) : IsPlaneChart I fun p => (⟨ε p, hU p⟩ : U) :=
  ⟨fun _ _ h => hε.1 (congrArg Subtype.val h),
    Manifold.isLocalDiffeomorph_codRestrict_opens hε.2 U hU⟩

namespace CutPiece

/-- **A piece of a cut system inside an open subset.**  A piece of a cut system of the surface
`F` all of whose charts take their values in the open subset `U`, as a piece of a cut system of
`U`: the same cells and edges, with the same charts. -/
def restrictOpens (P : CutPiece I F) (U : Opens F) (hcell : ∀ j p, P.cell j p ∈ U)
    (hedge : ∀ a p, P.edge a p ∈ U) : CutPiece I U where
  Cell := P.Cell
  Edge := P.Edge
  cell j p := ⟨P.cell j p, hcell j p⟩
  edge a p := ⟨P.edge a p, hedge a p⟩
  ray := P.ray
  isPlaneChart_cell j := (P.isPlaneChart_cell j).codRestrict U (hcell j)
  isPlaneChart_edge a := (P.isPlaneChart_edge a).codRestrict U (hedge a)
  disjoint_cell i j hij := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact disjoint_left.1 (P.disjoint_cell i j hij) ⟨p, rfl⟩ ⟨q, congrArg Subtype.val hq⟩
  disjoint_cell_edge j a := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq, hqp⟩
    exact disjoint_left.1 (P.disjoint_cell_edge j a) ⟨p, rfl⟩ ⟨q, hq, congrArg Subtype.val hqp⟩
  mem_edgeEnds_of_edge_eq a b hab x hx x' hx' h :=
    P.mem_edgeEnds_of_edge_eq a b hab x hx x' hx' (congrArg Subtype.val h)

variable (P : CutPiece I F) (U : Opens F) (hcell : ∀ j p, P.cell j p ∈ U)
  (hedge : ∀ a p, P.edge a p ∈ U)

/-- The restricted piece covers what the piece covers. -/
theorem carrier_restrictOpens :
    (P.restrictOpens U hcell hedge).carrier = Subtype.val ⁻¹' P.carrier := by
  ext z
  simp only [carrier, mem_union, mem_iUnion, mem_preimage]
  constructor
  · rintro (⟨j, p, rfl⟩ | ⟨a, q, hq, rfl⟩)
    · exact Or.inl ⟨j, p, rfl⟩
    · exact Or.inr ⟨a, q, hq, rfl⟩
  · rintro (⟨j, p, hp⟩ | ⟨a, q, hq, hqz⟩)
    · exact Or.inl ⟨j, p, Subtype.ext hp⟩
    · exact Or.inr ⟨a, q, hq, Subtype.ext hqz⟩

end CutPiece

/-- **Closed surfaces.**  A compact Hausdorff oriented surface `X` without boundary, charted over
the half-plane, is the bordism `BordismB.ofClosed X o` between two empty one-manifolds, and a cut
system of this bordism is a cut system of the surface. -/
def CutSystem.ofClosed {M N : BordismB.ClosedOrientedManifold 1} [IsEmpty M.carrier]
    [IsEmpty N.carrier] {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) ∞ X]
    [BoundarylessManifold (𝓡∂ 2) X] {o : Manifold.Orientation (𝓡∂ 2) X}
    (C : CutSystem (𝓡∂ 2) (BordismB.ofClosed (M := M) (N := N) X o).carrier) :
    CutSystem (𝓡∂ 2) X :=
  C

end Skein
