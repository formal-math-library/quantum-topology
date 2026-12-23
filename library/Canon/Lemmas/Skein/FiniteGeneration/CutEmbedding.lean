/-
A cut system of a compact surface with boundary, pushed along an embedding to the open image of
its interior.
-/
import Canon.Lemmas.Skein.FiniteGeneration.CutInterior

/-!
# The cut system of an embedded compact piece

A compact piece of a surface `F'` is often given as the image of a compact surface with boundary
`F` under a continuous injective map `e : F → F'` which is a local diffeomorphism at the interior
points of `F`; for instance `F` is a bordism whose end circles are sent to curves in `F'`.  The
image `U` of the interior of `F` is then an open subset of `F'`, and a cut system of `F` gives a
cut system of `U`: the charts of the cells and of the edges are followed by `e`.

## Main definitions

* `Skein.CutPiece.mapOpens`: the transport of a piece of a cut system along an injective map,
  as a piece of a cut system of an open subset which contains the images of its charts.
* `Skein.CutSystem.mapOpens C e he hinj hloc U hU`: the cut system of the open subset
  `U = e '' I.interior F` of `F'` obtained from the cut system `C` of `F`.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F']

namespace CutPiece

/-- **Transport of a piece into an open subset.**  A piece of a cut system of `F` is carried
along an injective map `e : F → F'` which is a local diffeomorphism at the points of its charts
to a piece of a cut system of an open subset `U` of `F'` which contains the images of the
charts. -/
def mapOpens (P : CutPiece I F) (e : F → F') (hinj : Injective e)
    (hcell : ∀ i p, IsLocalDiffeomorphAt I I' ∞ e (P.cell i p))
    (hedge : ∀ a p, IsLocalDiffeomorphAt I I' ∞ e (P.edge a p)) (U : Opens F')
    (hcellU : ∀ i p, e (P.cell i p) ∈ U) (hedgeU : ∀ a p, e (P.edge a p) ∈ U) :
    CutPiece I' U :=
  (P.map e hinj hcell hedge).restrictOpens U hcellU hedgeU

variable (P : CutPiece I F) (e : F → F') (hinj : Injective e)
  (hcell : ∀ i p, IsLocalDiffeomorphAt I I' ∞ e (P.cell i p))
  (hedge : ∀ a p, IsLocalDiffeomorphAt I I' ∞ e (P.edge a p)) (U : Opens F')
  (hcellU : ∀ i p, e (P.cell i p) ∈ U) (hedgeU : ∀ a p, e (P.edge a p) ∈ U)

/-- The edges of a piece transported into an open subset are the images of the edges. -/
theorem edgeSet_mapOpens (a : (P.mapOpens e hinj hcell hedge U hcellU hedgeU).Edge) :
    (P.mapOpens e hinj hcell hedge U hcellU hedgeU).edgeSet a =
      Subtype.val ⁻¹' (e '' P.edgeSet a) := by
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨P.edge a q, ⟨q, hq, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, hqz⟩
    exact ⟨q, hq, Subtype.ext hqz⟩

/-- A piece transported into an open subset covers the image of what the piece covers. -/
theorem carrier_mapOpens :
    (P.mapOpens e hinj hcell hedge U hcellU hedgeU).carrier =
      Subtype.val ⁻¹' (e '' P.carrier) :=
  (carrier_restrictOpens (P.map e hinj hcell hedge) U hcellU hedgeU).trans
    (congrArg _ (carrier_map P e hinj hcell hedge))

end CutPiece

/-- **The cut system of an embedded compact piece.**  Let `e` be a continuous injective map of
a compact surface `F` into a Hausdorff surface `F'` which is a local diffeomorphism at the
interior points of `F`, and let `U` be the image of the interior of `F`, an open subset of `F'`.
A cut system of `F` gives a cut system of `U`: the same cells and edges, with the charts
followed by `e`.  The edges are closed in `U` because their limit points in `F` off the edges
are boundary points, which `e` sends outside `U`. -/
def CutSystem.mapOpens [CompactSpace F] [T2Space F'] (C : CutSystem I F) (e : F → F')
    (he : Continuous e) (hinj : Injective e)
    (hloc : ∀ x, I.IsInteriorPoint x → IsLocalDiffeomorphAt I I' ∞ e x) (U : Opens F')
    (hU : e '' I.interior F = U) : CutSystem I' U where
  toCutPiece := C.toCutPiece.mapOpens e hinj
    (fun j p => hloc _ ((C.isPlaneChart_cell j).isInteriorPoint p))
    (fun a p => hloc _ ((C.isPlaneChart_edge a).isInteriorPoint p)) U
    (fun j p => (hU ▸ mem_image_of_mem e ((C.isPlaneChart_cell j).isInteriorPoint p) :
      e (C.cell j p) ∈ (U : Set F')))
    (fun a p => (hU ▸ mem_image_of_mem e ((C.isPlaneChart_edge a).isInteriorPoint p) :
      e (C.edge a p) ∈ (U : Set F')))
  carrier_eq := by
    rw [CutPiece.carrier_mapOpens, C.carrier_eq, I'.interior_open]
    ext z
    constructor
    · rintro ⟨x, hx, hxz⟩
      change I'.IsInteriorPoint (z : F')
      rw [← hxz]
      exact ((hloc x hx).isInteriorPoint_iff (by simp)).1 hx
    · intro _
      have hz : (z : F') ∈ e '' I.interior F := hU ▸ z.2
      exact hz
  closure_edgeSet_subset a := by
    rw [CutPiece.edgeSet_mapOpens]
    refine subset_union_of_subset_left ?_ _
    have h3 : closure (e '' C.toCutPiece.edgeSet a) ⊆ e '' closure (C.toCutPiece.edgeSet a) :=
      closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image he).isClosed
    intro z hz
    obtain ⟨x, hx, hxz⟩ := h3 (continuous_subtype_val.closure_preimage_subset _ hz)
    rcases C.closure_edgeSet_subset a hx with hx' | hx'
    · exact ⟨x, hx', hxz⟩
    · exfalso
      have hzU : (z : F') ∈ e '' I.interior F := hU ▸ z.2
      obtain ⟨x', hx'', hx'z⟩ := hzU
      obtain rfl : x' = x := hinj (hx'z.trans hxz.symm)
      exact disjoint_left.1 I.disjoint_interior_boundary hx'' hx'

end Skein
