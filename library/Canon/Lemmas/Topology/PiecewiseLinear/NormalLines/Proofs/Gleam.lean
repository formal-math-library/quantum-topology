/-
Gleams are sums of indices of line fields in normal plane bundles.
-/
import Canon.Lemmas.FurtherTheory.RegionGleam.GleamIndependence
import Canon.Lemmas.FurtherTheory.RegionGleam.MobiusIndependence
import Canon.Lemmas.HandleCalculus.LineField.Proofs.SheetChart
import Canon.Lemmas.Links3.Topology.NestedContinua
import Canon.Lemmas.Topology.PiecewiseLinear.NormalLines.Proofs.Index
import Canon.Lemmas.Topology.PiecewiseLinear.NormalLines.Proofs.Mobius

/-!
# Gleams from normal line fields

The pairs of opposite short vectors in the lines of a normal line field are a line field in the
sense of the gleam.  So the gleam of a region is the sum of the indices of the line field, and the
number `z` of the region counts the boundary circles over which the lines form a Möbius band.

## Main results

* `Geometry.SimplicialComplex.IsNormalLineField.exists_regionLineField`: the pairs.
* `Geometry.SimplicialComplex.RegionLineField.gleam_eq_sum_lineIndex`: the gleam and the number.
-/

noncomputable section

open Set Topology Filter Bundle HandleCalculus.LineField

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {k : ℕ}
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X D : Set E}
  {C : SimplicialComplex ℝ (Fin k → ℝ)} {f : (Fin k → ℝ) → E} {V : C.space → Type*}
  [TopologicalSpace (TotalSpace ℂ V)] [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
  [∀ y, TopologicalSpace (V y)] {Φ : TotalSpace ℂ V → E} {ℓ : ∀ y, Submodule ℝ (V y)}
  {S : Finset (Fin k → ℝ)} {i : (Fin k → ℝ) → ℝ} [FiberBundle ℂ V] [VectorBundle ℝ ℂ V]

/-- The pairs of opposite short vectors in the lines of a normal line field have its indices and its
Möbius bands. -/
theorem IsNormalLineField.exists_regionLineField (h : IsNormalLineField ω X f Φ ℓ S i)
    (hC : IsCutSurface X D C f) (hXW : X ⊆ W.space) (hfX : MapsTo f C.space X) :
    ∃ L : RegionLineField ω X D, L.gleam = ∑ y ∈ S, i y ∧
      L.mobiusCount = {K | (∃ y ∈ (C.boundary 2).space,
        K = connectedComponentIn (C.boundary 2).space y) ∧ IsMobiusAlong ℓ K}.ncard := by
  have hcomp : IsCompact C.space := hC.manifold.1.isCompact_biUnion fun t _ =>
    t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hB : IsCompact (C.boundary 2).space :=
    (hC.manifold.1.subset fun r hr => hr.1).isCompact_biUnion fun t _ =>
      t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have : CompactSpace C.space := isCompact_iff_compactSpace.1 hcomp
  obtain ⟨G, hGc, hG, hG0⟩ := exists_fibreNorm (F := ℂ) (V := V)
  let L : RegionLineField ω X D :=
    { ambientDim := k
      surface := C
      map := f
      singular := S
      pair := linePair Φ G ℓ
      index := i
      surface_manifold := hC.manifold
      map_isPL := hC.isPL
      map_immersive := hC.immersive
      map_interior := hC.interior
      map_boundary := hC.boundary
      singular_interior := h.singular_interior
      isPushOffAt := fun y hy hyS => h.isPushOffAt hC hXW hfX hGc hG hG0 (y := ⟨y, hy⟩) hyS
      hasIndexAt := fun y hy => by
        have hyC : y ∈ C.space := (h.singular_interior hy).1
        refine (h.index ⟨y, hyC⟩ hy).hasIndexAt (h.tube _) (h.map_zero _) hfX (fun z hz => ?_) hGc
          hG hG0
        obtain ⟨v, U, hU, -, hv⟩ := h.line z hz
        exact ⟨v z, hv z (mem_of_mem_nhds hU)⟩ }
  refine ⟨L, rfl, congrArg Set.ncard (Set.ext fun K => and_congr_right fun ⟨y, _, hK⟩ => ?_)⟩
  have hKB : K ⊆ (C.boundary 2).space := hK ▸ connectedComponentIn_subset _ _
  exact not_iff_comm.1 (h.exists_selection_iff hGc hG hG0 (K := K)
    (hB.of_isClosed_subset (hK ▸ Published3.isClosed_connectedComponentIn hB.isClosed y) hKB)
    (hKB.trans IsCutSurface.boundary_subset)
      fun z hz hzS => (h.singular_interior hzS).2 (hKB hz)).symm

/-- **The gleam is the sum of the indices of a line field in the normal plane bundle**, and the
number `z` counts the boundary circles over which the lines form a Möbius band. -/
theorem RegionLineField.gleam_eq_sum_lineIndex {x₀ : E}
    (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (hX : IsFlatSimpleSubpolyhedron X W.space) (hC : IsCutSurface X (regionAt X x₀) C f)
    (h : IsNormalLineField ω X f Φ ℓ S i) (L : RegionLineField ω X (regionAt X x₀)) :
    L.gleam = ∑ y ∈ S, i y ∧
      L.mobiusCount = {K | (∃ y ∈ (C.boundary 2).space,
        K = connectedComponentIn (C.boundary 2).space y) ∧ IsMobiusAlong ℓ K}.ncard := by
  have hXW : X ⊆ W.space := fun e he => by
    obtain ⟨g, -, -, -, hg0, hgW, -, -⟩ := hX.2 e he
    exact hg0 ▸ hgW (mem_image_of_mem g (by simp))
  obtain ⟨L', h1, h2⟩ := h.exists_regionLineField hC hXW fun z hz => map_mem_of_mem_space hC hz
  exact ⟨(FurtherTheory.RegionGleam.gleam_eq hW hX L L').trans h1,
    (FurtherTheory.RegionGleam.mobiusCount_eq hW hX L L').trans h2⟩

end Geometry.SimplicialComplex

end
