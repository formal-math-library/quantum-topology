/-
The pieces of a cut surface form one surface that is glued along the cuts.
-/
import Canon.Lemmas.Links5.Proofs.StatedCut.Level
import Canon.Lemmas.Links5.Proofs.StatedCut.Sigma
import Canon.Lemmas.Skein.Cut.Basic
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.EdgeInjective
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.Proper

/-!
# The disjoint union of the pieces of a cut surface

A gluing `G` of marked surfaces is given by the projections of its pieces.  Together they are one
map from the disjoint union of the punctured pieces to the punctured surface.

## Main results

* `Links5.isCutMap_proj`: the projection of all pieces cuts the surface along the cuts.
-/

open Set Canon FieldTheoryResults.RTDefect FurtherTheory.Disorientation
open scoped Manifold ContDiff

noncomputable section

namespace Links5

attribute [local instance] sigmaChartedSpace

variable {S : MarkedSurface} {G : SurfaceGluing S}

/-- A boundary edge of the disjoint union lies in one member. -/
theorem mem_connectedComponentIn_boundary_sigma {ι E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : ι → Type*}
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] {i : ι} {x : M i} {z : Σ i, M i}
    (hz : z ∈ connectedComponentIn (I.boundary (Σ i, M i)) ⟨i, x⟩) :
    ∃ y ∈ connectedComponentIn (I.boundary (M i)) x, z = ⟨i, y⟩ := by
  set C := connectedComponentIn (I.boundary (Σ i, M i)) ⟨i, x⟩
  have hx : (⟨i, x⟩ : Σ i, M i) ∈ C :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨z, hz⟩)
  have hsub : C ⊆ range (Sigma.mk i) := isPreconnected_connectedComponentIn.subset_isClopen
    ⟨isClosedMap_sigmaMk.isClosed_range, isOpenMap_sigmaMk.isOpen_range⟩ ⟨_, hx, x, rfl⟩
  obtain ⟨y, rfl⟩ := hsub hz
  have hC : IsPreconnected (Sigma.mk i ⁻¹' C) := by
    rw [← Topology.IsEmbedding.sigmaMk.isInducing.isPreconnected_image,
      image_preimage_eq_of_subset hsub]
    exact isPreconnected_connectedComponentIn
  exact ⟨y, hC.subset_connectedComponentIn hx
    (fun w hw => mk_mem_boundary_iff.1 (connectedComponentIn_subset _ _ hw)) hz, rfl⟩

/-- **The projection of all pieces is a cut.**  For a gluing which is compatible with
triangulations, the disjoint union of the punctured pieces is the punctured surface, cut along the
cuts. -/
theorem isCutMap_proj {T : IdealTriangulation S} {Tp : ∀ k, IdealTriangulation (G.piece k)}
    {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges} (h : G.IsCompatible T Tp π) :
    Skein.IsCutMap (fun z : Σ k, (G.piece k).punctured => G.proj z.1 z.2) G.offCutᶜ := by
  have hW := isWallCurve_offCut_compl G
  have hs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ fun z : Σ k, (G.piece k).punctured => G.proj z.1 z.2 :=
    contMDiff_sigma G.proj_contMDiff
  have hbd : ∀ (k) (x : (G.piece k).punctured),
      (⟨k, x⟩ : Σ k, (G.piece k).punctured) ∈ (𝓡∂ 2).boundary (Σ k, (G.piece k).punctured) ↔
        (𝓡∂ 2).IsBoundaryPoint x := fun _ _ => mk_mem_boundary_iff
  have hint : ∀ z : Σ k, (G.piece k).punctured, G.proj z.1 z.2 ∉ G.offCut →
      z ∈ (𝓡∂ 2).boundary (Σ k, (G.piece k).punctured) := fun z hz => (hbd _ _).2
    (by_contra fun hi => hz (G.proj_mem_offCut_of_isInteriorPoint
      (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 hi)))
  have hcut : ∀ y, y ∉ G.offCut → ∃ c, (y : S.carrier) ∈ (G.cutArc c).inner := fun y hy => by
    simpa [SurfaceGluing.offCut] using hy
  refine ⟨hs, fun ⟨k, x⟩ => ?_, G.isQuotientMap.surjective, G.isClosedMap_proj, hW.isClosed,
    fun z => ⟨fun hz => ⟨hint z hz, disjoint_left.1 hW.disjoint_boundary hz⟩, fun hz hz' =>
      hz.2 (SurfaceGluing.isBoundaryPoint_proj ((hbd _ _).1 hz.1) hz')⟩,
    fun z hz => (hbd _ _).2 (by_contra fun hi =>
      ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (G.isInteriorPoint_proj
        (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 hi)) hz),
    fun x y hxy => or_iff_not_imp_right.2 fun hx => G.injective_off_cut x y hxy
      (not_not.1 hx), fun x y z hxy hyz => ?_, fun ⟨k, x⟩ y hxy hy => ?_⟩
  · have hd := mfderiv_comp x (hs.mdifferentiableAt (x := ⟨k, x⟩) (by simp))
      ((isLocalDiffeomorph_sigmaMk (fun k => (G.piece k).punctured) (𝓡∂ 2) (n := ∞)
        k).contMDiff.mdifferentiableAt (x := x) (by simp))
    rw [mfderiv_sigmaMk] at hd
    exact (hd.trans (ContinuousLinearMap.comp_id _)) ▸
      (G.proj_orientation k x).bijective.injective
  · by_cases hx : G.proj x.1 x.2 ∈ G.offCut
    · exact .inl (G.injective_off_cut x y hxy hx)
    · obtain ⟨a, b, -, hab⟩ := ncard_eq_two.1 (G.fibre_cut _ (hcut _ hx)).1
      have hx' : x ∈ ({a, b} : Set _) := hab ▸ rfl
      have hy' : y ∈ ({a, b} : Set _) := hab ▸ hxy.symm
      have hz' : z ∈ ({a, b} : Set _) := hab ▸ (hxy.trans hyz).symm
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> rcases hz' with rfl | rfl <;>
        simp
  · obtain ⟨y, hy', rfl⟩ := mem_connectedComponentIn_boundary_sigma hy
    by_cases hx : G.proj k x ∈ G.offCut
    · exact G.injective_off_cut ⟨k, x⟩ ⟨k, y⟩ hxy hx
    · exact congrArg (Sigma.mk k) (h.eq_of_sameBoundaryEdge hy' hxy hx)

/-- The boundary points of a piece are those over the boundary and over the cuts. -/
theorem mem_boundary_piece_iff {T : IdealTriangulation S} {Tp : ∀ k, IdealTriangulation (G.piece k)}
    {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges} (h : G.IsCompatible T Tp π)
    {k : Fin G.numPieces} {x : (G.piece k).punctured} :
    x ∈ (𝓡∂ 2).boundary (G.piece k).punctured ↔
      G.proj k x ∈ (𝓡∂ 2).boundary S.punctured ∨ G.proj k x ∈ G.offCutᶜ :=
  (mk_mem_boundary_iff (M := fun k => (G.piece k).punctured)).symm.trans
    ((isCutMap_proj h).mem_boundary_iff ⟨k, x⟩)

end Links5
