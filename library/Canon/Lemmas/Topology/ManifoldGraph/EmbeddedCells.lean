import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Topology.ManifoldGraph.Support

/-!
# Where an embedding of graphs sends vertices, edges and circles

An embedding of a graph in a manifold into another one is open off the external vertices, so it
carries a star of arcs of the first graph to a star of as many arcs of the second.  Hence internal
vertices go to vertices of the same valency, and each edge goes into one edge or one circle.

## Main results

* `ManifoldGraph.Embedding.hasStarAt`: an embedding carries stars to stars.
* `ManifoldGraph.Embedding.valence_eq`: internal vertices go to vertices of the same valency.
* `ManifoldGraph.Embedding.exists_image_path_subset`: edges go into edges or circles.
-/

open Set Topology
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H₁ H₂ : Type*}
  [TopologicalSpace H₁] [TopologicalSpace H₂] {I₁ : ModelWithCorners ℝ E H₁}
  {I₂ : ModelWithCorners ℝ E H₂} {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₁ ∞ M₁] [IsManifold I₂ ∞ M₂]

/-- A smooth embedding carries smooth embedded arcs to smooth embedded arcs. -/
theorem Manifold.IsSmoothArcOn.comp_isSmoothEmbedding {f : M₁ → M₂}
    (hf : IsSmoothEmbedding I₁ I₂ ∞ f) {γ : ℝ → M₁} {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    (h : IsSmoothArcOn I₁ γ J) : IsSmoothArcOn I₂ (f ∘ γ) J := by
  refine ⟨hf.contMDiff.comp_contMDiffOn h.1, fun t ht h0 => h.2.1 t ht ?_,
    hf.isEmbedding.comp h.2.2⟩
  rw [mfderiv_comp_mfderivWithin t ((hf.contMDiff _).mdifferentiableAt (by simp))
    ((h.1 t ht).mdifferentiableWithinAt (by simp)) (hJ t ht).uniqueMDiffWithinAt] at h0
  exact ContinuousLinearMap.ext fun v =>
    (hf.isImmersion.isImmersionAt (γ t)).mfderiv_injective (by simp)
      ((DFunLike.congr_fun h0 v).trans (map_zero _).symm)

namespace ManifoldGraph.Embedding

open Manifold

variable {Γ₁ : ManifoldGraph I₁ M₁} {Γ₂ : ManifoldGraph I₂ M₂} [T2Space M₂]

/-- An embedding carries a star of arcs of the first graph, off its external vertices, to a star
of as many arcs of the second graph. -/
theorem hasStarAt (e : Γ₁.Embedding Γ₂) {V : Set M₁} {x : M₁} {n : ℕ} (hx : x ∈ Γ₁.support)
    (hx' : x ∉ Γ₁.extVertices) (h : HasStarAt I₁ Γ₁.support V x n) :
    HasStarAt I₂ Γ₂.support ∅ (e.toFun x) n := by
  have he := e.isSmoothEmbedding.isEmbedding
  have : T2Space M₁ := he.t2Space
  obtain ⟨γ, hγ, hd, hn, hs⟩ := h
  refine ⟨fun i => e.toFun ∘ γ i, fun i => ⟨congrArg e.toFun (hγ i).1,
    (hγ i).2.comp_isSmoothEmbedding e.isSmoothEmbedding (uniqueDiffOn_Icc zero_lt_one)⟩,
    fun i j hij => ?_, ?_, ?_⟩
  · rw [image_comp, image_comp, ← image_inter he.injective, hd i j hij, image_singleton]
  · have hA := (e.isOpenMap.image_mem_nhds (x := ⟨x, hx, hx'⟩)
      (preimage_coe_mem_nhds_subtype.2 (nhdsWithin_mono _ sdiff_subset hn)))
    refine preimage_coe_mem_nhds_subtype.1 (Filter.mem_of_superset hA ?_)
    rintro _ ⟨y, hy, rfl⟩
    rcases hy with hy | hy
    · exact .inl (congrArg e.toFun hy)
    · obtain ⟨i, t, ht, hy⟩ := mem_iUnion.1 hy
      exact .inr (mem_iUnion.2 ⟨i, t, ht, congrArg e.toFun hy⟩)
  · rintro y ⟨hy, hyx⟩
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hy
    exact ⟨e.mapsTo (hs ⟨mem_iUnion.2 ⟨i, t, ht, rfl⟩, fun h => hyx (congrArg e.toFun h)⟩).1,
      notMem_empty _⟩

/-- An embedding carries the points of the first graph that are no vertices to such points of the
second. -/
theorem notMem_V (e : Γ₁.Embedding Γ₂) {x : M₁} (hx : x ∈ Γ₁.support) (hV : x ∉ Γ₁.V) :
    e.toFun x ∉ Γ₂.V := fun h => by
  have : T2Space M₁ := e.isSmoothEmbedding.isEmbedding.t2Space
  refine Γ₂.valence_ne_two _ h ((hasStarAt_empty (Γ₂.hasStarAt_valence h)).unique
    (e.hasStarAt hx (fun h => hV h.1) ((Γ₁.isCurveAt_of_notMem hx hV).hasStarAt_two
      (Γ₁.finite_V.subset sdiff_subset).isClosed)))

/-- An embedding carries each internal vertex to a vertex of the same valency. -/
theorem valence_eq (e : Γ₁.Embedding Γ₂) {v : M₁} (hv : v ∈ Γ₁.V) (hb : v ∉ I₁.boundary M₁) :
    e.toFun v ∈ Γ₂.V ∧ Γ₂.valence (e.toFun v) = Γ₁.valence v := by
  have : T2Space M₁ := e.isSmoothEmbedding.isEmbedding.t2Space
  have h := e.hasStarAt (.inl hv) (fun h => hb h.2) (Γ₁.hasStarAt_valence hv)
  have hV : e.toFun v ∈ Γ₂.V := by
    by_contra hV
    exact Γ₁.valence_ne_two v hv (h.unique (hasStarAt_empty
      ((Γ₂.isCurveAt_of_notMem (e.mapsTo (.inl hv)) hV).hasStarAt_two
        (Γ₂.finite_V.subset sdiff_subset).isClosed)))
  exact ⟨hV, (hasStarAt_empty (Γ₂.hasStarAt_valence hV)).unique h⟩

/-- **Edges go into edges or circles.**  An embedding carries each edge and each circle of the
first graph into one edge or one circle of the second. -/
theorem exists_image_path_subset (e : Γ₁.Embedding Γ₂) (c : Fin Γ₁.nE ⊕ Fin Γ₁.nC) :
    ∃ c', e.toFun '' (Γ₁.path c '' Γ₁.dom c) ⊆ Γ₂.path c' '' Γ₂.dom c' := by
  have he := e.isSmoothEmbedding.isEmbedding
  have : T2Space M₁ := he.t2Space
  obtain ⟨c', hc'⟩ := exists_subset_image_cellInterior (Γ := Γ₂)
    ((Γ₁.isConnected_image_cellInterior c).image _ he.continuous.continuousOn) (by
      rintro _ ⟨x, hx, rfl⟩
      have hx' := Γ₁.support_sdiff_V.superset (mem_iUnion.2 ⟨c, hx⟩)
      exact ⟨e.mapsTo hx'.1, e.notMem_V hx'.1 hx'.2⟩)
  refine ⟨c', ?_⟩
  rw [← closure_image_cellInterior, ← closure_image_cellInterior]
  exact (image_closure_subset_closure_image he.continuous).trans (closure_mono hc')

end ManifoldGraph.Embedding
