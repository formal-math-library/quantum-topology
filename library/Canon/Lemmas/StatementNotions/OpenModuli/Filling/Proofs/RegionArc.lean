/-
Two cusps of one region are the ends of an arc in the region.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Proofs.ExistsStrip
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.CutFilling

/-!
# Arcs in the regions of a cut system

If two cusps are reached from one region between the lifts of the arcs of a cut system, an arc of
the surface off these arcs has a lift that runs from one of them to the other.

## Main results

* `StatementNotions.OpenModuli.IsCuspedCover.exists_strip_of_access`.
-/

open Topology Set FareySet Manifold
open scoped unitInterval ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

variable {S W E X G C ι : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace W] [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  [MulAction G X] {P : Set W} {p : E → {x : W // x ∉ P}} {q : X → W} {e : E → X} {j : S → W}
  {cusp : C → Filter E} {k : X → C}

/-- **Two cusps of one region are the ends of an arc in this region.** -/
theorem IsCuspedCover.exists_strip_of_access [T2Space S] [IsManifold (𝓡∂ 2) ∞ S] [Finite ι]
    [LocallyPathConnectedSpace X] (h : IsCuspedCover (G := G) p q e j cusp k) {κ : ι → Strip S}
    (hκ : IsCutSystem κ) {x y : C} (hxy : x ≠ y) {v w : E} (hv : Access κ p q e j k x v)
    (hw : Access κ p q e j k y w) (hvw : w ∈ connectedComponentIn (offArcs p j κ) v) :
    ∃ (c : Strip S) (f : C(I, X)), range c.arc.1 ⊆ (⋃ i, range (κ i).arc.1)ᶜ ∧
      (∀ t, q (f t) = j (c.arc.1 t)) ∧ k (f 0) = x ∧ k (f 1) = y := by
  have hqc := h.isQuotientCoveringMap.isCoveringMap
  have hj := h.isOpenEmbedding_surface
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) S
  obtain ⟨a, s, hs, hsκ, ha, rfl, hacl⟩ := hv
  obtain ⟨b, t, ht, htκ, hb, rfl, hbcl⟩ := hw
  rw [← connectedComponentIn_eq hvw] at hbcl
  set U := (⋃ i, range (κ i).arc.1)ᶜ
  have hU : IsOpen U := (isClosed_iUnion_of_finite fun i =>
    (isCompact_range (κ i).arc.1.continuous).isClosed).isOpen_compl
  -- a path over the complement of the arcs
  obtain ⟨g, hg⟩ : JoinedIn (q ⁻¹' (j '' U)) a b := by
    have h1 : IsPreconnected (insert a (insert b (e '' connectedComponentIn (offArcs p j κ) v))) :=
      (isPreconnected_connectedComponentIn.image e
        h.isOpenEmbedding.continuous.continuousOn).subset_closure
        ((subset_insert _ _).trans (subset_insert _ _))
        (insert_subset hacl (insert_subset hbcl subset_closure))
    have h2 : insert a (insert b (e '' connectedComponentIn (offArcs p j κ) v)) ⊆
        q ⁻¹' (j '' U) := by
      refine insert_subset ⟨s, hsκ, ha.symm⟩ (insert_subset ⟨t, htκ, hb.symm⟩ ?_)
      rintro _ ⟨u, hu, rfl⟩
      have h2 : u ∈ offArcs p j κ := connectedComponentIn_subset _ _ hu
      rwa [mem_preimage, h.proj_eq]
    have h3 := ((hj.isOpenMap _ hU).preimage hqc.continuous).connectedComponentIn (x := a)
    exact (h3.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2
      (h2 (mem_insert _ _)))).joinedIn _ (mem_connectedComponentIn (h2 (mem_insert _ _))) _
      (h1.subset_connectedComponentIn (mem_insert _ _) h2 (mem_insert_of_mem _ (mem_insert _ _)))
      |>.mono (connectedComponentIn_subset _ _)
  set R := connectedComponentIn U s
  have hgR : ∀ r, q (g r) ∈ j '' R := fun r =>
    subset_image_connectedComponentIn hj.isEmbedding
      (isPreconnected_range (hqc.continuous.comp g.continuous)) (range_subset_iff.2 hg)
      ⟨0, by simp [ha]⟩ (mem_range_self r)
  have htR : t ∈ R := by
    obtain ⟨t', ht', h1⟩ := hgR 1
    rw [g.target, hb] at h1
    exact hj.injective h1 ▸ ht'
  have := hκ.simplyConnected s hsκ
  have hend : ∀ f : C(I, X), (∀ r, q (f r) ∈ j '' R) → f 0 = a → q (f 1) = q b → f 1 = b :=
    fun f hf h0 h1 => by
      simpa using h.apply_one_eq_of_simplyConnected (g := g.toContinuousMap) hf hgR (by simpa)
        (by simpa)
  have hst : s ≠ t := by
    rintro rfl
    exact hxy (congrArg k (hend (.const _ a) (fun r => ⟨s, mem_connectedComponentIn hsκ, ha.symm⟩)
      rfl (ha.trans hb.symm)))
  obtain ⟨c, rfl, rfl, hcR⟩ := exists_strip_of_isPreconnected hU.connectedComponentIn
    isPreconnected_connectedComponentIn (mem_connectedComponentIn hsκ) htR hs ht hst
  have hcR : ∀ r, c.arc.1 r ∈ R := fun r => hcR (mem_range_self _)
  obtain ⟨f, hf, hf0⟩ := hqc.exists_path_lifts
    ⟨fun r => j (c.arc.1 r), hj.continuous.comp c.arc.1.continuous⟩ a ha.symm
  have hfq : ∀ r, q (f r) = j (c.arc.1 r) := congrFun hf
  refine ⟨c, f, range_subset_iff.2 fun r => connectedComponentIn_subset _ _ (hcR r), hfq,
    by rw [hf0], congrArg k (hend f (fun r => ⟨_, hcR r, (hfq r).symm⟩) hf0 ?_)⟩
  exact (hfq 1).trans hb.symm

end StatementNotions.OpenModuli
