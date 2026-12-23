import Canon.Other.Proofs.Lemmas.Knot.SphereThree
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Sides

/-!
# A side in space as a side in the sphere

A closed surface in space leaves a connected neighbourhood of infinity to one of its two sides.
With the pole added to that one, a side in space becomes a side in the sphere.

## Main results

* `LayerCollar.exists_sphereSide`.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [CompactSpace F]

/-- A side of a collar in space extends to a side of the collar in the sphere. -/
theorem LayerCollar.exists_sphereSide (c : LayerCollar F) {U : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsSideCollar c.toFun U) :
    ∃ V : Set SphereThree, IsSideCollar (toSphereThree ∘ c.toFun) V ∧
      toSphereThree '' U ⊆ V ∧ toSphereThree '' (closure U)ᶜ ⊆ (closure V)ᶜ := by
  have he := isOpenEmbedding_toSphereThree
  have hinj := toSphereThree_injective
  have hl : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (toSphereThree ∘ c.toFun) := fun z =>
    (c.isLocalDiffeomorph z).comp _ _ (CircleSurgery.isLocalDiffeomorphAt_toSphereThree _)
  -- it is enough to find a side whose frontier and trace in space are right
  suffices ∃ V : Set SphereThree, IsOpen V ∧ (∀ x, toSphereThree x ∈ V ↔ x ∈ U) ∧
      frontier V = toSphereThree '' frontier U by
    obtain ⟨V, hV, hVU, hfr⟩ := this
    refine ⟨V, ⟨hl, hinj.comp c.injective, fun p t => (hVU _).trans (h.mem_iff p t), hV, ?_⟩,
      image_subset_iff.2 fun x hx => (hVU x).2 hx, ?_⟩
    · rw [hfr, h.frontier_eq, ← image_comp]
    · rintro _ ⟨x, hx, rfl⟩ hcl
      refine hx ?_
      rw [closure_eq_self_union_frontier, hfr] at hcl
      rcases hcl with hcl | hcl
      · exact subset_closure ((hVU x).1 hcl)
      · exact frontier_subset_closure (hinj.mem_set_image.1 hcl)
  -- the exterior of a ball round the surface lies on one side
  obtain ⟨R, hR⟩ := (((isCompact_univ.prod isCompact_singleton).image
    c.isLocalDiffeomorph.contMDiff.continuous).isBounded.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin 3)) :
    ∃ R, c.toFun '' (univ ×ˢ {(0 : ℝ)}) ⊆ Metric.closedBall 0 R)
  set R' := max R 1
  have hE : IsPreconnected (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R')ᶜ := by
    have e : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R')ᶜ =
        (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.1 • p.2) '' (Ioi R' ×ˢ Metric.sphere 0 1) := by
      ext x
      simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, mem_image,
        mem_prod, mem_Ioi, mem_sphere_zero_iff_norm, Prod.exists]
      constructor
      · intro hx
        have h0 : (0 : ℝ) < ‖x‖ := lt_of_le_of_lt (zero_le_one.trans (le_max_right R 1)) hx
        exact ⟨‖x‖, ‖x‖⁻¹ • x, ⟨hx, by simp [norm_smul, h0.ne']⟩, by simp [smul_smul, h0.ne']⟩
      · rintro ⟨r, v, ⟨hr, hv⟩, rfl⟩
        have h0 : (0 : ℝ) < r := lt_of_le_of_lt (zero_le_one.trans (le_max_right R 1)) hr
        simp [norm_smul, hv, abs_of_pos h0, hr]
    rw [e]
    exact ((isPreconnected_Ioi).prod (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _
        zero_le_one).isPreconnected).image _ (continuous_fst.smul continuous_snd).continuousOn
  have hsub : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R')ᶜ ⊆ U ∪ (closure U)ᶜ := by
    intro x hx
    by_cases hc : x ∈ closure U
    · rw [closure_eq_self_union_frontier, h.frontier_eq] at hc
      exact .inl (hc.resolve_right fun hc =>
        hx (Metric.closedBall_subset_closedBall (le_max_left _ _) (hR hc)))
    · exact .inr hc
  rcases hE.subset_or_subset h.isOpen isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) hsub with hin | hout
  · -- infinity is below
    have hK : IsCompact Uᶜ := (isCompact_closedBall 0 R').of_isClosed_subset h.isOpen.isClosed_compl
      (compl_subset_comm.1 hin)
    refine ⟨(toSphereThree '' Uᶜ)ᶜ, (hK.image continuous_toSphereThree).isClosed.isOpen_compl,
      fun x => by simp [hinj.mem_set_image], ?_⟩
    have hi : interior (toSphereThree '' Uᶜ) = toSphereThree '' interior Uᶜ := by
      refine Subset.antisymm (fun y hy => ?_) (interior_maximal (image_mono interior_subset)
        (he.isOpenMap _ isOpen_interior))
      obtain ⟨x, -, rfl⟩ := interior_subset hy
      refine ⟨x, ?_, rfl⟩
      have hx : x ∈ interior (toSphereThree ⁻¹' (toSphereThree '' Uᶜ)) :=
        preimage_interior_subset_interior_preimage continuous_toSphereThree hy
      rwa [hinj.preimage_image] at hx
    rw [frontier_compl, frontier, (hK.image continuous_toSphereThree).isClosed.closure_eq, hi,
      ← image_sdiff hinj, ← frontier_compl U, frontier, h.isOpen.isClosed_compl.closure_eq]
  · -- infinity is above
    have hK : IsCompact (closure U) := (isCompact_closedBall 0 R').of_isClosed_subset
      isClosed_closure (compl_subset_compl.1 hout)
    refine ⟨toSphereThree '' U, he.isOpenMap _ h.isOpen, fun x => hinj.mem_set_image, ?_⟩
    have hcl : closure (toSphereThree '' U) = toSphereThree '' closure U := by
      refine Subset.antisymm ?_ (image_closure_subset_closure_image continuous_toSphereThree)
      exact closure_minimal (image_mono subset_closure)
        (hK.image continuous_toSphereThree).isClosed
    rw [(he.isOpenMap _ h.isOpen).frontier_eq, hcl, h.isOpen.frontier_eq, image_sdiff hinj]

end Canon
