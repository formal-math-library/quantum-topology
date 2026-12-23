import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgerySublink

/-!
# Surgeries with disjoint supports

Two surgeries that give a manifold back, each by a map which is the identity outside a closed set
that contains its tubes, combine when these closed sets are disjoint. The manifold may have
boundary.

## Main results

* `Canon.IsFramedSurgeryGluing.combine_of_disjoint`
-/

noncomputable section

open Set Topology Filter Module
open scoped Manifold ContDiff

namespace Canon.IsFramedSurgeryGluing

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold J ∞ M] {o : ManifoldOrientation J M}
  {κ μ ι : Type*} {τ σ : κ → Circle × ℂ → M} {τ' σ' : μ → Circle × ℂ → M} {ψ φ : M → M}
  {K K' : Set M}

/-- The new tubes of a surgery lie in a closed set that contains the old ones and supports the
gluing map. -/
theorem newTube_mem_of_fixed (g : IsFramedSurgeryGluing o o τ σ ψ) (hK : IsClosed K)
    (hτ : ∀ i, range (τ i) ⊆ K) (hfix : ∀ x ∉ K, ψ x = x) (i : κ) (q : Circle × ℂ) :
    σ i q ∈ K := by
  have hdense : Dense {q : Circle × ℂ | q.2 ≠ 0} :=
    (dense_univ.prod (dense_compl_singleton (0 : ℂ))).mono fun q hq => hq.2
  have hclosed : IsClosed (σ i ⁻¹' K) := hK.preimage (g.newTube_isOpenEmbedding i).continuous
  refine (hclosed.closure_subset_iff.2 ?_ :) (hdense q)
  intro p (hp : p.2 ≠ 0)
  set x := τ i (exchangeCircles p) with hx
  have hxU : x ∈ (⋃ j, coreCircle (τ j))ᶜ := fun hm => by
    obtain ⟨j, z, hz⟩ := mem_iUnion.1 hm
    by_cases hij : i = j
    · subst hij
      exact exchangeCircles_snd_ne_zero hp
        (congrArg Prod.snd ((g.link.tube i).isOpenEmbedding.injective hz)).symm
    · exact disjoint_left.1 (g.link.disjoint hij) (mem_range_self _) ⟨_, hz⟩
  have e : σ i p = ψ x := by
    rw [hx, g.gluing i (exchangeCircles p).1 _ (exchangeCircles_snd_ne_zero hp), Prod.mk.eta,
      exchangeCircles_exchangeCircles hp]
  rw [mem_preimage, e]
  by_contra hn
  have hU : ψ x ∈ (⋃ j, coreCircle (τ j))ᶜ := fun hm => by
    obtain ⟨j, z, hz⟩ := mem_iUnion.1 hm
    exact hn (hτ j ⟨_, hz⟩)
  exact hn ((g.injOn hU hxU (hfix _ hn)).symm ▸ hτ i (mem_range_self _))

/-- A point of the support outside the link stays in the support. -/
theorem map_mem_of_fixed (g : IsFramedSurgeryGluing o o τ σ ψ) (hτ : ∀ i, range (τ i) ⊆ K)
    (hfix : ∀ x ∉ K, ψ x = x) {x : M} (hx : x ∈ K) (hxU : x ∈ (⋃ j, coreCircle (τ j))ᶜ) :
    ψ x ∈ K := by
  by_contra hn
  have hU : ψ x ∈ (⋃ j, coreCircle (τ j))ᶜ := fun hm => by
    obtain ⟨j, z, hz⟩ := mem_iUnion.1 hm
    exact hn (hτ j ⟨_, hz⟩)
  exact hn ((g.injOn hU hxU (hfix _ hn)).symm ▸ hx)

/-- Two surgeries giving the manifold back, with disjoint supports, combine to one. -/
theorem combine_of_disjoint [T2Space M] (g : IsFramedSurgeryGluing o o τ σ ψ)
    (g' : IsFramedSurgeryGluing o o τ' σ' φ) (hK : IsClosed K) (hK' : IsClosed K')
    (hd : Disjoint K K') (hτ : ∀ i, range (τ i) ⊆ K) (hτ' : ∀ i, range (τ' i) ⊆ K')
    (hfix : ∀ x ∉ K, ψ x = x) (hfix' : ∀ x ∉ K', φ x = x) (e : ι ≃ κ ⊕ μ) :
    IsFramedSurgeryGluing o o (Sum.elim τ τ' ∘ e) (Sum.elim σ σ' ∘ e) (φ ∘ ψ) := by
  have := g.link.finite
  have := g'.link.finite
  set U : Set M := (⋃ i, coreCircle (τ i))ᶜ with hUd
  set U' : Set M := (⋃ i, coreCircle (τ' i))ᶜ with hUd'
  have hc : ∀ {f : κ ⊕ μ → Circle × ℂ → M},
      (⋃ i, coreCircle (f (e i))) = (⋃ a, coreCircle (f (.inl a))) ∪ ⋃ b, coreCircle (f (.inr b)) :=
    fun {f} => (e.surjective.iUnion_comp fun s => coreCircle (f s)).trans iUnion_sum
  have hU : (⋃ i, coreCircle ((Sum.elim τ τ' ∘ e) i))ᶜ = U ∩ U' := by
    simp only [Function.comp_apply, hc (f := Sum.elim τ τ'), compl_union, Sum.elim_inl,
      Sum.elim_inr, hUd, hUd']
  have hσ := g.newTube_mem_of_fixed hK hτ hfix
  have hσ' := g'.newTube_mem_of_fixed hK' hτ' hfix'
  have hne : ∀ {x}, x ∈ K → x ∉ K' := fun hx => disjoint_left.1 hd hx
  have hne' : ∀ {x}, x ∈ K' → x ∉ K := fun hx => disjoint_right.1 hd hx
  have hout' : ∀ {x}, x ∉ K' → x ∈ U' := fun {x} hx hm => by
    obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hm; exact hx (hτ' i (mem_range_self _))
  have hout : ∀ {x}, x ∉ K → x ∈ U := fun {x} hx hm => by
    obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hm; exact hx (hτ i (mem_range_self _))
  have hopen : IsOpen U := (isCompact_iUnion fun i => isCompact_range
    ((g.link.tube i).isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl
  have hopen' : IsOpen U' := (isCompact_iUnion fun i => isCompact_range
    ((g'.link.tube i).isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl
  have hψout : ∀ {p}, p ∉ K → ψ =ᶠ[𝓝 p] id := fun hp => by
    filter_upwards [hK.isOpen_compl.mem_nhds hp] with x hx using hfix x hx
  have hφout : ∀ {p}, p ∉ K' → φ =ᶠ[𝓝 p] id := fun hp => by
    filter_upwards [hK'.isOpen_compl.mem_nhds hp] with x hx using hfix' x hx
  -- near a point the composite is one of the two maps
  have hin : ∀ {p}, p ∈ U → p ∈ K → φ ∘ ψ =ᶠ[𝓝 p] ψ := fun hp hpK =>
    (hφout (hne (g.map_mem_of_fixed hτ hfix hpK hp))).comp_tendsto
      (g.contMDiffOn.continuousOn.continuousAt (hopen.mem_nhds hp))
  have hoff : ∀ {p}, p ∉ K → φ ∘ ψ =ᶠ[𝓝 p] φ := fun hp => (hψout hp).fun_comp φ
  constructor
  · refine ⟨fun i => ?_, fun i j hij => ?_, Finite.of_equiv _ e.symm⟩
    · simp only [Function.comp_apply]
      rcases e i with a | b <;> simp only [Sum.elim_inl, Sum.elim_inr]
      exacts [g.link.tube a, g'.link.tube b]
    · have hij' := e.injective.ne hij
      simp only [Function.comp_apply]
      revert hij'
      rcases e i with a | b <;> rcases e j with a' | b' <;> intro hij' <;>
        simp only [Sum.elim_inl, Sum.elim_inr]
      · exact g.link.disjoint fun h => hij' (by simp_all)
      · exact hd.mono (hτ a) (hτ' b')
      · exact (hd.mono (hτ a') (hτ' b)).symm
      · exact g'.link.disjoint fun h => hij' (by simp_all)
  · intro i
    simp only [Function.comp_apply]
    rcases e i with a | b <;> simp only [Sum.elim_inl, Sum.elim_inr]
    exacts [g.newTube_isOpenEmbedding a, g'.newTube_isOpenEmbedding b]
  · intro i
    simp only [Function.comp_apply]
    rcases e i with a | b <;> simp only [Sum.elim_inl, Sum.elim_inr]
    exacts [g.newTube_isLocalDiffeomorph a, g'.newTube_isLocalDiffeomorph b]
  · intro i j hij
    have hij' := e.injective.ne hij
    simp only [Function.comp_apply]
    revert hij'
    rcases e i with a | b <;> rcases e j with a' | b' <;> intro hij' <;>
      simp only [Sum.elim_inl, Sum.elim_inr]
    · exact g.newTube_disjoint fun h => hij' (by simp_all)
    · exact hd.mono (range_subset_iff.2 fun z => hσ a _) (range_subset_iff.2 fun z => hσ' b' _)
    · exact (hd.mono (range_subset_iff.2 fun z => hσ a' _)
        (range_subset_iff.2 fun z => hσ' b _)).symm
    · exact g'.newTube_disjoint fun h => hij' (by simp_all)
  · rw [hU]
    intro p hp
    by_cases hpK : p ∈ K
    · exact ((g.contMDiffOn.contMDiffAt (hopen.mem_nhds hp.1)).congr_of_eventuallyEq
        (hin hp.1 hpK)).contMDiffWithinAt
    · exact ((g'.contMDiffOn.contMDiffAt (hopen'.mem_nhds hp.2)).congr_of_eventuallyEq
        (hoff hpK)).contMDiffWithinAt
  · rw [hU]
    intro p hp q hq h
    by_cases hpK : p ∈ K <;> by_cases hqK : q ∈ K
    · rw [(hin hp.1 hpK).eq_of_nhds, (hin hq.1 hqK).eq_of_nhds] at h
      exact g.injOn hp.1 hq.1 h
    · rw [(hin hp.1 hpK).eq_of_nhds, (hoff hqK).eq_of_nhds] at h
      have hm := g.map_mem_of_fixed hτ hfix hpK hp.1
      rw [h] at hm
      by_cases hq' : q ∈ K'
      · exact absurd hm (hne' (g'.map_mem_of_fixed hτ' hfix' hq' hq.2))
      · rw [hfix' q hq'] at hm
        exact absurd hm hqK
    · rw [(hoff hpK).eq_of_nhds, (hin hq.1 hqK).eq_of_nhds] at h
      have hm := g.map_mem_of_fixed hτ hfix hqK hq.1
      rw [← h] at hm
      by_cases hp' : p ∈ K'
      · exact absurd hm (hne' (g'.map_mem_of_fixed hτ' hfix' hp' hp.2))
      · rw [hfix' p hp'] at hm
        exact absurd hm hpK
    · rw [(hoff hpK).eq_of_nhds, (hoff hqK).eq_of_nhds] at h
      exact g'.injOn hp.2 hq.2 h
  · rw [hU]
    simp only [Function.comp_apply, hc (f := Sum.elim σ σ'), compl_union, Sum.elim_inl,
      Sum.elim_inr]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      by_cases hxK : x ∈ K
      · have hm := g.map_mem_of_fixed hτ hfix hxK hx.1
        show (φ ∘ ψ) x ∈ _
        rw [(hin hx.1 hxK).eq_of_nhds]
        refine ⟨g.image_compl.subset (mem_image_of_mem ψ hx.1), fun hm' => ?_⟩
        obtain ⟨b, z, hz⟩ := mem_iUnion.1 hm'
        exact hne hm (hz ▸ hσ' b _)
      · show (φ ∘ ψ) x ∈ _
        rw [(hoff hxK).eq_of_nhds]
        refine ⟨fun hm' => ?_, g'.image_compl.subset (mem_image_of_mem φ hx.2)⟩
        obtain ⟨a, z, hz⟩ := mem_iUnion.1 hm'
        have hm : φ x ∈ K := hz ▸ hσ a _
        by_cases hx' : x ∈ K'
        · exact hne hm (g'.map_mem_of_fixed hτ' hfix' hx' hx.2)
        · rw [hfix' x hx'] at hm
          exact hxK hm
    · rintro y ⟨hy, hy'⟩
      by_cases hyK : y ∈ K
      · obtain ⟨x, hx, rfl⟩ := g.image_compl.ge hy
        have hxK : x ∈ K := by
          by_contra hn
          rw [hfix x hn] at hyK
          exact hn hyK
        exact ⟨x, ⟨hx, hout' (hne hxK)⟩, (hin hx hxK).eq_of_nhds⟩
      · obtain ⟨x, hx, rfl⟩ := g'.image_compl.ge hy'
        have hxK : x ∉ K := fun hn => hyK <| by
          rw [hfix' x (hne hn)]
          exact hn
        exact ⟨x, ⟨hout hxK, hx⟩, (hoff hxK).eq_of_nhds⟩
  · intro p hp
    have hpU : p ∈ U ∩ U' := hU ▸ fun hm => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm; exact hp i hi
    by_cases hpK : p ∈ K
    · have he := hin hpU.1 hpK
      have := g.orientation p fun i hi => hpU.1 (mem_iUnion.2 ⟨i, hi⟩)
      unfold differential at this ⊢
      rw [he.mfderiv_eq]
      simp only [he.eq_of_nhds]
      exact this
    · have he := hoff hpK
      have := g'.orientation p fun i hi => hpU.2 (mem_iUnion.2 ⟨i, hi⟩)
      unfold differential at this ⊢
      rw [he.mfderiv_eq]
      simp only [he.eq_of_nhds]
      exact this
  · intro i z x hx
    simp only [Function.comp_apply]
    rcases e i with a | b <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · rw [g.gluing a z x hx]
      exact hfix' _ (hne (hσ a _))
    · rw [hfix _ (hne' (hτ' b (mem_range_self _)))]
      exact g'.gluing b z x hx
  · intro p hp hb
    have hpU : p ∈ U ∩ U' := hU ▸ fun hm => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm; exact hp i hi
    by_cases hpK : p ∈ K
    · rw [(hin hpU.1 hpK).eq_of_nhds, Filter.map_congr (hin hpU.1 hpK)]
      exact g.nhds_le_map p (fun i hi => hpU.1 (mem_iUnion.2 ⟨i, hi⟩)) hb
    · rw [(hoff hpK).eq_of_nhds, Filter.map_congr (hoff hpK)]
      exact g'.nhds_le_map p (fun i hi => hpU.2 (mem_iUnion.2 ⟨i, hi⟩)) hb

end Canon.IsFramedSurgeryGluing
