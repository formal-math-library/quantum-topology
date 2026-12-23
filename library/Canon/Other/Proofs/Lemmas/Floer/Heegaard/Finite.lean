import Canon.Other.Proofs.Floer.Heegaard.CurveSystem
import Mathlib.Analysis.Convex.Hull
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Finiteness for transverse curve systems on compact surfaces

A transverse system of circles on a compact surface has finitely many crossings and regions.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard.CurveSystem

variable {S : Type*} [TopologicalSpace S] {m k : ℕ} {H : CurveSystem S m k}
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {o : ManifoldOrientation (𝓡 2) S}

/-- A compact set that is, locally in charts, the zero set of a linear form. -/
def IsSliceCircle (A : Set S) : Prop :=
  IsCompact A ∧ ∀ z ∈ A, ∃ (c : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)))
    (l : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ), z ∈ c.source ∧ ∀ u ∈ c.source, u ∈ A ↔ l (c u) = 0

theorem finite_crossings [T2Space S] (hA : ∀ i, IsCompact (H.alpha i))
    (hB : ∀ i, IsCompact (H.beta i)) (hcross : H.IsTransverse o) : H.crossings.Finite := by
  have hc : IsCompact H.crossings :=
    (isCompact_iUnion fun i => hA i).inter_right (isCompact_iUnion hB).isClosed
  refine hc.finite (isDiscrete_iff_nhdsNE.2 fun p hp => ?_)
  obtain ⟨c⟩ := hcross p hp
  rw [← Filter.empty_mem_iff_bot, Filter.mem_inf_principal]
  filter_upwards [nhdsWithin_le_nhds (c.chart.open_source.mem_nhds c.mem_source),
    self_mem_nhdsWithin] with z hz hne hzc
  refine hne ?_
  have h0 : c.chart z = 0 := by
    ext i; fin_cases i
    · simpa using (c.beta_iff z hz).1 hzc.2
    · simpa using (c.alpha_iff z hz).1 hzc.1
  rw [mem_singleton_iff, ← c.symm_zero, ← h0, c.chart.left_inv hz]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] in
theorem exists_nhds_meeting_finitely_many_regions_of_chart
    (c : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))) {z : S} (hz : z ∈ c.source)
    {P : Set (Set (EuclideanSpace ℝ (Fin 2)))} (hP : P.Finite) (hconv : ∀ A ∈ P, Convex ℝ A)
    (hcover : ∀ u ∈ c.source, (u ∈ H.complement ↔ c u ∈ ⋃₀ P)) :
    ∃ U ∈ 𝓝 z, (ConnectedComponents.mk '' (Subtype.val ⁻¹' U) : Set H.Region).Finite := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (c.open_target.mem_nhds (c.map_source hz))
  refine ⟨c.source ∩ c ⁻¹' Metric.ball (c z) r,
    Filter.inter_mem (c.open_source.mem_nhds hz)
      ((c.continuousAt hz).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)), ?_⟩
  refine (hP.biUnion (t := fun A => ConnectedComponents.mk ''
    (Subtype.val ⁻¹' (c.source ∩ c ⁻¹' (Metric.ball (c z) r ∩ A))))
    fun A hA => Set.Subsingleton.finite ?_).subset ?_
  · rintro _ ⟨u, ⟨hu, hu'⟩, rfl⟩ _ ⟨v, ⟨hv, hv'⟩, rfl⟩
    set B := Metric.ball (c z) r ∩ A with hB
    have hsub : B ⊆ c.target := fun w hw => hball hw.1
    have hs : IsPreconnected (c.symm '' B) :=
      ((convex_ball _ _).inter (hconv A hA)).isPreconnected.image _
        (c.continuousOn_symm.mono hsub)
    have hsub' : c.symm '' B ⊆ H.complement := by
      rintro _ ⟨w, hw, rfl⟩
      rw [hcover _ (c.map_target (hsub hw)), c.right_inv (hsub hw)]
      exact ⟨A, hA, hw.2⟩
    rw [ConnectedComponents.coe_eq_coe']
    have hu2 : (u : S) ∈ c.symm '' B := ⟨c u, hu', c.left_inv hu⟩
    have hv2 : (v : S) ∈ c.symm '' B := ⟨c v, hv', c.left_inv hv⟩
    have hs' : IsPreconnected (Subtype.val ⁻¹' (c.symm '' B) : Set H.complement) := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image,
        Subtype.image_preimage_coe, inter_eq_self_of_subset_right hsub']
      exact hs
    exact hs'.subset_connectedComponent hv2 hu2
  · rintro _ ⟨u, ⟨hu, hu'⟩, rfl⟩
    obtain ⟨A, hA, hA'⟩ := (hcover _ hu).1 u.2
    exact mem_biUnion hA ⟨u, ⟨hu, hu', hA'⟩, rfl⟩

theorem finite_region [T2Space S] [CompactSpace S] (hA : ∀ i, IsSliceCircle (H.alpha i))
    (hB : ∀ i, IsSliceCircle (H.beta i)) (hcross : H.IsTransverse o)
    (hAd : Pairwise (Disjoint on H.alpha)) (hBd : Pairwise (Disjoint on H.beta)) :
    Finite H.Region := by
  have hAu : IsClosed H.alphaUnion :=
    (isCompact_iUnion fun i => (hA i).1).isClosed
  have hBu : IsClosed H.betaUnion :=
    (isCompact_iUnion fun i => (hB i).1).isClosed
  have halves : ∀ l : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ,
      ∀ A ∈ ({{v : EuclideanSpace ℝ (Fin 2) | 0 < l v}, {v | l v < 0}} :
        Set (Set (EuclideanSpace ℝ (Fin 2)))),
      Convex ℝ A := by
    intro l A hA
    rcases hA with rfl | rfl
    · exact convex_halfSpace_gt l.isLinear 0
    · exact convex_halfSpace_lt l.isLinear 0
  have one : ∀ (U : Fin m → Set S) (V : Set S), (∀ i, IsSliceCircle (U i)) →
      Pairwise (Disjoint on U) → IsClosed V →
      (∀ u, u ∈ H.complement ↔ u ∉ (⋃ i, U i) ∧ u ∉ V) → ∀ z ∈ ⋃ i, U i, z ∉ V →
      ∃ W ∈ 𝓝 z, (ConnectedComponents.mk '' (Subtype.val ⁻¹' W) : Set H.Region).Finite := by
    intro U V hU hUd hV hcomp z hz hzV
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    obtain ⟨c, l, hzc, hc⟩ := (hU i).2 z hi
    set W := (⋃ j : {j // j ≠ i}, U j)ᶜ ∩ Vᶜ
    have hW : IsOpen W :=
      (isClosed_iUnion_of_finite fun j => (hU _).1.isClosed).isOpen_compl.inter hV.isOpen_compl
    have hzW : z ∈ W :=
      ⟨fun h => by
        obtain ⟨⟨j, hj⟩, hjz⟩ := mem_iUnion.1 h
        exact Set.disjoint_left.1 (hUd hj) hjz hi, hzV⟩
    refine exists_nhds_meeting_finitely_many_regions_of_chart (c.restrOpen W hW) ⟨hzc, hzW⟩
      (P := {{v : (EuclideanSpace ℝ (Fin 2)) | 0 < l v}, {v | l v < 0}}) (toFinite _) (halves l) ?_
    rintro u ⟨hu, huW⟩
    rw [hcomp, show (c.restrOpen W hW) u = c u from rfl]
    constructor
    · intro h
      have hne : l (c u) ≠ 0 := fun h0 => h.1 (mem_iUnion.2 ⟨i, (hc u hu).2 h0⟩)
      rcases hne.lt_or_gt with h | h
      · exact ⟨_, Or.inr rfl, h⟩
      · exact ⟨_, Or.inl rfl, h⟩
    · intro h
      refine ⟨fun hu' => ?_, huW.2⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hu'
      have hji : j = i := by
        by_contra hne
        exact huW.1 (mem_iUnion.2 ⟨⟨j, hne⟩, hj⟩)
      subst hji
      have h0 := (hc u hu).1 hj
      obtain ⟨A, hA | hA, hAu⟩ := h <;> subst hA <;> simp [h0] at hAu
  have key : ∀ z : S,
      ∃ U ∈ 𝓝 z, (ConnectedComponents.mk '' (Subtype.val ⁻¹' U) : Set H.Region).Finite := by
    intro z
    by_cases hzA : z ∈ H.alphaUnion <;> by_cases hzB : z ∈ H.betaUnion
    · obtain ⟨c⟩ := hcross z ⟨hzA, hzB⟩
      refine exists_nhds_meeting_finitely_many_regions_of_chart c.chart c.mem_source
        (P := range openQuadrant) (finite_range _)
        (forall_mem_range.2 convex_openQuadrant) fun u hu => ?_
      simp only [sUnion_range, mem_iUnion]
      simp only [complement, mem_compl_iff, mem_union, c.alpha_iff u hu, c.beta_iff u hu, not_or]
      constructor
      · rintro ⟨h1, h0⟩
        rcases lt_or_gt_of_ne h0 with h0 | h0 <;> rcases lt_or_gt_of_ne h1 with h1 | h1
        · exact ⟨2, by simp [openQuadrant, quadrant, h0, h1]⟩
        · exact ⟨1, by simp [openQuadrant, quadrant, h0, h1]⟩
        · exact ⟨3, by simp [openQuadrant, quadrant, h0, h1]⟩
        · exact ⟨0, by simp [openQuadrant, quadrant, h0, h1]⟩
      · rintro ⟨q, h0, h1⟩
        exact ⟨fun h => by simp [h] at h1, fun h => by simp [h] at h0⟩
    · exact one H.alpha H.betaUnion hA hAd hBu
        (fun u => by simp [complement, alphaUnion]) z hzA hzB
    · exact one H.beta H.alphaUnion hB hBd hAu
        (fun u => by simp [complement, betaUnion, and_comm]) z hzB hzA
    · have hW : IsOpen H.complement := (hAu.union hBu).isOpen_compl
      refine exists_nhds_meeting_finitely_many_regions_of_chart
        ((chartAt (EuclideanSpace ℝ (Fin 2)) z).restrOpen H.complement hW)
        ⟨mem_chart_source _ z, by simp [complement, hzA, hzB]⟩ (P := {univ}) (toFinite _)
        (by simp [convex_univ]) fun u hu => ?_
      simpa using hu.2
  choose U hU hfin using key
  obtain ⟨t, ht⟩ := (isCompact_univ (X := S)).elim_nhds_subcover U (fun z _ => hU z)
  refine finite_univ_iff.1 ((t.finite_toSet.biUnion fun z _ => hfin z).subset ?_)
  intro R _
  obtain ⟨u, rfl⟩ := ConnectedComponents.surjective_coe R
  obtain ⟨z, hz, hzu⟩ := mem_iUnion₂.1 (ht.2 (mem_univ (u : S)))
  exact mem_biUnion hz ⟨u, hzu, rfl⟩

omit [IsManifold (𝓡 2) ∞ S] in
/-- The image of a smooth embedding of the circle is compact and, locally in charts, the zero set
of a linear form. -/
theorem isSliceCircle_range {f : Circle → S} (hf : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f) :
    IsSliceCircle (range f) := by
  refine ⟨isCompact_range hf.isEmbedding.continuous, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hx := hf.isImmersion.isImmersionAt x
  have h := hx.isImmersionAtOfComplement_complement
  set F := hx.complement
  have : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 1) × F) :=
    h.equiv.symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℝ F :=
    FiniteDimensional.of_surjective (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) F)
      LinearMap.snd_surjective
  have hrank : Module.finrank ℝ F = 1 := by
    have := h.equiv.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at this
    change Module.finrank ℝ hx.complement = 1
    omega
  let e : F ≃ₗ[ℝ] ℝ :=
    LinearEquiv.ofFinrankEq F ℝ (by rw [hrank, Module.finrank_self])
  obtain ⟨V, hV, hVeq⟩ := hf.isEmbedding.isInducing.isOpen_iff.1 h.domChart.open_source
  set ψ := h.codChart
  set dom := h.domChart.extend (𝓡 1)
  set W : Set S := ψ.source ∩ ψ ⁻¹' {v | (h.equiv.symm v).1 ∈ dom.target} with hW
  have hWopen : IsOpen W :=
    ψ.isOpen_inter_preimage ((h.domChart.isOpen_extend_target (I := 𝓡 1)).preimage
      (continuous_fst.comp h.equiv.symm.continuous))
  have hdom : dom.source = h.domChart.source := OpenPartialHomeomorph.extend_source _
  have hwr : ∀ w ∈ dom.target, ψ (f (dom.symm w)) = h.equiv (w, 0) := fun w hw => by
    simpa [ψ, dom, OpenPartialHomeomorph.extend_coe, Function.comp_def] using h.writtenInCharts hw
  have hmem : ∀ z ∈ h.domChart.source, f z ∈ ψ.source ∧
      ψ (f z) = h.equiv (dom z, 0) ∧ dom z ∈ dom.target := fun z hz => by
    have hz' : z ∈ dom.source := hdom.symm ▸ hz
    refine ⟨h.source_subset_preimage_source hz, ?_, dom.map_source hz'⟩
    simpa [dom.left_inv hz'] using hwr (dom z) (dom.map_source hz')
  refine ⟨ψ.restrOpen (V ∩ W) (hV.inter hWopen),
    e.toLinearMap ∘ₗ LinearMap.snd ℝ _ F ∘ₗ h.equiv.symm.toLinearEquiv.toLinearMap,
    ⟨h.mem_codChart_source, ?_, h.mem_codChart_source, ?_⟩, ?_⟩
  · exact (hVeq.symm ▸ h.mem_domChart_source : x ∈ f ⁻¹' V)
  · obtain ⟨-, h2, h3⟩ := hmem x h.mem_domChart_source
    simpa [h2] using h3
  · rintro u ⟨hu, huV, -, huW⟩
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨-, h2, -⟩ := hmem z (hVeq ▸ huV : z ∈ h.domChart.source)
      change e ((h.equiv.symm (ψ (f z))).2) = 0
      simp [h2]
    · intro h0
      replace h0 : (h.equiv.symm (ψ u)).2 = 0 := e.map_eq_zero_iff.1 h0
      set w := (h.equiv.symm (ψ u)).1 with hw
      refine ⟨dom.symm w, ψ.injOn ?_ hu ?_⟩
      · exact (hmem _ (hdom ▸ dom.map_target huW)).1
      · rw [hwr w huW, ← h0, hw, Prod.mk.eta, h.equiv.apply_symm_apply]

end Canon.Floer.Heegaard.CurveSystem
