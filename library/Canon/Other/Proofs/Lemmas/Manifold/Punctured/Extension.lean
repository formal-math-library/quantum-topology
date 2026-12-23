import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Homeomorphisms of punctured surfaces extend

A homeomorphism between the complements of finite sets of compact surfaces extends to a
homeomorphism of the surfaces carrying one finite set to the other: the punctured surface
determines the closed one with its marked points.
-/

noncomputable section

open Set Filter Topology

namespace Canon

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M']

omit [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M'] in
/-- A point of a surface has arbitrarily small neighbourhoods that stay connected without it. -/
theorem exists_mem_nhds_isPreconnected_sdiff_singleton {p : M} {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ V ∈ 𝓝 p, V ⊆ U ∧ IsPreconnected (V \ {p}) := by
  set c := chartAt (EuclideanSpace ℝ (Fin 2)) p
  have hp : p ∈ c.source := mem_chart_source _ p
  have hpre : c.symm ⁻¹' U ∩ c.target ∈ 𝓝 (c p) := by
    refine inter_mem ?_ (c.open_target.mem_nhds (c.map_source hp))
    exact (c.symm.continuousAt (c.map_source hp)) (by rwa [c.left_inv hp])
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hpre
  refine ⟨c.symm '' Metric.ball (c p) ε, ?_, ?_, ?_⟩
  · refine (c.symm.isOpen_image_of_subset_source Metric.isOpen_ball
      (hball.trans inter_subset_right)).mem_nhds ⟨c p, Metric.mem_ball_self hε, c.left_inv hp⟩
  · exact image_subset_iff.2 fun x hx => (hball hx).1
  · set u := OpenPartialHomeomorph.univBall (c p) ε
    have himg : c.symm '' Metric.ball (c p) ε \ {p} =
        (fun x => c.symm (u x)) '' ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext x
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hne⟩
        refine ⟨u.symm y, fun h => hne ?_, ?_⟩
        · have h' : u (u.symm y) = u 0 := congrArg u h
          rw [u.right_inv (by rwa [OpenPartialHomeomorph.univBall_target (c p) hε]),
            OpenPartialHomeomorph.univBall_apply_zero] at h'
          rw [mem_singleton_iff, h', c.left_inv hp]
        · show c.symm (u (u.symm y)) = _
          rw [u.right_inv (by rwa [OpenPartialHomeomorph.univBall_target (c p) hε])]
      · rintro ⟨z, hz, rfl⟩
        have hzs : z ∈ u.source := by simp [u, OpenPartialHomeomorph.univBall_source]
        have hzb : u z ∈ Metric.ball (c p) ε :=
          OpenPartialHomeomorph.univBall_target (c p) hε ▸ u.map_source hzs
        refine ⟨⟨u z, hzb, rfl⟩, fun h => hz ?_⟩
        have h1 : u z = c p := by
          have h' : c.symm (u z) = p := h
          rw [← c.right_inv (hball hzb).2, h']
        rw [← OpenPartialHomeomorph.univBall_apply_zero (c p) ε] at h1
        exact u.injOn hzs (by simp [u, OpenPartialHomeomorph.univBall_source]) h1
    rw [himg]
    refine (isPathConnected_compl_singleton_of_one_lt_rank (E := EuclideanSpace ℝ (Fin 2))
      (by rw [← Module.finrank_eq_rank,
        finrank_euclideanSpace_fin]; norm_num) 0).isConnected.isPreconnected
      |>.image _ fun z _ => ContinuousAt.continuousWithinAt ?_
    have hu : ContinuousAt u z := u.continuousAt (by simp [u,
      OpenPartialHomeomorph.univBall_source])
    refine (c.symm.continuousAt ?_).comp hu
    exact (hball (OpenPartialHomeomorph.univBall_target (c p) hε ▸
      u.map_source (by simp [u, OpenPartialHomeomorph.univBall_source]))).2

omit [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M'] in
/-- A surface has no isolated points. -/
theorem neBot_nhdsWithin_compl_singleton_surface (p : M) : (𝓝[≠] p).NeBot := by
  set c := chartAt (EuclideanSpace ℝ (Fin 2)) p
  have hp : p ∈ c.source := mem_chart_source _ p
  rw [← mem_closure_iff_nhdsWithin_neBot, mem_closure_iff_nhds]
  intro U hU
  have hpre : c.symm ⁻¹' U ∩ c.target ∈ 𝓝 (c p) := by
    refine inter_mem ?_ (c.open_target.mem_nhds (c.map_source hp))
    exact (c.symm.continuousAt (c.map_source hp)) (by rwa [c.left_inv hp])
  obtain ⟨y, hy, hne⟩ :=
    (mem_closure_iff_nhds.1 (dense_compl_singleton (c p) (c p)) _ hpre)
  refine ⟨c.symm y, hy.1, fun h => hne ?_⟩
  rw [mem_singleton_iff, ← c.right_inv hy.2, mem_singleton_iff.1 h]

omit [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M'] in
/-- The complement of finitely many points of a surface is dense. -/
theorem dense_compl_finset_surface [T1Space M] (P : Finset M) : Dense ((P : Set M)ᶜ) := by
  have := fun x : M => neBot_nhdsWithin_compl_singleton_surface x
  exact Set.compl_eq_univ_sdiff (P : Set M) ▸ dense_univ.sdiff_finite P.finite_toSet

variable [T2Space M] [CompactSpace M'] [T2Space M']

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M'] in
/-- A homeomorphism between complements of finite sets sends the approach to a removed point to
the approach to one removed point. -/
theorem exists_tendsto_of_homeomorph_compl {P : Finset M} {P' : Finset M'}
    (e : ↥((P : Set M)ᶜ) ≃ₜ ↥((P' : Set M')ᶜ)) {F : M → M'}
    (hF : ∀ x : ↥((P : Set M)ᶜ), F x = e x) {p : M} (hp : p ∈ P) :
    ∃ q ∈ P', Tendsto F (𝓝[≠] p) (𝓝 q) := by
  classical
  obtain ⟨W, hW, hWd⟩ := (P'.finite_toSet).t2_separation
  have hFc : ContinuousOn F (P : Set M)ᶜ := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp e.continuous).congr fun x => (hF x).symm
  -- every family of neighbourhoods of the removed points catches a connected punctured one
  have key : ∀ W' : M' → Set M', (∀ q ∈ P', IsOpen (W' q) ∧ q ∈ W' q ∧ W' q ⊆ W q) →
      ∃ V ∈ 𝓝 p, ∃ q ∈ P', ∀ x ∈ V \ {p}, F x ∈ W' q := by
    intro W' hW'
    have hK : IsCompact (⋃ q ∈ P', W' q)ᶜ :=
      (isOpen_biUnion fun q hq => (hW' q hq).1).isClosed_compl.isCompact
    have hKP : (⋃ q ∈ P', W' q)ᶜ ⊆ (P' : Set M')ᶜ := fun x hx hxP =>
      hx (mem_biUnion hxP (hW' x hxP).2.1)
    have hC : IsCompact ((fun x : ↥((P : Set M)ᶜ) => (x : M)) ''
        (e ⁻¹' (Subtype.val ⁻¹' (⋃ q ∈ P', W' q)ᶜ))) := by
      refine IsCompact.image ?_ continuous_subtype_val
      rw [e.isCompact_preimage, IsInducing.subtypeVal.isCompact_iff,
        Subtype.image_preimage_coe, inter_eq_self_of_subset_right hKP]
      exact hK
    have hN : (((fun x : ↥((P : Set M)ᶜ) => (x : M)) ''
        (e ⁻¹' (Subtype.val ⁻¹' (⋃ q ∈ P', W' q)ᶜ))) ∪ ((P.erase p : Finset M) : Set M))ᶜ ∈
          𝓝 p := by
      refine (hC.isClosed.union (P.erase p).finite_toSet.isClosed).isOpen_compl.mem_nhds ?_
      simp only [mem_compl_iff, mem_union, not_or]
      exact ⟨fun ⟨x, _, hx⟩ => x.2
        (show (x : M) ∈ (P : Set M) by rw [show (x : M) = p from hx]; exact hp), by simp⟩
    obtain ⟨V, hV, hVN, hVc⟩ := exists_mem_nhds_isPreconnected_sdiff_singleton hN
    have hVP : V \ {p} ⊆ (P : Set M)ᶜ := fun x hx hxP =>
      hVN hx.1 (Or.inr (by simp [show x ≠ p from hx.2, hxP]))
    have himg : ∀ x ∈ V \ {p}, F x ∈ ⋃ q ∈ P', W' q := fun x hx => by
      by_contra h
      refine hVN hx.1 (Or.inl ⟨⟨x, hVP hx⟩, ?_, rfl⟩)
      show ((e ⟨x, hVP hx⟩ : ↥((P' : Set M')ᶜ)) : M') ∈ (⋃ q ∈ P', W' q)ᶜ
      rw [← hF]
      exact h
    obtain ⟨x₀, hx₀⟩ : (V \ {p}).Nonempty := by
      have := neBot_nhdsWithin_compl_singleton_surface p
      exact Filter.nonempty_of_mem (f := 𝓝[≠] p) (inter_mem
        (mem_nhdsWithin_of_mem_nhds hV) self_mem_nhdsWithin)
    obtain ⟨q, hq, hx₀q⟩ := mem_iUnion₂.1 (himg x₀ hx₀)
    refine ⟨V, hV, q, hq, fun x hx => ?_⟩
    have hsub : F '' (V \ {p}) ⊆ W' q ∪ ⋃ q' ∈ P'.erase q, W' q' := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨q', hq', hy'⟩ := mem_iUnion₂.1 (himg y hy)
      by_cases h : q' = q
      · exact Or.inl (h ▸ hy')
      · exact Or.inr (mem_biUnion (Finset.mem_erase.2 ⟨h, hq'⟩) hy')
    refine (hVc.image F (hFc.mono hVP)).subset_left_of_subset_union (hW' q hq).1
      (isOpen_biUnion fun q' hq' => (hW' q' (Finset.mem_of_mem_erase hq')).1) ?_ hsub
      ⟨F x₀, ⟨x₀, hx₀, rfl⟩, hx₀q⟩ ⟨x, hx, rfl⟩
    refine disjoint_iUnion₂_right.2 fun q' hq' => ?_
    exact (hWd hq (Finset.mem_of_mem_erase hq') (Finset.ne_of_mem_erase hq').symm).mono
      (hW' q hq).2.2 (hW' q' (Finset.mem_of_mem_erase hq')).2.2
  obtain ⟨V₀, hV₀, q₀, hq₀, hF₀⟩ := key W fun q _ => ⟨(hW q).2, (hW q).1, subset_rfl⟩
  refine ⟨q₀, hq₀, fun U hU => ?_⟩
  obtain ⟨V, hV, q, hq, hFV⟩ := key (fun q => if q = q₀ then W q ∩ interior U else W q)
    fun q _ => by
      by_cases h : q = q₀
      · subst h
        simp only [if_true]
        exact ⟨(hW q).2.inter isOpen_interior, ⟨(hW q).1, mem_interior_iff_mem_nhds.2 hU⟩,
          inter_subset_left⟩
      · simp only [if_neg h]
        exact ⟨(hW q).2, (hW q).1, subset_rfl⟩
  have hmem : (V ∩ V₀) \ {p} ∈ 𝓝[≠] p :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (inter_mem hV hV₀)) self_mem_nhdsWithin
  have := neBot_nhdsWithin_compl_singleton_surface p
  obtain ⟨x, hx⟩ := Filter.nonempty_of_mem hmem
  have hqq : q = q₀ := by
    by_contra h
    have h1 := hFV x ⟨hx.1.1, hx.2⟩
    simp only [if_neg h] at h1
    exact (hWd hq hq₀ h).notMem_of_mem_left h1 (hF₀ x ⟨hx.1.2, hx.2⟩)
  refine Filter.mem_map.2 (Filter.mem_of_superset hmem fun y hy => ?_)
  have h1 := hFV y ⟨hy.1.1, hy.2⟩
  simp only [if_pos hqq] at h1
  exact show F y ∈ U from interior_subset h1.2

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M'] in
/-- The extension of such a homeomorphism by its limits. -/
theorem exists_continuous_extend_compl {P : Finset M} {P' : Finset M'}
    (e : ↥((P : Set M)ᶜ) ≃ₜ ↥((P' : Set M')ᶜ)) :
    ∃ F : M → M', Continuous F ∧ (∀ x : ↥((P : Set M)ᶜ), F x = e x) ∧ MapsTo F P P' := by
  classical
  by_cases hM : IsEmpty M
  · exact ⟨isEmptyElim, continuous_of_discreteTopology, fun x => isEmptyElim (x : M),
      fun x => isEmptyElim x⟩
  have : Nonempty M' := by
    obtain ⟨x⟩ := not_isEmpty_iff.1 hM
    have hd : (P : Set M)ᶜ.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
      have hfin : (univ : Set M).Finite := h ▸ P.finite_toSet
      have := neBot_nhdsWithin_compl_singleton_surface x
      have : Finite M := finite_univ_iff.1 hfin
      have : DiscreteTopology M := inferInstance
      exact NeBot.ne (neBot_nhdsWithin_compl_singleton_surface x)
        (discreteTopology_iff_nhds_ne.1 this x)
    exact ⟨e ⟨_, hd.some_mem⟩⟩
  set F₀ : M → M' := fun x => if h : x ∈ (P : Set M)ᶜ then
    (e ⟨x, h⟩ : M') else Classical.arbitrary M'
  have hF₀ : ∀ x : ↥((P : Set M)ᶜ), F₀ x = e x := fun x => by simp only [F₀]; rw [dif_pos x.2]
  choose q hq hlim using fun p : ↥P => exists_tendsto_of_homeomorph_compl e hF₀ p.2
  set F : M → M' := fun x => if h : x ∈ P then q ⟨x, h⟩ else F₀ x
  have hFe : ∀ x : ↥((P : Set M)ᶜ), F x = e x := fun x => by
    have hx : (x : M) ∉ P := x.2
    simp only [F, dif_neg hx, hF₀]
  refine ⟨F, continuous_iff_continuousAt.2 fun x => ?_, hFe, fun x hx => ?_⟩
  · by_cases hx : x ∈ P
    · rw [continuousAt_iff_punctured_nhds, show F x = q ⟨x, hx⟩ by simp only [F, dif_pos hx]]
      refine (hlim ⟨x, hx⟩).congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((P.erase x).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)),
        self_mem_nhdsWithin] with y hy hne
      have hy' : y ∉ P := fun h => hy (by simp [show y ≠ x from hne, h])
      simp only [F, dif_neg hy']
    · refine ContinuousOn.continuousAt (s := (P : Set M)ᶜ) ?_
        (P.finite_toSet.isClosed.isOpen_compl.mem_nhds hx)
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp e.continuous).congr fun y => (hFe y).symm
  · simp only [F, dif_pos (show x ∈ P from hx)]
    exact hq _

variable [CompactSpace M]

/-- A homeomorphism between the complements of finite sets of compact surfaces extends to one of
the surfaces that carries the one set onto the other. -/
theorem exists_homeomorph_extend_compl {P : Finset M} {P' : Finset M'}
    (e : ↥((P : Set M)ᶜ) ≃ₜ ↥((P' : Set M')ᶜ)) :
    ∃ E : M ≃ₜ M', (∀ x : ↥((P : Set M)ᶜ), E x = e x) ∧ E '' P = P' := by
  classical
  obtain ⟨F, hFc, hFe, hFP⟩ : ∃ F : M → M', Continuous F ∧ (∀ x : ↥((P : Set M)ᶜ), F x = e x) ∧
      MapsTo F P P' := exists_continuous_extend_compl e
  obtain ⟨G, hGc, hGe, hGP⟩ : ∃ G : M' → M, Continuous G ∧
      (∀ x : ↥((P' : Set M')ᶜ), G x = e.symm x) ∧ MapsTo G P' P :=
        exists_continuous_extend_compl e.symm
  have h1 : G ∘ F = id := Continuous.ext_on (dense_compl_finset_surface P)
    (hGc.comp hFc) continuous_id fun x hx => by
    show G (F x) = x
    rw [hFe ⟨x, hx⟩, hGe, e.symm_apply_apply]
  have h2 : F ∘ G = id := Continuous.ext_on (dense_compl_finset_surface P')
    (hFc.comp hGc) continuous_id fun x hx => by
    show F (G x) = x
    rw [hGe ⟨x, hx⟩, hFe, e.apply_symm_apply]
  refine ⟨⟨⟨F, G, congrFun h1, congrFun h2⟩, hFc, hGc⟩, hFe, subset_antisymm hFP.image_subset
    fun y hy => ⟨G y, hGP hy, congrFun h2 y⟩⟩

end Canon
