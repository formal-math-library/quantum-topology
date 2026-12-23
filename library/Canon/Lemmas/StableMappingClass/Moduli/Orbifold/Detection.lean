/-
Detection at points of rational classes in a chart.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.LocalClass

/-!
# Detection at points in an orbifold chart

A class of the top degree relative to the complement of a compact subset of the target of a chart
vanishes rationally when near every point of the preimage it vanishes rationally at some point.
Through the transfer this reduces to the local constancy and the detection at points of the classes
of the domain, an oriented manifold.

## Main results

* `StableMappingClass.Moduli.OrbifoldChart.exists_zsmul_homologousRel_zero`.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology

noncomputable section

namespace StableMappingClass.Moduli

namespace OrbifoldChart

variable {d : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] (c : OrbifoldChart d X)

/-- **Detection at points.**  Let `D` have its boundary off the compact subset `K` of the target.
If every open subset of the domain meeting the preimage of `K` has a point at whose image a
multiple of `D` is homologous to zero, a multiple of `D` is homologous to zero relative to the
complement of `K`. -/
theorem exists_zsmul_homologousRel_zero {K : Set X} (hK : IsCompact K) (hKc : K ⊆ c.target)
    {D : singularChain X (2 * d)}
    (hD : singularChainBoundary X (2 * d) D ∈ singularChainsIn X Kᶜ (2 * d - 1))
    (h : ∀ O : Set c.source, IsOpen O → (O ∩ c.map ⁻¹' K).Nonempty →
      ∃ w ∈ O, ∃ s : ℤ, s ≠ 0 ∧ HomologousRel {c.map w}ᶜ (s • D) 0) :
    ∃ N : ℤ, N ≠ 0 ∧ HomologousRel Kᶜ (N • D) 0 := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, one_ne_zero,
      HomologousRel.of_mem ((mem_singularChainsIn_iff _).2 fun _ _ _ => by simp)⟩
  obtain ⟨v₀, rfl⟩ := c.range_map.symm.subset (hKc hx₀)
  by_cases hd : d = 0
  · -- the domain is a point
    subst hd
    obtain ⟨w, -, s, hs, hsD⟩ := h univ isOpen_univ ⟨v₀, mem_univ _, hx₀⟩
    refine ⟨s, hs, hsD.mono (show ({c.map w}ᶜ : Set X) ⊆ Kᶜ from fun x hx hxK => hx ?_)⟩
    obtain ⟨v, rfl⟩ := c.range_map.symm.subset (hKc hxK)
    exact congrArg c.map (Subtype.ext (Subsingleton.elim (α := Fin 0 → ℂ) _ _))
  have hn : 2 * d ≠ 0 := by omega
  have hO := c.isOrientation_orientation
  obtain ⟨D₀, hD₀, hDD₀⟩ := exists_mem_homologousRel hK.isClosed c.isOpen_target hKc hD
  have hdD₀ : singularChainBoundary X (2 * d) D₀ ∈
      singularChainsIn X (c.target \ K) (2 * d - 1) :=
    mem_singularChainsIn_inter (singularChainBoundary_mem_singularChainsIn hD₀)
      (boundary_mem_of_homologousRel hD hDD₀)
  obtain ⟨M, hM, e, -, hde, r, -, u, hu, hMe⟩ := exists_relativeCycle_lift
    (G := c.G) (L := c.realAct) c.isOpenEmbedding_coord c.coord_smul (q := c.map)
    c.isOpenMap_map c.map_eq_iff (c.isOpen_target.sdiff hK.isClosed) c.isOpen_target
    sdiff_subset c.range_map.symm.subset hD₀ hdD₀
  have hrel : HomologousRel Kᶜ (M • D) (singularChainPush (2 * d) c.map e) :=
    (hDD₀.zsmul M).trans ⟨-r, -u, Submodule.neg_mem _
      (singularChainsIn_mono (fun x hx => hx.2) _ hu), by
        rw [hMe, map_neg, succBoundary]
        abel⟩
  -- the boundary of the lift stays away from the fibres over a neighbourhood of `K`
  obtain ⟨C, hC, hCA, heC⟩ : ∃ C : Set c.source, IsCompact C ∧ C ⊆ c.map ⁻¹' (c.target \ K) ∧
      singularChainBoundary c.source (2 * d) e ∈ singularChainsIn c.source C (2 * d - 1) :=
    ⟨⋃ σ ∈ (singularChainBoundary c.source (2 * d) e).support, range (SingularSimplex.toMap σ),
      (Finset.finite_toSet _).isCompact_biUnion fun σ _ =>
        isCompact_range (SingularSimplex.toMap σ).continuous,
      iUnion₂_subset fun σ hσ => range_subset_iff.2 ((mem_singularChainsIn_iff _).1 hde σ hσ),
      (mem_singularChainsIn_iff _).2 fun σ hσ t => mem_biUnion hσ (mem_range_self t)⟩
  have hTK : singularChainBoundary c.source (2 * d) (transferSum c.G (2 * d) e) ∈
      singularChainsIn c.source (c.map ⁻¹' K)ᶜ (2 * d - 1) := by
    rw [singularChainBoundary_transferSum, transferSum_apply]
    exact Submodule.sum_mem _ fun γ _ => singularChainPush_mem_singularChainsIn _
      (translateMap c.G γ) (S := c.map ⁻¹' (c.target \ K)) (T := (c.map ⁻¹' K)ᶜ)
      (fun v hv hv' => hv.2 ((c.map_smul γ v) ▸ hv')) hde
  have hloc : ∀ v ∈ c.map ⁻¹' K, HomologousRel {v}ᶜ (transferSum c.G (2 * d) e) 0 := by
    intro v hv
    obtain ⟨N₀, hN₀, g, -, hg⟩ := hO.exists_nhds v
    obtain ⟨m, hm⟩ := hO.exists_homologousRel_zsmul hn (hg v (mem_of_mem_nhds hN₀))
      (transferSum c.G (2 * d) e) (singularChainsIn_mono
        (compl_subset_compl.2 (singleton_subset_iff.2 hv)) _ hTK)
    let O : Set c.source := interior N₀ ∩
      {x | HomologousRel {x}ᶜ (transferSum c.G (2 * d) e) (m • g)} ∩
      c.map ⁻¹' {y | HomologousRel {y}ᶜ (M • D) (singularChainPush (2 * d) c.map e)} ∩
      c.map ⁻¹' (c.map '' C)ᶜ
    have hOo : IsOpen O :=
      ((isOpen_interior.inter (isOpen_setOf_homologousRel_compl_singleton _ _)).inter
        ((isOpen_setOf_homologousRel_compl_singleton _ _).preimage c.map.continuous)).inter
        ((hC.image c.map.continuous).isClosed.isOpen_compl.preimage c.map.continuous)
    have hvO : v ∈ O := ⟨⟨⟨mem_interior_iff_mem_nhds.2 hN₀, hm⟩,
      hrel.mono (compl_subset_compl.2 (singleton_subset_iff.2 (show c.map v ∈ K from hv)))⟩,
      fun ⟨x, hx, hxv⟩ => (hCA hx).2 (hxv ▸ hv)⟩
    obtain ⟨w, ⟨⟨⟨hwN, hwm⟩, hwD⟩, hwC⟩, s, hs, hsD⟩ := h O hOo ⟨v, hvO, hv⟩
    -- a multiple of the image of the lift bounds relative to the complement of the point
    have hse : HomologousRel {c.map w}ᶜ (singularChainPush (2 * d) c.map (s • e)) 0 := by
      rw [map_zsmul]
      have h1 := (hwD.zsmul s).symm.trans (by
        have h2 := hsD.zsmul M
        rwa [smul_zero, smul_comm M s D] at h2)
      exact h1
    have hin : singularChainPush (2 * d) c.map (s • e) ∈ singularChainsIn X c.target (2 * d) :=
      singularChainPush_mem_singularChainsIn_of_forall _ c.map
        (fun x => c.range_map.subset (mem_range_self x)) _
    obtain ⟨r', hr', u', hu', hru⟩ := exists_boundary_eq_of_homologousRel isClosed_singleton
      c.isOpen_target (singleton_subset_iff.2 (c.range_map.subset (mem_range_self w))) hin
      (Submodule.zero_mem _) hse
    have hd' : singularChainBoundary c.source (2 * d) (s • e) ∈
        singularChainsIn c.source (c.map ⁻¹' (c.target ∩ {c.map w}ᶜ)) (2 * d - 1) := by
      rw [map_zsmul]
      exact Submodule.smul_mem _ _ (singularChainsIn_mono
        (show C ⊆ c.map ⁻¹' (c.target ∩ {c.map w}ᶜ) from fun x hx =>
          ⟨c.range_map.subset (mem_range_self x), fun hxw => hwC ⟨x, hx, hxw⟩⟩) _ heC)
    obtain ⟨N, hN, b, -, u'', hu'', hb⟩ := exists_relativeBoundary_transferSum
      (G := c.G) (L := c.realAct) c.isOpenEmbedding_coord c.coord_smul (q := c.map)
      c.isOpenMap_map c.map_eq_iff (c.isOpen_target.inter isOpen_compl_singleton) c.isOpen_target
      inter_subset_left c.range_map.symm.subset
      ((mem_singularChainsIn_iff _).2 fun _ _ _ => c.range_map.subset (mem_range_self _)) hd'
      (Submodule.neg_mem _ hr') (Submodule.neg_mem _ hu') (by
        rw [map_neg, succBoundary, hru]
        abel)
    have hT : HomologousRel {w}ᶜ ((N * s) • transferSum c.G (2 * d) e) 0 :=
      ⟨-b, -u'', Submodule.neg_mem _ (singularChainsIn_mono
        (fun x hx hxw => hx.2 (congrArg c.map hxw)) _ hu''), by
        rw [mul_smul, ← map_zsmul, ← hb, map_neg, succBoundary]
        abel⟩
    have hmg := ((hwm.zsmul (N * s)).symm).trans hT
    rw [smul_smul] at hmg
    have hm0 := hO.eq_zero_of_homologousRel_zsmul hn (hg w (interior_subset hwN)) hmg
    rw [(mul_eq_zero.1 hm0).resolve_left (mul_ne_zero hN hs), zero_smul] at hm
    exact hm
  have hT := (hO.isLocallyDetected (c.isCompact_preimage hK hKc)).2 _ hTK hloc
  have hpush := homologousRel_push c.map (T := Kᶜ) (fun _ hx => hx) hT
  rw [singularChainPush_transferSum c.G c.map_smul, map_zero] at hpush
  refine ⟨Fintype.card c.G * M,
    mul_ne_zero (Int.natCast_ne_zero.2 Fintype.card_ne_zero) hM, ?_⟩
  rw [mul_smul]
  exact (hrel.zsmul _).trans hpush

end OrbifoldChart

end StableMappingClass.Moduli
