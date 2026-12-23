import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscPieces.SwapBall
import Canon.Other.Proofs.Lemmas.Topology.DiscReplacement

/-!
# Exchanging a disc of an edge for a cap

In an open set of a 3-manifold whose spheres bound balls, a meridian disc with rim null in the edge
gives a change of the edge inside a cell `R` (a ball and the middle of a slab): the disc of the edge
in `R` is exchanged for the cap on the other side. The new edge is moved onto the old one inside the
open set.

## Main definitions

* `Canon.Chartwise.IsDiscSwap`

## Main results

* `Canon.Chartwise.exists_isDiscSwap`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.Chartwise

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N] {O : Set N} {f : N → ℝ}
  {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ : ℝ}

/-- The function `f'` arises from `f` by exchanging the disc in which the region `R` meets the
zeros of `f` for the cap of the slab on the side opposite to `s`: off `R` the signs are kept, in it
`f` is non-negative and `f'` non-positive. The region lies in `O`, is a cell up to deformation and
meets the bands beside the rim from the height `-τ` on, read on the side `s`. -/
structure IsDiscSwap (O : Set N) (f : N → ℝ) (e : OpenPartialHomeomorph (ℂ × ℝ) N) (τ s : ℝ)
    (f' : N → ℝ) (R : Set N) : Prop where
  side_eq : s = 1 ∨ s = -1
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f'
  regular : ∀ x, f' x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f' x ≠ 0
  isCompact : IsCompact R
  subset : R ⊆ O
  isPreconnected : IsPreconnected R
  isPreconnected_disc : IsPreconnected (R ∩ {x | f x = 0})
  cap_eq : R ∩ {x | f' x = 0} = capMap e τ (-s) '' closedBall 0 1
  pos_iff : ∀ x ∉ R, 0 < f' x ↔ 0 < f x
  eq_zero_iff : ∀ x ∉ R, f' x = 0 ↔ f x = 0
  nonneg : ∀ x ∈ R, 0 ≤ f x
  nonpos : ∀ x ∈ R, f' x ≤ 0
  mem_band_iff : ∀ u : ℂ, ∀ t : ℝ, ‖u‖ = 1 → |t| ≤ 2 * τ → (e (u, t) ∈ R ↔ -τ ≤ s * t)
  eventually_mem : ∀ x ∈ R, f x = 0 → x ∉ e '' slab τ → ∀ᶠ y in 𝓝 x, f y = 0 → y ∈ R
  exists_cell : ∃ j : E3 → N, ContinuousOn j (closedBall 0 1) ∧ InjOn j (closedBall 0 1) ∧
    MapsTo j (closedBall 0 1) O ∧ ∀ K, IsPreconnected K → (K ∩ R).Nonempty →
      Disjoint K {x | f x = 0} → Disjoint K (e '' slab τ) → K ⊆ j '' closedBall 0 1
  exists_lift : ∀ g : N → Circle, ContinuousOn g R →
    ∃ θ : N → ℝ, ContinuousOn θ R ∧ ∀ x ∈ R, Circle.exp (θ x) = g x
  exists_deformation : ∀ A, IsClosed A → A ⊆ O → A ∩ R = R ∩ {x | f x = 0} →
    ∃ ρ, IsDeformedInto O (A ∪ R) A A ρ ∧ BijOn ρ (R ∩ {x | f' x = 0}) (R ∩ {x | f x = 0})

/-- A meridian disc whose rim bounds a disc in the edge gives a disc swap. -/
theorem exists_isDiscSwap [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N]
    (hB : SpheresBoundBalls O) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) (hz : {x | f x = 0} ⊆ O)
    (hdisc : ∀ d : ℂ → N, ContinuousOn d (closedBall 0 1) → MapsTo d (closedBall 0 1) O →
      MapsTo d (sphere 0 1) {x | f x = 0} → InjOn d (sphere 0 1) →
      ∃ q : ℂ → N, IsDiscMap q ∧ MapsTo q (closedBall 0 1) {x | f x = 0} ∧
        q '' sphere 0 1 = d '' sphere 0 1)
    (hcell : ∀ x, f x = 0 → ∀ j : E3 → N, ContinuousOn j (closedBall 0 1) →
      InjOn j (closedBall 0 1) → MapsTo j (closedBall 0 1) O →
      ¬ connectedComponentIn {y | f y = 0} x ⊆ j '' closedBall 0 1)
    (he : IsMeridianChart f e) (hτ : 0 < τ) (hsrc : slab (2 * τ) ⊆ e.source)
    (heO : e.target ⊆ O) : ∃ s f' R, IsDiscSwap O f e τ s f' R := by
  classical
  have hX : HasPlaneCharts {x // f x = 0} := hasPlaneCharts_of_manifoldInterior_eq_univ
    (compl_empty_iff.1 (manifoldBoundary_zeros_eq_empty hf hreg))
  have hsub : slab τ ⊆ e.source := fun p hp => hsrc
    ⟨closedBall_subset_closedBall (by linarith) hp.1, Icc_subset_Icc (by linarith)
      (by linarith) hp.2⟩
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, (z, (0 : ℝ)) ∈ e.source := fun z hz => he.disc_subset
    ⟨hz, rfl⟩
  obtain ⟨q₀, hq₀, hq₀z, hq₀r⟩ := hdisc (fun z => e (z, (0 : ℝ)))
    (e.continuousOn.comp (by fun_prop) hmem) (fun z hz => heO (e.map_source (hmem z hz)))
    (fun z hz => (he.eq_zero_iff _ (hmem z (sphere_subset_closedBall hz))).2
      (mem_sphere_zero_iff_norm.1 hz))
    fun z hz w hw h => congrArg Prod.fst
      (e.injOn (hmem z (sphere_subset_closedBall hz)) (hmem w (sphere_subset_closedBall hw)) h)
  obtain ⟨s, hs, q, hq, hqz, hrim, hside⟩ := he.exists_sideDisc hX hτ hsrc hq₀ hq₀z hq₀r
  obtain ⟨k, hc⟩ := he.exists_isHandleCut hf hreg hτ hsub
  obtain ⟨Φ, hΦ, hBO, hsph, hpos, hT, hmidB⟩ :=
    hc.exists_capBall hB he hz hX hcell hsrc heO hs hq hqz hrim hside
  set B := Φ.symm '' closedBall 0 1
  set T := {x | k x = 0} \ Φ.symm '' sphere 0 1
  set M := middleMap e τ '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1)
  set Q := q '' closedBall 0 1
  set C := capMap e τ s '' closedBall 0 1
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hs1' : |-s| = 1 := by rw [abs_neg, hs1]
  have hΦc : Continuous Φ.symm := by simpa [hΦ, ← continuousOn_univ] using Φ.continuousOn_symm
  have hΦi : Injective Φ.symm := fun a b h =>
    Φ.symm.injOn (show a ∈ Φ.symm.source by simp [hΦ]) (show b ∈ Φ.symm.source by simp [hΦ]) h
  have hBc : IsCompact B := (isCompact_closedBall _ _).image hΦc
  have hBB : B = Φ.symm '' ball 0 1 ∪ (Q ∪ C) := by rw [← hsph, ← image_union, ball_union_sphere]
  have hcapS : ∀ σ : ℝ, |σ| = 1 → capMap e τ σ '' closedBall 0 1 ⊆ e '' slab τ := by
    rintro σ hσ _ ⟨w, hw, rfl⟩
    exact mem_image_of_mem e (mem_slab_of_height hτ (mem_closedBall_zero_iff.1 hw) hσ.le)
  have hcapM : ∀ σ : ℝ, σ ∈ Icc (-1 : ℝ) 1 → capMap e τ σ '' closedBall 0 1 ⊆ M := by
    rintro σ hσ _ ⟨w, hw, rfl⟩
    exact ⟨(w, σ), ⟨hw, hσ⟩, rfl⟩
  have hsI : s ∈ Icc (-1 : ℝ) 1 := abs_le.1 hs1.le
  have hMs : M ⊆ e '' slab τ := by
    rintro _ ⟨⟨w, u⟩, ⟨hw, hu⟩, rfl⟩
    exact mem_image_of_mem e (mem_slab_of_height hτ (mem_closedBall_zero_iff.1 hw) (abs_le.2 hu))
  have hcont := (middleMap_spec (e := e) hτ hsub).1
  have hCc : IsCompact (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hMc : IsCompact M := hCc.image_of_continuousOn hcont
  have hMp : IsPreconnected M :=
    ((convex_closedBall (0 : ℂ) 1).isPreconnected.prod isPreconnected_Icc).image _ hcont
  -- the old zeros in the middle and in the ball
  set band' := e '' (sphere (0 : ℂ) 1 ×ˢ Icc (-τ) τ)
  have hband' : band' ⊆ M ∩ {x | f x = 0} := by
    rintro _ ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
    have hu1 := mem_sphere_zero_iff_norm.1 hu
    have hp : (u, t) ∈ slab τ := ⟨mem_closedBall_zero_iff.2 (by linarith), ht⟩
    exact ⟨(mem_image_middleMap_iff hτ hsub (hsub hp)).2
      ⟨hu1.le, (handleHeight_of_norm_eq hu1).symm ▸ abs_le.2 ht⟩,
      (he.eq_zero_iff _ (hsub hp)).2 hu1⟩
  have hMf : M ∩ {x | f x = 0} = band' := by
    refine Subset.antisymm ?_ hband'
    rintro x ⟨hxM, hx0⟩
    obtain ⟨p, hp, rfl⟩ := hMs hxM
    exact mem_image_of_mem e ⟨mem_sphere_zero_iff_norm.2 ((he.eq_zero_iff p (hsub hp)).1 hx0), hp.2⟩
  have hcrim : ∀ σ : ℝ, |σ| = 1 → ∀ x ∈ capMap e τ σ '' closedBall 0 1, f x = 0 →
      x ∈ (fun u => e (u, σ * τ)) '' sphere 0 1 := by
    rintro σ hσ _ ⟨w, hw, rfl⟩ h0
    have hw1 := (he.eq_zero_iff _
      (hsub (mem_slab_of_height hτ (mem_closedBall_zero_iff.1 hw) hσ.le))).1 h0
    exact ⟨w, mem_sphere_zero_iff_norm.2 hw1, by simp [capMap, handleHeight_of_norm_eq hw1]⟩
  have hBk : ∀ x ∈ B, 0 ≤ k x ∧ (k x = 0 → x ∈ Q ∪ C) := by
    intro x hx
    rcases (hBB ▸ hx : x ∈ Φ.symm '' ball 0 1 ∪ (Q ∪ C)) with ⟨a, ha, rfl⟩ | hx
    · exact ⟨(hpos a ha).le, fun h => absurd h (hpos a ha).ne'⟩
    · refine ⟨ge_of_eq ?_, fun _ => hx⟩
      rcases hx with hx | ⟨w, hw, rfl⟩
      · by_cases hxs : x ∈ e '' slab τ
        · obtain ⟨⟨u, t⟩, hp, rfl⟩ := hxs
          have hu : ‖u‖ = 1 := by
            obtain ⟨z, hz', h⟩ := hx
            exact (he.eq_zero_iff _ (hsub hp)).1 (h ▸ hqz hz')
          have ht := (hside u t hu ((abs_le.2 hp.2).trans (by linarith))).1 hx
          have h1 : |t| = τ := (abs_le.2 hp.2).antisymm <| ht.trans <|
            (le_abs_self _).trans_eq (by rw [abs_mul, hs1, one_mul])
          refine (hc.eq_zero_iff_chart _ (hsub hp)).2 ?_
          rw [handleModel_of_le hτ h1.ge, hu]
          norm_num
        · obtain ⟨z, hz', rfl⟩ := hx
          exact (hc.eq_zero_iff _ hxs).2 (hqz hz')
      · exact hc.apply_capMap hs1 (mem_closedBall_zero_iff.1 hw)
  have hBf : B ∩ {x | f x = 0} = Q := by
    refine Subset.antisymm ?_ fun x hx => ⟨hBB ▸ .inr (.inl hx), ?_⟩
    · rintro x ⟨hxB, hx0⟩
      have hk0 : k x = 0 := by
        by_cases hxs : x ∈ e '' slab τ
        · obtain ⟨p, hp, rfl⟩ := hxs
          refine le_antisymm (not_lt.1 fun h => ?_) (hBk _ hxB).1
          have h1 := (hc.pos_iff_chart p (hsub hp)).1 h
          have h2 := handleModel_le τ p
          rw [(he.eq_zero_iff p (hsub hp)).1 hx0] at h2
          linarith
        · exact (hc.eq_zero_iff x hxs).2 hx0
      rcases (hBk x hxB).2 hk0 with h | h
      · exact h
      · exact image_mono sphere_subset_closedBall (hrim.symm ▸ hcrim s hs1 x h hx0)
    · obtain ⟨z, hz', rfl⟩ := hx
      exact hqz hz'
  have hBM : B ∩ M = C := by
    refine Subset.antisymm (fun x hx => hmidB ⟨hx.2, hx.1⟩) fun x hx =>
      ⟨hBB ▸ .inr (.inr hx), hcapM s hsI hx⟩
  have hTB : Disjoint T B := disjoint_left.2 fun x hx hxB => hx.2 (hsph ▸ (hBk x hxB).2 hx.1)
  -- the new function
  have hW : IsOpen (B ∪ {x | k x < 0}) := isOpen_closedBall_image_union_neg hc.contMDiff hc.regular
    hΦ hT hpos (fun x => ⟨fun h => or_iff_not_imp_right.2 fun h' => ⟨h, h'⟩, fun h =>
      h.elim (fun h => h.1) fun h => by
        rw [hsph] at h
        exact le_antisymm (not_lt.1 fun hp => by
          rcases h with hx | ⟨w, hw, rfl⟩
          · by_cases hxs : x ∈ e '' slab τ
            · obtain ⟨p, hp', rfl⟩ := hxs
              have h1 := (hc.pos_iff_chart p (hsub hp')).1 hp
              have h2 := handleModel_le τ p
              obtain ⟨z, hz', hze⟩ := hx
              rw [(he.eq_zero_iff p (hsub hp')).1 (hze ▸ hqz hz')] at h2
              linarith
            · obtain ⟨z, hz', rfl⟩ := hx
              exact hp.ne' ((hc.eq_zero_iff _ hxs).2 (hqz hz'))
          · exact hp.ne' (hc.apply_capMap hs1 (mem_closedBall_zero_iff.1 hw)))
          (hBk x (hBB ▸ .inr h)).1⟩) hTB
  have := Manifold.locallyCompact_of_finiteDimensional (M := N) (𝓡 3)
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 3)
    hW.isClosed_compl hBc.isClosed (disjoint_compl_left.mono_right subset_union_left)
  have hχs : tsupport χ ⊆ B ∪ {x | k x < 0} := fun x hx => by
    by_contra h
    exact notMem_tsupport_iff_eventuallyEq.2 (hχ0.filter_mono (nhds_le_nhdsSet h)) hx
  set f' : N → ℝ := fun x => k x + χ x * (-1 - k x)
  have hfB : ∀ x ∈ B, f' x = -1 := fun x hx => by
    simp [f', hχ1.self_of_nhdsSet x hx]
  have hfnot : ∀ x ∉ B, (0 < f' x ↔ 0 < k x) ∧ (f' x = 0 ↔ k x = 0) := fun x hx => by
    by_cases hxs : x ∈ tsupport χ
    · have hk : k x < 0 := (hχs hxs).resolve_left hx
      have hf0 : f' x < 0 := by
        obtain ⟨h0, h1⟩ := hχI x
        show k x + χ x * (-1 - k x) < 0
        rcases h1.lt_or_eq with h | h
        · nlinarith [mul_pos (sub_pos.2 h) (neg_pos.2 hk)]
        · rw [h]; linarith
      exact ⟨iff_of_false hf0.not_gt hk.not_gt, iff_of_false hf0.ne hk.ne⟩
    · simp [f', image_eq_zero_of_notMem_tsupport hxs]
  have hfs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f' :=
    hc.contMDiff.add (χ.contMDiff.mul (contMDiff_const.sub hc.contMDiff))
  set R := B ∪ M
  have hMfs : ∀ x ∈ M, 0 ≤ f x ∧ k x ≤ 0 := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := hMs hx
    obtain ⟨hw, ht⟩ := (mem_image_middleMap_iff hτ hsub (hsub hp)).1 hx
    refine ⟨(he.nonneg_iff (hsub hp)).2 hw, not_lt.1 fun h => ?_⟩
    have h1 := (hc.pos_iff_chart p (hsub hp)).1 h
    rcases ht.lt_or_eq with ht | ht
    · exact h1.not_gt ((handleModel_neg_iff hτ hw).2 ht)
    · exact h1.ne' ((handleModel_eq_zero_iff hτ hw (abs_le.2 hp.2)).2 ht)
  -- the new zeros in the region
  have hcap : R ∩ {x | f' x = 0} = capMap e τ (-s) '' closedBall 0 1 := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro x ⟨hxR, hx0⟩
      have hxB : x ∉ B := fun h => by
        have h1 : f' x = 0 := hx0
        rw [hfB x h] at h1
        norm_num at h1
      obtain ⟨p, hp, rfl⟩ := hMs (hxR.resolve_left hxB)
      refine (hc.mem_caps_of_eq_zero hs hp ((hfnot _ hxB).2.1 hx0)).resolve_left fun h => hxB ?_
      exact hBB ▸ .inr (.inr h)
    · have hxM : x ∈ M := hcapM (-s) (abs_le.1 hs1'.le) hx
      have hxB : x ∉ B := fun h => by
        obtain ⟨v, hv, hvx⟩ := (hBM.subset ⟨h, hxM⟩ : x ∈ C)
        obtain ⟨w, hw, rfl⟩ := hx
        have h' := Prod.ext_iff.1 (e.injOn
          (hsub (mem_slab_of_height hτ (mem_closedBall_zero_iff.1 hv) hs1.le))
          (hsub (mem_slab_of_height hτ (mem_closedBall_zero_iff.1 hw) hs1'.le)) hvx)
        obtain rfl : v = w := h'.1
        have h2 : s * handleHeight τ v = -s * handleHeight τ v := h'.2
        have h3 := mul_right_cancel₀ (handleHeight_mem hτ (mem_closedBall_zero_iff.1 hw)).1.ne' h2
        rcases hs with rfl | rfl <;> norm_num at h3
      refine ⟨.inr hxM, (hfnot x hxB).2.2 ?_⟩
      obtain ⟨w, hw, rfl⟩ := hx
      exact hc.apply_capMap hs1' (mem_closedBall_zero_iff.1 hw)
  have hRf : R ∩ {x | f x = 0} = Q ∪ band' := by rw [union_inter_distrib_right, hBf, hMf]
  have hbandp : IsPreconnected band' := ((isPreconnected_sphere
    (by simp [Complex.rank_real_complex])
    0 1).prod isPreconnected_Icc).image e (e.continuousOn.mono fun p hp => hsub
      ⟨mem_closedBall_zero_iff.2 (by linarith [mem_sphere_zero_iff_norm.1 hp.1]), hp.2⟩)
  have hrimband : ∀ σ : ℝ, |σ| ≤ 1 → (fun u => e (u, σ * τ)) '' sphere 0 1 ⊆ band' := by
    rintro σ hσ _ ⟨u, hu, rfl⟩
    refine mem_image_of_mem e ⟨hu, abs_le.1 ?_⟩
    rw [abs_mul, abs_of_pos hτ]
    exact mul_le_of_le_one_left hτ.le hσ
  refine ⟨s, f', R, hs, hfs, fun x hx => ?_, hBc.union hMc, union_subset hBO
    ((hMs.trans (image_mono hsub)).trans (e.image_source_eq_target.subset.trans heO)),
    ?_, ?_, hcap, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- regular
    have hxB : x ∉ B := fun h => by rw [hfB x h] at hx; norm_num at hx
    have hk0 := (hfnot x hxB).2.1 hx
    have hev : f' =ᶠ[𝓝 x] k := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h =>
        (hχs h).elim hxB fun h' => (show k x < 0 from h').ne hk0] with y hy
      simp [f', image_eq_zero_of_notMem_tsupport hy]
    rw [hev.mfderiv_eq]
    exact hc.regular x hk0
  · -- connected
    exact ((convex_closedBall (0 : E3) 1).isPreconnected.image _ hΦc.continuousOn).union'
      ⟨capMap e τ s 0, hBM.symm.subset (mem_image_of_mem _ (mem_closedBall_self zero_le_one))⟩ hMp
  · rw [hRf]
    refine IsPreconnected.union' ⟨e (1, s * τ), ?_, hrimband s hs1.le ⟨1, by simp, rfl⟩⟩
      hq.isPreconnected_image hbandp
    exact image_mono sphere_subset_closedBall (hrim.symm ▸ ⟨1, by simp, rfl⟩)
  · intro x hx
    have hxB : x ∉ B := fun h => hx (.inl h)
    rw [(hfnot x hxB).1]
    by_cases hxs : x ∈ e '' slab τ
    · obtain ⟨p, hp, rfl⟩ := hxs
      rw [hc.pos_iff_chart p (hsub hp), he.pos_iff p (hsub hp)]
      by_cases hw : ‖p.1‖ ≤ 1
      · have hH : handleHeight τ p.1 < |p.2| := not_le.1 fun h => hx
          (.inr ((mem_image_middleMap_iff hτ hsub (hsub hp)).2 ⟨hw, h⟩))
        have hne : ‖p.1‖ ≠ 1 := fun h => by
          rw [handleHeight_of_norm_eq h] at hH
          linarith [abs_le.2 hp.2]
        refine iff_of_true (lt_of_le_of_ne ((handleModel_nonneg_iff hτ hw).2 hH.le) fun h => ?_)
          (hw.lt_of_ne hne)
        exact hH.ne' ((handleModel_eq_zero_iff hτ hw (abs_le.2 hp.2)).1 h.symm)
      · exact iff_of_false
          ((handleModel_le τ p).trans_lt (by nlinarith [not_le.1 hw])).not_gt (by linarith)
    · exact hc.pos_iff x hxs
  · intro x hx
    have hxB : x ∉ B := fun h => hx (.inl h)
    rw [(hfnot x hxB).2]
    by_cases hxs : x ∈ e '' slab τ
    · obtain ⟨p, hp, rfl⟩ := hxs
      rw [hc.eq_zero_iff_chart p (hsub hp), he.eq_zero_iff p (hsub hp)]
      by_cases hw : ‖p.1‖ ≤ 1
      · have hH : handleHeight τ p.1 < |p.2| := not_le.1 fun h => hx
          (.inr ((mem_image_middleMap_iff hτ hsub (hsub hp)).2 ⟨hw, h⟩))
        refine iff_of_false (fun h => hH.ne' ((handleModel_eq_zero_iff hτ hw (abs_le.2 hp.2)).1 h))
          fun h => ?_
        rw [handleHeight_of_norm_eq h] at hH
        linarith [abs_le.2 hp.2]
      · exact iff_of_false
          ((handleModel_le τ p).trans_lt (by nlinarith [not_le.1 hw])).ne (by linarith)
    · exact hc.eq_zero_iff x hxs
  · rintro x (hx | hx)
    · by_cases hxs : x ∈ e '' slab τ
      · obtain ⟨p, hp, rfl⟩ := hxs
        refine (he.nonneg_iff (hsub hp)).2 ?_
        have h1 : 0 ≤ handleModel τ p := by
          rw [le_iff_lt_or_eq, ← hc.pos_iff_chart p (hsub hp), eq_comm,
            ← hc.eq_zero_iff_chart p (hsub hp), eq_comm, ← le_iff_lt_or_eq]
          exact (hBk _ hx).1
        nlinarith [handleModel_le τ p, norm_nonneg p.1]
      · have := (hBk x hx).1
        rw [le_iff_lt_or_eq, hc.pos_iff x hxs, eq_comm, hc.eq_zero_iff x hxs, eq_comm,
          ← le_iff_lt_or_eq] at this
        exact this
    · exact (hMfs x hx).1
  · intro x hx
    by_cases hxB : x ∈ B
    · rw [hfB x hxB]
      norm_num
    · exact not_lt.1 fun h => (hMfs x (hx.resolve_left hxB)).2.not_gt ((hfnot x hxB).1.1 h)
  · -- the bands beside the rim
    intro u t hu ht
    have hp : (u, t) ∈ e.source :=
      hsrc ⟨mem_closedBall_zero_iff.2 (by linarith), abs_le.1 ht⟩
    have h0 : f (e (u, t)) = 0 := (he.eq_zero_iff _ hp).2 hu
    have hM : e (u, t) ∈ M ↔ |t| ≤ τ := by
      rw [mem_image_middleMap_iff hτ hsub hp, handleHeight_of_norm_eq hu, and_iff_right hu.le]
    have hB' : e (u, t) ∈ B ↔ τ ≤ s * t :=
      ⟨fun h => (hside u t hu ht).1 (hBf.subset ⟨h, h0⟩),
        fun h => (hBf.symm.subset ((hside u t hu ht).2 h)).1⟩
    rw [mem_union, hB', hM]
    obtain ⟨h1, h2⟩ := abs_le.1 ht
    constructor
    · rintro (h | h)
      · linarith
      · obtain ⟨h3, h4⟩ := abs_le.1 h
        rcases hs with rfl | rfl <;> linarith
    · intro h
      refine (le_or_gt τ (s * t)).imp id fun h' => abs_le.2 ?_
      rcases hs with rfl | rfl <;> constructor <;> linarith
  · -- inner points of the disc
    intro x hxR hx0 hxs
    have hxQ : x ∈ Q := hBf.subset ⟨hxR.resolve_right fun h => hxs (hMs h), hx0⟩
    obtain ⟨z, hz', rfl⟩ := hxQ
    have hz1 : ‖z‖ < 1 := (mem_closedBall_zero_iff.1 hz').lt_of_ne fun h1 => by
      obtain ⟨v, hv, hve⟩ := hrim.subset ⟨z, mem_sphere_zero_iff_norm.2 h1, rfl⟩
      exact hxs (hve ▸ mem_image_of_mem e ⟨mem_closedBall_zero_iff.2
        (by linarith [mem_sphere_zero_iff_norm.1 hv]),
        abs_le.1 (by rw [abs_mul, hs1, abs_of_pos hτ, one_mul])⟩)
    let Q' : ℂ → {x // f x = 0} := fun w => if hw : w ∈ closedBall (0 : ℂ) 1
      then ⟨q w, hqz hw⟩ else ⟨q z, hx0⟩
    have hQ' : ∀ w ∈ closedBall (0 : ℂ) 1, (Q' w : N) = q w := fun w hw => by
      simp only [Q', dif_pos hw]
    have hQd : IsDiscMap Q' :=
      ⟨Topology.IsInducing.subtypeVal.continuousOn_iff.2 (hq.continuousOn.congr hQ'),
        fun a ha c hc h => hq.injOn ha hc (by rw [← hQ' a ha, h, hQ' c hc])⟩
    obtain ⟨V, hV, hVQ⟩ := isOpen_induced_iff.1 (hQd.isOpen_image_ball hX)
    have hxV : q z ∈ V := by
      have := (Set.ext_iff.1 hVQ (Q' z)).2 (mem_image_of_mem Q' (mem_ball_zero_iff.2 hz1))
      rwa [mem_preimage, hQ' z hz'] at this
    refine eventually_of_mem (hV.mem_nhds hxV) fun y hy h0 => ?_
    obtain ⟨w, hw, hwe⟩ := (Set.ext_iff.1 hVQ ⟨y, h0⟩).1 hy
    exact .inl (hBB ▸ .inr (.inl ⟨w, ball_subset_closedBall hw,
      (hQ' w (ball_subset_closedBall hw)).symm.trans (congrArg Subtype.val hwe)⟩))
  · -- a connected set in the region off the zeros and the slab lies in the ball
    refine ⟨Φ.symm, hΦc.continuousOn, hΦi.injOn, mapsTo_iff_image_subset.2 hBO,
      fun K hK hKR hKf hKs => ?_⟩
    have hKo : ∀ x ∈ K, x ∉ Q ∪ C := fun x hx h => h.elim
      (fun h => disjoint_left.1 hKf hx (hBf.symm.subset h).2)
      fun h => disjoint_left.1 hKs hx (hcapS s hs1 h)
    refine (hK.subset_left_of_subset_union
      (Φ.isOpen_image_symm_of_subset_target isOpen_ball (by simp [hΦ])) hBc.isClosed.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall))
      (fun x hx => (em (x ∈ B)).imp (fun h =>
        ((hBB ▸ h : x ∈ Φ.symm '' ball 0 1 ∪ (Q ∪ C))).resolve_right (hKo x hx)) id) ?_).trans
      (image_mono ball_subset_closedBall)
    obtain ⟨x, hxK, hxR⟩ := hKR
    have hxB : x ∈ B := hxR.resolve_right fun h => disjoint_left.1 hKs hxK (hMs h)
    exact ⟨x, hxK, ((hBB ▸ hxB : x ∈ Φ.symm '' ball 0 1 ∪ (Q ∪ C))).resolve_right (hKo x hxK)⟩
  · -- lifts
    intro g hg
    refine exists_circleLift_union hBc.isClosed hMc.isClosed
      (hBM.symm ▸ (isDiscMap_capMap hτ hsub hs1).isPreconnected_image)
      (exists_circleLift_of_cell (isCompact_closedBall 0 1) (convex_closedBall 0 1)
        (nonempty_closedBall.2 zero_le_one) hΦc.continuousOn hΦi.injOn
        (hg.mono subset_union_left))
      (exists_circleLift_of_cell hCc ((convex_closedBall (0 : ℂ) 1).prod (convex_Icc _ _))
        ((nonempty_closedBall.2 zero_le_one).prod (nonempty_Icc.2 (by norm_num))) hcont
        (middleMap_spec hτ hsub).2 (hg.mono subset_union_right))
  · -- first the middle onto the band and the cap, then the ball onto the disc
    intro A hA hAO hAR
    rw [hRf] at hAR
    set D₁ := bandCapMap e τ s '' closedBall 0 1
    have hd₁ := isDiscMap_bandCapMap hτ hsub hs1
    have hD₁ : D₁ = C ∪ band' := bandCapMap_image hτ hs1
    have hcap' := isDiscMap_capMap hτ hsub hs1'
    have hrim₁ : bandCapMap e τ s '' sphere 0 1 = capMap e τ (-s) '' sphere 0 1 := by
      rw [capMap_image_sphere]
      refine image_congr fun z hz => ?_
      have h1 := mem_sphere_zero_iff_norm.1 hz
      simp only [bandCapMap, h1, show ¬(1 : ℝ) ≤ 1 / 2 by norm_num, if_false, inv_one, one_smul]
      congr 2
      ring
    have hP₁ : (C ∪ band') ∩ capMap e τ (-s) '' closedBall 0 1 ⊆
        capMap e τ (-s) '' sphere 0 1 := by
      rintro _ ⟨hx, w, hw, rfl⟩
      rcases hx with hx | hx
      · have : capMap e τ (-s) w ∈ R ∩ {x | f' x = 0} := hcap.symm ▸ ⟨w, hw, rfl⟩
        have h1 : f' (capMap e τ (-s) w) = 0 := this.2
        rw [hfB _ (hBB ▸ .inr (.inr hx))] at h1
        norm_num at h1
      · refine mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 ((he.eq_zero_iff _
          (hsub (mem_slab_of_height hτ (mem_closedBall_zero_iff.1 hw) hs1'.le))).1 ?_))
        exact (hband' hx).2
    have hD₁c : IsClosed (C ∪ band') := hD₁ ▸ hd₁.isCompact_image.isClosed
    obtain ⟨φ₁, hφ₁, hφ₁P, hφ₁b⟩ := hcap'.exists_transfer hd₁ hrim₁ hD₁c hP₁
    have hABM : (A ∪ B) ∩ M ⊆ C ∪ band' := by
      rintro x ⟨hx | hx, hxM⟩
      · rcases hAR.subset ⟨hx, .inr hxM⟩ with h | h
        · exact .inl (hBM.subset ⟨hBB ▸ .inr (.inl h), hxM⟩)
        · exact .inr h
      · exact .inl (hBM.subset ⟨hx, hxM⟩)
    have hD₁M : D₁ ⊆ M := hD₁.subset.trans
      (union_subset (hcapM s hsI) (hband'.trans inter_subset_left))
    obtain ⟨ρ₁, hρ₁, hρ₁φ, -⟩ := exists_isDeformedInto_disc hCc
      ((convex_closedBall (0 : ℂ) 1).prod (convex_Icc _ _)) hcont (middleMap_spec hτ hsub).2
      (O := O) (mapsTo_iff_image_subset.2
        ((hMs.trans (image_mono hsub)).trans (e.image_source_eq_target.subset.trans heO)))
      (hA.union hBc.isClosed) (union_subset hAO hBO) hMc.isClosed subset_rfl
      (hD₁c.union hcap'.isCompact_image.isClosed) (hABM.trans subset_union_left) hd₁ hD₁M hφ₁
      (fun x hx => hx.elim (fun h => show φ₁ x ∈ D₁ by rw [hφ₁P h]; exact hD₁ ▸ h) fun h =>
        hφ₁b.mapsTo h)
      fun x hx => hφ₁P (hABM hx)
    -- then the ball
    have hcs := isDiscMap_capMap hτ hsub hs1
    obtain ⟨φ₂, hφ₂, hφ₂P, hφ₂b⟩ := hcs.exists_transfer hq
      (by rw [hrim, capMap_image_sphere]) hq.isCompact_image.isClosed (by
        rintro x ⟨⟨z, hz', rfl⟩, hx⟩
        rw [capMap_image_sphere]
        exact hcrim s hs1 _ hx (hqz hz'))
    have hAB : A ∩ B ⊆ Q := fun x hx => by
      have h : x ∈ Q ∪ band' := hAR.subset ⟨hx.1, .inl hx.2⟩
      refine h.elim id fun h => hBf.subset ⟨hx.2, (hband' h).2⟩
    have hQA : Q ⊆ A := fun x hx => (hAR.symm.subset (.inl hx)).1
    have hbA : band' ⊆ A := fun x hx => (hAR.symm.subset (.inr hx)).1
    obtain ⟨ρ₂, hρ₂, hρ₂φ, -⟩ := exists_isDeformedInto_disc (isCompact_closedBall (0 : E3) 1)
      (convex_closedBall 0 1) hΦc.continuousOn hΦi.injOn (O := O)
      (mapsTo_iff_image_subset.2 hBO) hA hAO hBc.isClosed subset_rfl
      (hq.isCompact_image.isClosed.union hcs.isCompact_image.isClosed)
      (hAB.trans subset_union_left) hq (hBB ▸ subset_union_left.trans subset_union_right) hφ₂
      (fun x hx => hx.elim (fun h => show φ₂ x ∈ Q by rw [hφ₂P h]; exact h) fun h =>
        hφ₂b.mapsTo h)
      fun x hx => hφ₂P (hAB hx)
    have hT₁ : (A ∪ B) ∪ D₁ = A ∪ B := union_eq_left.2 (hD₁.subset.trans (union_subset
      (fun x hx => .inr (hBB ▸ .inr (.inr hx))) (hbA.trans subset_union_left)))
    have hT₂ : A ∪ Q = A := union_eq_left.2 hQA
    have hρ : IsDeformedInto O (A ∪ R) A A (ρ₂ ∘ ρ₁) := by
      refine IsDeformedInto.comp (T := A ∪ B)
        ⟨?_, ?_, hρ₁.eqOn.mono subset_union_left, ?_⟩
        ⟨hρ₂.continuousOn, hρ₂.mapsTo.mono_right hT₂.subset, hρ₂.eqOn, hρ₂.exists_homotopy⟩
      all_goals rw [show A ∪ R = (A ∪ B) ∪ M from (union_assoc A B M).symm]
      · exact hρ₁.continuousOn
      · exact hρ₁.mapsTo.mono_right hT₁.subset
      · exact hρ₁.exists_homotopy
    refine ⟨ρ₂ ∘ ρ₁, hρ, ?_⟩
    rw [hcap, hRf]
    have h₁ : (capMap e τ (-s) '' closedBall 0 1).EqOn ρ₁ φ₁ := fun x hx =>
      hρ₁φ ⟨.inr hx, hcapM (-s) (abs_le.1 hs1'.le) hx⟩
    refine BijOn.comp (t := D₁) ?_ (hφ₁b.congr h₁.symm)
    have hE₂ : C.EqOn ρ₂ φ₂ := fun x hx => hρ₂φ ⟨.inr hx, hBB ▸ .inr (.inr hx)⟩
    have hE₃ : band'.EqOn ρ₂ id := fun x hx => hρ₂.eqOn (hbA hx)
    rw [hD₁]
    refine BijOn.union (hφ₂b.congr hE₂.symm) ((bijOn_id band').congr hE₃.symm) ?_
    intro x hx y hy hxy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hφ₂b.injOn hx hy (by rw [← hE₂ hx, ← hE₂ hy, hxy])
    · rw [hE₂ hx, hE₃ hy, id_eq] at hxy
      obtain ⟨z, hz', hze⟩ : φ₂ x ∈ Q := hφ₂b.mapsTo hx
      have hyQ : y ∈ Q := hxy ▸ ⟨z, hz', hze⟩
      have hyC : y ∈ C := hBM.subset ⟨hBB ▸ .inr (.inl hyQ), (hband' hy).1⟩
      exact hφ₂b.injOn hx hyC (hxy.trans (hφ₂P hyQ).symm)
    · rw [hE₂ hy, hE₃ hx, id_eq] at hxy
      have hxQ : x ∈ Q := hxy.symm ▸ hφ₂b.mapsTo hy
      have hxC : x ∈ C := hBM.subset ⟨hBB ▸ .inr (.inl hxQ), (hband' hx).1⟩
      exact hφ₂b.injOn hxC hy ((hφ₂P hxQ).trans hxy)
    · rwa [hE₃ hx, hE₃ hy] at hxy

end Canon.Chartwise
