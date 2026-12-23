/-
Conformal discs of a simply connected Riemann surface that is not compact.
-/
import Canon.Lemmas.FloerAnalysis.NICE.ConformalMap
import Canon.Lemmas.Port.Manifold.Surface.OpenPlane
import Canon.Lemmas.Port.Topology.Plane.RiemannMap
import Canon.Lemmas.Port.Topology.Plane.Separation
import Canon.Lemmas.Port.Topology.Plane.SimplyConnected
import Canon.Lemmas.RiemannSurface.InverseHolomorphic
import Canon.Lemmas.Surface.PlaneChartsDomain

/-!
# Conformal discs of a plane

A simply connected Riemann surface that is not compact is homeomorphic to the plane.  Around a
compact set lies a circle of this plane; finitely many closed coordinate discs cover the circle and
miss the compact set.  The component of the compact set off these discs is a plane domain each of
whose boundary points is on the rim of a coordinate disc outside it, where the logarithm of the
distance to the centre is a barrier, so it is conformally the open unit disc.

## Main results

* `Surface.exists_conformalDisc`: compact sets lie in conformal discs.
-/

open Set Metric Topology Function Filter FloerAnalysis InnerProductSpace
open scoped Manifold ContDiff

noncomputable section

namespace Surface

/-- The complement of a component of the complement of a closed connected set is connected. -/
theorem isPreconnected_compl_connectedComponentIn {F : Set ℂ} (hF : IsClosed F)
    (hFc : IsPreconnected F) (hne : F.Nonempty) (z : ℂ) :
    IsPreconnected (connectedComponentIn Fᶜ z)ᶜ := by
  obtain ⟨c, hc⟩ := hne
  have hsub : F ⊆ (connectedComponentIn Fᶜ z)ᶜ :=
    subset_compl_comm.1 (connectedComponentIn_subset Fᶜ z)
  refine isPreconnected_of_forall c fun y hy => ?_
  by_cases hyF : y ∈ F
  · exact ⟨F, hsub, hc, hyF, hFc⟩
  set C := connectedComponentIn Fᶜ y
  have hmeet : (closure C ∩ F).Nonempty := by
    by_contra h
    have hcl : closure C ⊆ Fᶜ := fun x hx hxF => h ⟨x, hx, hxF⟩
    have hclC : closure C ⊆ C := isPreconnected_connectedComponentIn.closure
      |>.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hyF)) hcl
    have huniv : C = univ := IsClopen.eq_univ
      ⟨closure_subset_iff_isClosed.1 hclC, hF.isOpen_compl.connectedComponentIn⟩
      ⟨y, mem_connectedComponentIn hyF⟩
    exact connectedComponentIn_subset Fᶜ y (huniv ▸ mem_univ c : c ∈ C) hc
  have hdisj : Disjoint C (connectedComponentIn Fᶜ z) := disjoint_left.2 fun x hx hx' =>
    hy ((connectedComponentIn_eq hx').trans (connectedComponentIn_eq hx).symm ▸
      mem_connectedComponentIn hyF)
  refine ⟨F ∪ closure C, union_subset hsub (subset_compl_iff_disjoint_right.2
    (hdisj.closure_left hF.isOpen_compl.connectedComponentIn)), Or.inl hc,
    Or.inr (subset_closure (mem_connectedComponentIn hyF)), ?_⟩
  obtain ⟨x, hx, hxF⟩ := hmeet
  exact hFc.union x hxF hx isPreconnected_connectedComponentIn.closure

/-- A bounded plane domain with connected complement is the image of the plane under an open
embedding. -/
theorem exists_isOpenEmbedding_range_eq {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : Bornology.IsBounded Ω) (hcompl : IsPreconnected Ωᶜ) :
    ∃ ψ : ℂ → ℂ, IsOpenEmbedding ψ ∧ range ψ = Ω := by
  obtain ⟨f, g, hf, hfm, hg, hgm, hinv⟩ := Port.exists_invOn_ball_of_hasLogOn hΩ hc hb
    fun u hu hu0 => Port.hasLogOn_of_isPreconnected_compl hΩ hb hcompl hu.continuousOn hu0
  set u : ℂ → ℂ := fun z => (Homeomorph.unitBall z : ball (0 : ℂ) 1)
  have hu : IsOpenEmbedding u := isOpen_ball.isOpenEmbedding_subtypeVal.comp
    Homeomorph.unitBall.isOpenEmbedding
  have hum : ∀ z, u z ∈ ball (0 : ℂ) 1 := fun z => (Homeomorph.unitBall z).2
  refine ⟨f ∘ u, .of_continuous_injective_isOpenMap
    (hf.continuousOn.comp_continuous hu.continuous hum)
    (fun a b h => hu.injective (hinv.1.injOn (hum a) (hum b) h)) fun V hV => ?_, ?_⟩
  · have : (f ∘ u) '' V = Ω ∩ g ⁻¹' (u '' V) := by
      refine Subset.antisymm ?_ fun x ⟨hx, z, hz, hzx⟩ => ⟨z, hz, ?_⟩
      · rintro _ ⟨z, hz, rfl⟩
        exact ⟨hfm (hum z), z, hz, (hinv.1 (hum z)).symm⟩
      · show f (u z) = x
        rw [hzx, hinv.2 hx]
    rw [this]
    exact hg.continuousOn.isOpen_inter_preimage hΩ (hu.isOpenMap _ hV)
  · refine Subset.antisymm (range_subset_iff.2 fun z => hfm (hum z)) fun x hx =>
      ⟨Homeomorph.unitBall.symm ⟨g x, hgm hx⟩, ?_⟩
    simp [u, hinv.2 hx]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- A domain has a barrier at a boundary point on the rim of a coordinate disc that it misses. -/
theorem exists_barrier_of_chartDisc {W : Set S} {y z : S} {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : closedBall a (2 * ρ) ⊆ (chartAt ℂ y).target)
    (hdisj : Disjoint W ((chartAt ℂ y).symm '' closedBall a ρ))
    (hz : z ∈ (chartAt ℂ y).source) (hza : dist (chartAt ℂ y z) a = ρ) :
    ∃ b : S → ℝ, ContinuousOn b W ∧ (∀ x ∈ W, 0 < b x) ∧
      SupportedAbove W b ∧ Tendsto b (𝓝[W] z) (𝓝 0) := by
  classical
  set φ := chartAt ℂ y
  set N : Set S := φ.source ∩ φ ⁻¹' ball a (2 * ρ)
  have hN : IsOpen N := φ.isOpen_inter_preimage isOpen_ball
  have hout : ∀ x ∈ W, x ∈ φ.source → ρ < ‖φ x - a‖ := fun x hx hxs => by
    by_contra! h
    exact disjoint_left.1 hdisj hx
      ⟨φ x, mem_closedBall.2 (by rwa [dist_eq_norm]), φ.left_inv hxs⟩
  set κ : ℝ := (Real.log 2)⁻¹
  have hκ : 0 < κ := inv_pos.2 (Real.log_pos one_lt_two)
  set u : S → ℝ := fun x => κ * (Real.log ‖φ x - a‖ - Real.log ρ)
  set b : S → ℝ := N.piecewise (fun x => min 1 (u x)) fun _ => 1
  have hb1 : ∀ x, b x ≤ 1 := fun x => by
    by_cases hx : x ∈ N <;> simp [b, hx]
  have huc : ∀ x ∈ φ.source, ρ ≤ ‖φ x - a‖ → ContinuousAt u x := fun x hx h =>
    continuousAt_const.mul ((((φ.continuousAt hx).sub continuousAt_const).norm.log
      (hρ.trans_le h).ne').sub continuousAt_const)
  refine ⟨b, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · refine ContinuousAt.continuousWithinAt ?_
    by_cases hxN : x ∈ φ.symm '' closedBall a (2 * ρ)
    · obtain ⟨w, hw, rfl⟩ := hxN
      have hs := φ.map_target (hsub hw)
      have hc : ContinuousAt (fun x => min 1 (u x)) (φ.symm w) :=
        continuousAt_const.min (huc _ hs (hout _ hx hs).le)
      refine hc.congr ?_
      filter_upwards [φ.open_source.mem_nhds hs] with x' hx's
      by_cases hx'N : x' ∈ N
      · simp [b, hx'N]
      have h2 : 2 * ρ ≤ ‖φ x' - a‖ := by
        by_contra! h
        exact hx'N ⟨hx's, mem_ball.2 (by rwa [dist_eq_norm])⟩
      have h1 : 1 ≤ u x' := by
        rw [show u x' = κ * (Real.log ‖φ x' - a‖ - Real.log ρ) from rfl,
          ← Real.log_div (by linarith) hρ.ne']
        calc (1 : ℝ) = κ * Real.log 2 := (inv_mul_cancel₀ (Real.log_pos one_lt_two).ne').symm
          _ ≤ κ * Real.log (‖φ x' - a‖ / ρ) := mul_le_mul_of_nonneg_left
              (Real.log_le_log two_pos ((le_div_iff₀ hρ).2 h2)) hκ.le
      simp [b, hx'N, h1]
    · have hcl : IsClosed (φ.symm '' closedBall a (2 * ρ)) :=
        ((isCompact_closedBall a _).image_of_continuousOn (φ.continuousOn_symm.mono hsub)).isClosed
      refine (continuousAt_const (y := (1 : ℝ))).congr ?_
      filter_upwards [hcl.isOpen_compl.mem_nhds hxN] with x' hx'
      exact (piecewise_eq_of_notMem N (fun x => min 1 (u x)) (fun _ => (1 : ℝ)) fun h => hx'
        ⟨φ x', ball_subset_closedBall h.2, φ.left_inv h.1⟩).symm
  · by_cases hxN : x ∈ N
    · simp only [b, piecewise_eq_of_mem _ _ _ hxN]
      exact lt_min one_pos (mul_pos hκ (sub_pos.2 (Real.log_lt_log hρ (hout x hx hxN.1))))
    · simp [b, hxN]
  · by_cases h1 : b x = 1
    · exact ⟨fun _ => 1, Eventually.of_forall fun _ => harmonicInCharts_const 1,
        Eventually.of_forall hb1, h1⟩
    have hxN : x ∈ N := by_contra fun h => h1 (by simp [b, h])
    have hbx : b x = u x := by
      simp only [b, piecewise_eq_of_mem _ _ _ hxN] at h1 ⊢
      exact min_eq_right (le_of_not_ge fun h => h1 (min_eq_left h))
    have hxa : φ x ≠ a := fun e => by
      have := hout x hx hxN.1
      simp [e] at this
      linarith
    refine ⟨u, ?_, ?_, hbx⟩
    · filter_upwards [(φ.isOpen_inter_preimage isOpen_ne).mem_nhds ⟨hxN.1, hxa⟩] with x' hx'
      exact (((harmonicInCharts_log_chartAt y a).mono (singleton_subset_iff.2 hx')).sub
        (harmonicInCharts_const _)).const_mul κ
    · filter_upwards [hN.mem_nhds hxN] with x' hx'
      simp [b, hx']
  · have hzN : z ∈ N := ⟨hz, mem_ball.2 (by rw [hza]; linarith)⟩
    have hu : u z = 0 := by
      simp [u, ← dist_eq_norm, hza]
    have hc : Tendsto (fun x => min 1 (u x)) (𝓝 z) (𝓝 0) := by
      simpa [hu] using (tendsto_const_nhds (x := (1 : ℝ))).min
        (huc z hz (by rw [← dist_eq_norm, hza])).tendsto
    exact (hc.mono_left nhdsWithin_le_nhds).congr' (eventually_of_mem
      (nhdsWithin_le_nhds (hN.mem_nhds hzN)) fun x hx => by simp [b, hx])

/-- **Compact sets of a plane lie in conformal discs.** -/
theorem exists_conformalDisc [SimplyConnectedSpace S] [SecondCountableTopology S]
    [NoncompactSpace S] {K : Set S} (hK : IsCompact K) :
    ∃ e : OpenPartialHomeomorph S ℂ, K ⊆ e.source ∧ e.target = ball 0 1 ∧
      IsCompact (closure e.source) ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target := by
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  have hplane : Port.HasPlaneCharts S := fun x => ⟨chartAt ℂ x, mem_chart_source ℂ x⟩
  obtain ⟨h⟩ := hplane.nonempty_homeomorph_complex (not_compactSpace_iff.2 inferInstance)
  obtain ⟨r, hr, hKr⟩ : ∃ r : ℝ, 0 ≤ r ∧ ∀ x ∈ K, ‖h.symm x‖ ≤ r := by
    obtain ⟨r, hr⟩ := (hK.image h.symm.continuous).isBounded.exists_norm_le
    exact ⟨max r 0, le_max_right _ _,
      fun x hx => (hr _ (mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩
  set B := h '' closedBall (0 : ℂ) r
  have hB : IsClosed B := h.isClosedMap _ isClosed_closedBall
  -- finitely many coordinate discs along a circle around the set
  set C := h '' sphere (0 : ℂ) (r + 1)
  have hdisc : ∀ x ∈ C, ∃ ρ : ℝ, 0 < ρ ∧ closedBall (chartAt ℂ x x) (2 * ρ) ⊆
      (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' Bᶜ := fun x hx => by
    have hxB : x ∉ B := by
      obtain ⟨c, hc, rfl⟩ := hx
      rintro ⟨c', hc', e⟩
      rw [h.injective e] at hc'
      rw [mem_sphere_zero_iff_norm] at hc
      rw [mem_closedBall_zero_iff] at hc'
      linarith
    obtain ⟨ε, hε, hsub⟩ := nhds_basis_closedBall.mem_iff.1
      (((chartAt ℂ x).isOpen_inter_preimage_symm hB.isOpen_compl).mem_nhds
        ⟨mem_chart_target ℂ x, by
          rwa [mem_preimage, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]⟩)
    exact ⟨ε / 2, by positivity, by rwa [mul_div_cancel₀ _ two_ne_zero]⟩
  choose! ρ hρ hsub using hdisc
  set O : S → Set S := fun x => (chartAt ℂ x).source ∩ chartAt ℂ x ⁻¹' ball (chartAt ℂ x x) (ρ x)
  set D : S → Set S := fun x => (chartAt ℂ x).symm '' closedBall (chartAt ℂ x x) (ρ x)
  have hOD : ∀ x, O x ⊆ D x := fun x p hp =>
    ⟨chartAt ℂ x p, ball_subset_closedBall hp.2, (chartAt ℂ x).left_inv hp.1⟩
  have hCc : IsCompact C := (isCompact_sphere _ _).image h.continuous
  obtain ⟨t, ht⟩ := hCc.elim_nhds_subcover' (fun x _ => O x) fun x hx =>
    ((chartAt ℂ x).isOpen_inter_preimage isOpen_ball).mem_nhds
      ⟨mem_chart_source ℂ x, mem_ball_self (hρ x hx)⟩
  set F := C ∪ ⋃ x ∈ t, D x
  have hsubt : ∀ x ∈ C, closedBall (chartAt ℂ x x) (ρ x) ⊆ (chartAt ℂ x).target ∩
      (chartAt ℂ x).symm ⁻¹' Bᶜ := fun x hx =>
    (closedBall_subset_closedBall (by linarith [hρ x hx])).trans (hsub x hx)
  have hDc : ∀ x ∈ C, IsCompact (D x) := fun x hx =>
    (isCompact_closedBall _ _).image_of_continuousOn
      ((chartAt ℂ x).continuousOn_symm.mono ((hsubt x hx).trans inter_subset_left))
  have hFc : IsClosed F :=
    hCc.isClosed.union (isClosed_biUnion_finset fun x _ => (hDc x x.2).isClosed)
  obtain ⟨c, hc⟩ : (sphere (0 : ℂ) (r + 1)).Nonempty := NormedSpace.sphere_nonempty.2 (by linarith)
  have hFp : IsPreconnected F := by
    have hCp : IsPreconnected C := (isPreconnected_sphere
      (by simp [Complex.rank_real_complex]) _ _).image _ h.continuous.continuousOn
    refine isPreconnected_of_forall (h c) fun p hp => ?_
    rcases hp with hp | hp
    · exact ⟨C, subset_union_left, mem_image_of_mem h hc, hp, hCp⟩
    obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 hp
    refine ⟨C ∪ D x, union_subset_union_right _ (fun q hq => mem_biUnion hx hq),
      Or.inl (mem_image_of_mem h hc), Or.inr hpx, hCp.union (x : S) x.2 ?_ ?_⟩
    · exact ⟨chartAt ℂ (x : S) x, mem_closedBall_self (hρ x x.2).le,
        (chartAt ℂ (x : S)).left_inv (mem_chart_source ℂ _)⟩
    · exact (convex_closedBall _ _).isPreconnected.image _
        ((chartAt ℂ (x : S)).continuousOn_symm.mono ((hsubt x x.2).trans inter_subset_left))
  have hFB : Disjoint B F := by
    rw [disjoint_union_right, disjoint_iUnion₂_right]
    refine ⟨disjoint_image_image (fun a ha b hb e => ?_), fun x _ => disjoint_right.2 ?_⟩
    · rw [h.injective e, mem_closedBall_zero_iff] at ha
      rw [mem_sphere_zero_iff_norm] at hb
      linarith
    · rintro _ ⟨w, hw, rfl⟩
      exact (hsubt x x.2 hw).2
  -- the domain in the plane
  set F₀ := h ⁻¹' F ∪ (ball 0 (r + 1))ᶜ
  have hF₀ : IsClosed F₀ := (hFc.preimage h.continuous).union isOpen_ball.isClosed_compl
  have hF₀p : IsPreconnected F₀ := by
    refine (h.isPreconnected_preimage.2 hFp).union c (Or.inl (mem_image_of_mem h hc)) ?_ ?_
    · rw [mem_compl_iff, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hc]
      exact lt_irrefl _
    · rw [← interior_closedBall (0 : ℂ) (by linarith : r + 1 ≠ 0), ← closure_compl]
      exact (Port.isPreconnected_compl_closedBall _ _).closure
  set Ω := connectedComponentIn F₀ᶜ 0
  have hball : closedBall (0 : ℂ) r ⊆ F₀ᶜ := fun w hw hw' => by
    rcases hw' with hw' | hw'
    · exact disjoint_left.1 hFB (mem_image_of_mem h hw) hw'
    · rw [mem_compl_iff, mem_ball_zero_iff] at hw'
      rw [mem_closedBall_zero_iff] at hw
      linarith
  have h0 : (0 : ℂ) ∈ F₀ᶜ := hball (mem_closedBall_self hr)
  have hBΩ : closedBall (0 : ℂ) r ⊆ Ω := (convex_closedBall _ _).isPreconnected
    |>.subset_connectedComponentIn (mem_closedBall_self hr) hball
  have hΩb : Ω ⊆ ball 0 (r + 1) := fun w hw => by_contra fun hw' =>
    connectedComponentIn_subset F₀ᶜ 0 hw (Or.inr hw')
  obtain ⟨ψ₀, hψ₀, hψr⟩ := exists_isOpenEmbedding_range_eq hF₀.isOpen_compl.connectedComponentIn
    (isConnected_connectedComponentIn_iff.2 h0) (isBounded_ball.subset hΩb)
    (isPreconnected_compl_connectedComponentIn hF₀ hF₀p ⟨c, Or.inl (Or.inl
      (mem_image_of_mem h hc))⟩ 0)
  set W := h '' Ω
  have hψW : range (h ∘ ψ₀) = W := by rw [range_comp, hψr]
  have hcl : closure W ⊆ h '' closedBall 0 (r + 1) := closure_minimal
    (image_mono (hΩb.trans ball_subset_closedBall)) (h.isClosedMap _ isClosed_closedBall)
  have hcomp : IsCompact (closure W) :=
    ((isCompact_closedBall _ _).image h.continuous).of_isClosed_subset isClosed_closure hcl
  have hWF : Disjoint W F := disjoint_left.2 fun p hp hpF => by
    obtain ⟨w, hw, rfl⟩ := hp
    exact connectedComponentIn_subset F₀ᶜ 0 hw (Or.inl hpF)
  obtain ⟨G, hG, hGb, -⟩ := exists_biholomorphic_ball (ψ := h ∘ ψ₀)
    (h.isOpenEmbedding.comp hψ₀) (fun e => noncompact_univ S (e ▸ hψW ▸ hcomp))
    (hψW ▸ hcomp) (by
      rw [hψW]
      intro z hz
      rw [← h.image_frontier] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      have hwF : h w ∈ F := by
        rcases not_notMem.1 (Port.frontier_connectedComponentIn_subset_compl hF₀.isOpen_compl 0 hw)
          with hF | hF
        · exact hF
        · have h1 := closure_minimal (hΩb.trans ball_subset_closedBall) isClosed_closedBall
            (frontier_subset_closure hw)
          rw [mem_closedBall_zero_iff] at h1
          rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hF
          exact Or.inl (mem_image_of_mem h (mem_sphere_zero_iff_norm.2 (h1.antisymm hF)))
      obtain ⟨x, hx, hwx⟩ : ∃ x ∈ t, h w ∈ D x := by
        rcases hwF with hwC | hwD
        · obtain ⟨x, hx, hwx⟩ := mem_iUnion₂.1 (ht hwC)
          exact ⟨x, hx, hOD x hwx⟩
        · simpa using hwD
      obtain ⟨a, ha, hax⟩ := hwx
      have hsrc : h w ∈ (chartAt ℂ (x : S)).source :=
        hax ▸ (chartAt ℂ (x : S)).map_target (hsubt x x.2 ha).1
      have hxw : chartAt ℂ (x : S) (h w) = a := by
        rw [← hax, (chartAt ℂ (x : S)).right_inv (hsubt x x.2 ha).1]
      refine exists_barrier_of_chartDisc (hρ x x.2) ((hsub x x.2).trans inter_subset_left)
        (hWF.mono_right fun q hq => Or.inr (mem_biUnion hx hq)) hsrc
        ((mem_closedBall.1 (hxw ▸ ha)).eq_or_lt.resolve_right fun hlt => ?_)
      have hO : O x ∈ 𝓝 (h w) := ((chartAt ℂ (x : S)).isOpen_inter_preimage isOpen_ball).mem_nhds
        ⟨hsrc, mem_ball.2 hlt⟩
      obtain ⟨p, hpO, hpW⟩ := mem_closure_iff_nhds.1 (h.image_closure Ω ▸
        mem_image_of_mem h (frontier_subset_closure hw) : h w ∈ closure W) _ hO
      exact disjoint_left.1 hWF hpW (Or.inr (mem_biUnion hx (hOD x hpO))))
  rw [hψW] at hG hGb
  have hGo : ∀ U ⊆ W, IsOpen U → IsOpen (G '' U) := fun U hU hUo =>
    Brouwer.isOpen_image_of_injOn_of_charts (E := ℂ) (F := ℂ) rfl
      (fun x => ⟨chartAt ℂ x, mem_chart_source ℂ x⟩)
      (fun z => ⟨OpenPartialHomeomorph.refl ℂ, mem_univ z⟩) hUo (hG.continuousOn.mono hU)
      (hGb.injOn.mono hU)
  have hWo : IsOpen W := h.isOpenMap _ hF₀.isOpen_compl.connectedComponentIn
  set e := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (InjOn.toPartialEquiv G W hGb.injOn) hG.continuousOn
    (fun U hU => by
      show IsOpen (W.domRestrict G '' U)
      rw [show (W.domRestrict G) '' U = G '' (Subtype.val '' U) from
        (image_image G Subtype.val U).symm]
      exact hGo _ (Subtype.coe_image_subset _ _) (hWo.isOpenEmbedding_subtypeVal.isOpenMap _ hU))
    hWo
  refine ⟨e, fun x hx => ⟨h.symm x, hBΩ (mem_closedBall_zero_iff.2 (hKr x hx)),
    h.apply_symm_apply x⟩, hGb.image_eq, hcomp, hG, ?_⟩
  exact RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn e.open_source e.open_target
    hG e.bijOn ⟨e.leftInvOn, e.rightInvOn⟩ e.continuousOn_symm

end Surface
