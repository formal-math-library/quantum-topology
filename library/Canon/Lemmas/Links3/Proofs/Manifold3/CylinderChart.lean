/-
Smooth product charts about compressing discs.
-/
import Canon.Bridge.Proofs.Waldhausen.LevelDiscs
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.MeridianChart
import Canon.Other.Proofs.Lemmas.Manifold.CompactCutoff
import Canon.Other.Proofs.Lemmas.Topology.DiscKernel

/-!
# Smooth product charts about compressing discs

A loop in a regular level of a function on a 3-manifold which bounds a singular disc above the
level, but none in the level, gives by the loop theorem a smooth disc above the level whose rim
bounds no singular disc in the level.  The disc has a smooth chart in which it is the round disc at
height zero and the level is the cylinder over its rim.

## Main result

* `Published3.Links.CylinderChart.exists_cylinderChart`
-/

open Set Metric Filter Function Topology Canon
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.CylinderChart

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- **A cylinder chart.**  A loop in the regular zero set of a function that bounds a singular disc
where the function is not negative, but is not null-homotopic in the zero set, gives a smooth chart
about a round disc in which the zero set is the cylinder over the rim, and the rim is not
null-homotopic in the zero set. -/
theorem exists_cylinderChart [T2Space N] [IsManifold (𝓡 3) ∞ N] {W : Set N} (hW : IsOpen W)
    {H : N → ℝ} (hH : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H W)
    (hreg : ∀ x ∈ W, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0)
    {F : EuclideanSpace ℝ (Fin 2) → N} (hF : ContinuousOn F (closedBall 0 1))
    (hFW : MapsTo F (closedBall 0 1) {x | x ∈ W ∧ 0 ≤ H x})
    (γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {x // x ∈ W ∧ H x = 0}))
    (hγ : ∀ p, (γ p : N) = F p) (hγn : ¬ γ.Nullhomotopic) :
    ∃ (e : OpenPartialHomeomorph (ℂ × ℝ) N) (c : C(Circle, {x // x ∈ W ∧ H x = 0})),
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target ∧
      closedBall 0 1 ×ˢ {0} ⊆ e.source ∧ e.target ⊆ W ∧
      (∀ p ∈ e.source, H (e p) = 0 ↔ ‖p.1‖ = 1) ∧
      (range fun u => (c u : N)) = (fun z => e (z, 0)) '' sphere 0 1 ∧ ¬ c.Nullhomotopic := by
  classical
  obtain ⟨O, G, φ, δ, hO, hOW, hG, hφ, hφi, hφr, hrim, hdG, hind, hδ, hδn⟩ :=
    exists_smooth_levelDisc hW hH hreg hF hFW γ hγ hγn
  have hHO : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H O := hH.mono hOW
  have hD : IsCompact (range φ) := isCompact_range hφ
  have hDO : ∀ y ∈ range φ, y ∈ O ∧ G y = 0 ∧ 0 ≤ H y := fun y hy => hφr.subset hy
  have hHD : ContinuousOn H (range φ) := hHO.continuousOn.mono fun y hy => (hDO y hy).1
  have hclosed : ∀ C : Set ℝ, IsClosed C → IsCompact (range φ ∩ H ⁻¹' C) := fun C hC =>
    hD.of_isClosed_subset (hHD.preimage_isClosed_of_isClosed hD.isClosed hC) inter_subset_left
  obtain ⟨Φ, X, δ₀, Ω, hc, hKΩ, hΩO, hδ₀⟩ := exists_isFlowCollar hO hHO
    (hclosed {0} isClosed_singleton) (fun y hy => (hDO y hy.1).1)
    (fun y hy => hreg y (hOW (hDO y hy.1).1) hy.2) fun y hy => hy.2
  -- low points of the disc lie in the collar
  obtain ⟨ε₁, hε₁, hlow⟩ : ∃ ε₁ > (0 : ℝ), ∀ y ∈ range φ, H y < ε₁ → y ∈ Ω := by
    obtain ⟨b, hb, hle⟩ := (hD.diff hc.isOpen).exists_forall_le' (hHD.mono sdiff_subset) (a := 0)
      fun y hy => (hDO y hy.1).2.2.lt_of_ne fun h0 => hy.2 (hKΩ ⟨hy.1, h0.symm⟩)
    exact ⟨b, hb, fun y hy hlt => by_contra fun hn => (hle y ⟨hy, hn⟩).not_gt hlt⟩
  -- high points stay above the level for short times
  obtain ⟨ε₂, hε₂, hhigh⟩ : ∃ ε₂ > (0 : ℝ), ∀ t, |t| < ε₂ → ∀ y ∈ range φ, ε₁ ≤ H y →
      Φ t y ∈ O ∧ 0 < H (Φ t y) := by
    have hU : IsOpen (O ∩ H ⁻¹' Ioi 0) := hHO.continuousOn.isOpen_inter_preimage hO isOpen_Ioi
    obtain ⟨ε₂, hε₂, h⟩ := Metric.eventually_nhds_iff.1
      ((hclosed (Ici ε₁) isClosed_Ici).eventually_forall_of_forall_eventually
        (P := fun t y => Φ t y ∈ O ∩ H ⁻¹' Ioi 0) (x₀ := (0 : ℝ)) fun y hy =>
          (hc.continuous_flow.tendsto (0, y)).eventually_mem (hU.mem_nhds (by
            rw [hc.zero]
            exact ⟨(hDO y hy.1).1, hε₁.trans_le hy.2⟩)))
    exact ⟨ε₂, hε₂, fun t ht y hy hy' => h (by simpa [Real.dist_eq] using ht) y ⟨hy, hy'⟩⟩
  obtain ⟨ε₀, hε₀, hchart⟩ := Chartwise.exists_discChart hO hG hHO hφ hφi hφr hrim hdG hind
    (fun y hy h0 => by
      by_contra! hall
      exact hreg y (hOW (hDO y hy).1) h0 (ContinuousLinearMap.ext hall))
    hc.isOpen fun y hy h0 => hKΩ ⟨hy, h0⟩
  obtain ⟨ε, hε, hεlt⟩ := exists_between (lt_min hε₀ (lt_min hε₁ (lt_min hε₂ hδ₀)))
  rw [lt_min_iff, lt_min_iff, lt_min_iff] at hεlt
  obtain ⟨hεε₀, hεε₁, hεε₂, hεδ₀⟩ := hεlt
  obtain ⟨j, e, hj, hjr, hjε, hjin, hjΩ, hjd, hej, heO, -, hes, hes'⟩ := hchart ε hε hεε₀
  have hjD : ∀ z, j z ∈ range φ := fun z => by
    obtain ⟨h1, h2, h3⟩ := hjr.subset (mem_range_self z)
    exact hφr.superset ⟨h1, h2, h3.le⟩
  have hεabs : |-ε| < ε₂ := by rwa [abs_neg, abs_of_pos hε]
  have hdown : ∀ y ∈ Ω, |H y - ε| < δ₀ → Φ (-ε) y ∈ O ∧ H (Φ (-ε) y) = H y - ε := fun y hy h => by
    obtain ⟨h1, h2⟩ := hc.move y hy (-ε) (by rwa [← sub_eq_add_neg])
    exact ⟨hΩO h1, h2.trans (sub_eq_add_neg _ _).symm⟩
  have hedge : ∀ z, ‖z‖ = 1 → Φ (-ε) (j z) ∈ O ∧ H (Φ (-ε) (j z)) = 0 := fun z hz => by
    have h := hdown _ (hjΩ z hz.ge) (by rwa [(hjε z).2 hz, sub_self, abs_zero])
    rwa [(hjε z).2 hz, sub_self] at h
  have hinner : ∀ z, ‖z‖ < 1 → Φ (-ε) (j z) ∈ O ∧ 0 < H (Φ (-ε) (j z)) := fun z hz => by
    have hz' := (hjin z).2 hz
    rcases lt_or_ge (H (j z)) ε₁ with h | h
    · have hΩ := hlow _ (hjD z) h
      have h1 := (abs_lt.1 (hc.abs_lt _ hΩ)).2
      obtain ⟨h2, h3⟩ := hdown _ hΩ (abs_lt.2 ⟨by linarith, by linarith⟩)
      exact ⟨h2, by rw [h3]; linarith⟩
    · exact hhigh _ hεabs _ (hjD z) h
  -- the chart moved down to the level
  let T : N ≃ₜ N :=
    { toFun := Φ (-ε)
      invFun := Φ ε
      left_inv := fun x => by rw [← hc.add, add_neg_cancel, hc.zero]
      right_inv := fun x => by rw [← hc.add, neg_add_cancel, hc.zero]
      continuous_toFun := (hc.contMDiff_time _).continuous
      continuous_invFun := (hc.contMDiff_time _).continuous }
  let e₀ := e.transHomeomorph T
  have he₀ : ∀ p, e₀ p = Φ (-ε) (e p) := fun _ => rfl
  have he₀j : ∀ z, ‖z‖ ≤ 1 → e₀ (z, 0) = Φ (-ε) (j z) := fun z hz => by rw [he₀, (hej z hz).2]
  have hsrc₀ : closedBall 0 1 ×ˢ {0} ⊆ e₀.source := by
    rintro ⟨z, t⟩ ⟨hz, rfl : t = 0⟩
    exact (hej z (mem_closedBall_zero_iff.1 hz)).1
  have hes₀ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e₀ e₀.source :=
    (hc.contMDiff_time (-ε)).comp_contMDiffOn hes
  have hes₀' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e₀.symm e₀.target :=
    hes'.comp (hc.contMDiff_time ε).contMDiffOn fun y hy => hy
  -- a global function that agrees with the given one near the disc
  have hdisc : IsCompact ((fun z : ℂ => e₀ (z, (0 : ℝ))) '' closedBall 0 1) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (e₀.continuousOn.comp (by fun_prop) fun z hz => hsrc₀ ⟨hz, rfl⟩)
  have hdiscO : (fun z : ℂ => e₀ (z, (0 : ℝ))) '' closedBall 0 1 ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩
    have hz1 := mem_closedBall_zero_iff.1 hz
    show e₀ (z, 0) ∈ O
    rw [he₀j z hz1]
    exact hz1.lt_or_eq.elim (fun h => (hinner z h).1) fun h => (hedge z h).1
  obtain ⟨χ, V, hχ, hV, hdiscV, hχ1, hχO, -⟩ :=
    exists_cutoff_of_isCompact (E := EuclideanSpace ℝ (Fin 3)) hdisc hO hdiscO
  have hχH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => χ y * H y := by
    refine contMDiff_of_tsupport fun y hy => ?_
    have hyO : y ∈ O := hχO (tsupport_mul_subset_left hy)
    exact hχ.contMDiffAt.mul (hHO.contMDiffAt (hO.mem_nhds hyO))
  have hχV : ∀ y ∈ V, χ y * H y = H y := fun y hy => by rw [hχ1 y hy, one_mul]
  have hzV : ∀ z : ℂ, ‖z‖ ≤ 1 → e₀ (z, 0) ∈ V := fun z hz =>
    hdiscV ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩
  obtain ⟨e', hse, hse', hsrc, hsides, -, hdisc', hrim'⟩ :=
    Chartwise.exists_straightened_chart hχH hes₀ hes₀' hsrc₀
    (fun z hz => by
      rw [hχV _ (hzV z hz.le), he₀j z hz.le]
      exact (hinner z hz).2)
    (fun z hz => by
      rw [hχV _ (hzV z hz.le), he₀j z hz.le]
      exact (hedge z hz).2)
    fun z hz => by
      obtain ⟨hze, hzj⟩ := hej z hz.le
      have hcont : ContinuousAt (fun w : ℂ => e (w, (0 : ℝ))) z :=
        ContinuousAt.comp (g := e) (e.continuousAt hze) (by fun_prop)
      have hcont₀ : ContinuousAt (fun w : ℂ => e₀ (w, (0 : ℝ))) z :=
        ContinuousAt.comp (g := e₀) (e₀.continuousAt hze) (by fun_prop)
      have hnear : IsOpen (Ω ∩ H ⁻¹' {t | |t - ε| < δ₀}) :=
        hc.smooth.continuousOn.isOpen_inter_preimage hc.isOpen
          (isOpen_lt (by fun_prop) continuous_const)
      have hg : (fun w => χ (e₀ (w, 0)) * H (e₀ (w, 0))) =ᶠ[𝓝 z] fun w => H (e (w, 0)) - ε := by
        filter_upwards [hcont.eventually_mem (hnear.mem_nhds (by
          rw [hzj]
          exact ⟨hjΩ z hz.ge, by simpa [(hjε z).2 hz] using hδ₀⟩)),
          hcont₀.eventually_mem (hV.mem_nhds (hzV z hz.le))] with w hw hw'
        rw [hχV _ hw', he₀]
        exact (hdown _ hw.1 hw.2).2
      rw [hg.fderiv_eq, fderiv_sub_const]
      have hd : DifferentiableAt ℝ (fun w => H (e (w, 0))) z := by
        have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℝ) ∞ (H ∘ e) (z, 0) :=
          (hHO.contMDiffAt (hO.mem_nhds (heO (e.map_source hze)))).comp _
            (hes.contMDiffAt (e.open_source.mem_nhds hze))
        exact ((contMDiffAt_iff_contDiffAt.1 h1).differentiableAt (by simp)).comp z
          (f := fun w : ℂ => (w, (0 : ℝ))) (by fun_prop)
      have hdj : DifferentiableAt ℝ (H ∘ j) z :=
        by_contra fun hn => hjd z hz (fderiv_zero_of_not_differentiableAt hn)
      have huniq : UniqueDiffWithinAt ℝ (closedBall (0 : ℂ) 1) z :=
        uniqueDiffOn_convex (convex_closedBall 0 1)
          (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos) z
          (mem_closedBall_zero_iff.2 hz.le)
      rw [← huniq.eq hdj.hasFDerivAt.hasFDerivWithinAt (hd.hasFDerivAt.hasFDerivWithinAt.congr
        (fun w hw => congrArg H (hej w (mem_closedBall_zero_iff.1 hw)).2.symm)
        (congrArg H hzj.symm))]
      exact hjd z hz
  have hO' : IsOpen (e'.source ∩ e' ⁻¹' (V ∩ O)) := e'.isOpen_inter_preimage (hV.inter hO)
  have hmem : ∀ y ∈ (e'.restrOpen _ hO').target, y ∈ V ∩ O := fun y hy => by
    have h1 := (e'.restrOpen _ hO').map_target hy
    have h2 := (e'.restrOpen _ hO').right_inv hy
    rw [OpenPartialHomeomorph.restrOpen_source] at h1
    exact h2 ▸ h1.2.2
  let c : C(Circle, {x // x ∈ W ∧ H x = 0}) :=
    ⟨fun u => ⟨Φ (-ε) (j u), hOW (hedge _ (Circle.norm_coe u)).1, (hedge _ (Circle.norm_coe u)).2⟩,
      ((hc.contMDiff_time _).continuous.comp
        (hj.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  refine ⟨e'.restrOpen _ hO', c, hse.mono inter_subset_left, hse'.mono inter_subset_left, ?_,
    fun y hy => hOW (hmem y hy).2, fun p hp => ?_, ?_, fun hn => hδn ?_⟩
  · rintro ⟨z, t⟩ ⟨hz, rfl : t = 0⟩
    obtain ⟨w, hw, hwz⟩ := hdisc' z hz
    have h1 : e' (z, 0) ∈ V ∩ O := hwz ▸ ⟨hdiscV ⟨w, hw, rfl⟩, hdiscO ⟨w, hw, rfl⟩⟩
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hsrc ⟨hz, rfl⟩, hsrc ⟨hz, rfl⟩, h1⟩
  · rw [OpenPartialHomeomorph.restrOpen_source] at hp
    have h1 := (hsides p hp.1).2
    rwa [hχV _ hp.2.2.1] at h1
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      exact hrim'.superset ⟨u, mem_sphere_zero_iff_norm.2 (Circle.norm_coe u),
        he₀j _ (Circle.norm_coe u).le⟩
    · rintro y hy
      obtain ⟨z, hz, rfl⟩ := hrim'.subset hy
      exact ⟨⟨z, hz⟩, (he₀j z (mem_sphere_zero_iff_norm.1 hz).le).symm⟩
  -- a disc bounded by the new rim and the part of the old disc below it fill the old rim
  obtain ⟨F₁, hF₁, hF₁Z, hF₁c⟩ := (WaldhausenSphere.nullhomotopic_iff_exists_disc
    (Z := {x | x ∈ W ∧ H x = 0}) c).1 hn
  have hHφ : Continuous fun p => H (φ p) := hHD.comp_continuous hφ fun p => mem_range_self p
  have hup : ∀ p, ε ≤ H (φ p) → ∃ z : ℂ, ‖z‖ ≤ 1 ∧ j z = φ p ∧ φ p ∈ e.target ∧
      e.symm (φ p) = (z, 0) := fun p hp => by
    obtain ⟨h1, h2, -⟩ := hDO _ (mem_range_self p)
    obtain ⟨z, hz⟩ := hjr.superset ⟨h1, h2, hε.trans_le hp⟩
    have hz1 : ‖z‖ ≤ 1 := hp.lt_or_eq.elim (fun h => ((hjin z).1 (hz ▸ h)).le)
      fun h => ((hjε z).1 (hz ▸ h.symm)).le
    obtain ⟨h3, h4⟩ := hej z hz1
    rw [← hz, ← h4]
    exact ⟨z, hz1, h4.symm, e.map_source h3, e.left_inv h3⟩
  have hlow' : ∀ p, H (φ p) ≤ ε → φ p ∈ Ω := fun p hp =>
    hlow _ (mem_range_self p) (hp.trans_lt hεε₁)
  let f : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → N := fun p =>
    if ε ≤ H (φ p) then F₁ (e.symm (φ p)).1 else collarProjection H Φ (φ p)
  have hf : Continuous f := by
    refine continuous_if (fun p hp => ?_) ?_ ?_
    · have h0 : ε = H (φ p) := frontier_le_subset_eq continuous_const hHφ hp
      obtain ⟨z, -, hz, -, hze⟩ := hup p h0.le
      have hz1 : ‖z‖ = 1 := (hjε z).1 (by rw [hz, h0])
      rw [hze, collarProjection, ← h0, ← hz]
      exact hF₁c ⟨z, mem_sphere_zero_iff_norm.2 hz1⟩
    · rw [(isClosed_le continuous_const hHφ).closure_eq]
      refine hF₁.comp (continuous_fst.comp_continuousOn (e.continuousOn_symm.comp hφ.continuousOn
        fun p hp => ?_)) fun p hp => ?_
      · obtain ⟨z, -, -, h, -⟩ := hup p hp
        exact h
      · obtain ⟨z, hz, -, -, h⟩ := hup p hp
        simpa [h] using hz
    · refine hc.contMDiffOn_projection.continuousOn.comp hφ.continuousOn fun p hp => hlow' p ?_
      exact closure_minimal (fun q hq => le_of_lt (not_le.1 hq))
        (isClosed_le hHφ continuous_const) hp
  have hfZ : ∀ p, f p ∈ W ∧ H (f p) = 0 := fun p => by
    by_cases hp : ε ≤ H (φ p)
    · obtain ⟨z, hz, -, -, h⟩ := hup p hp
      simp only [f, if_pos hp, h]
      exact hF₁Z (mem_closedBall_zero_iff.2 hz)
    · obtain ⟨h1, h2⟩ := hc.projection_mem (hlow' p (not_le.1 hp).le)
      simp only [f, if_neg hp]
      exact ⟨hOW (hΩO h1), h2⟩
  refine nullhomotopic_of_disc ⟨fun p => ⟨f p, hfZ p⟩, hf.subtype_mk _⟩ fun z => Subtype.ext ?_
  have h0 : H (φ ⟨z, sphere_subset_closedBall z.2⟩) = 0 :=
    (hrim _).2 (mem_sphere_zero_iff_norm.1 z.2)
  show (δ z : N) = f _
  simp only [f, h0, if_neg (not_le.2 hε)]
  rw [hδ, hc.projection_self h0]

end Published3.Links.CylinderChart
