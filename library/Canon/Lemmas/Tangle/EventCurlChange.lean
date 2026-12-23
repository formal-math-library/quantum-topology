/-
Passing a cusp event of a smooth family of tangles adds or removes a curl, as a local change of
parametrised tangles.
-/
import Canon.Lemmas.Tangle.EventCurl
import Canon.Lemmas.Tangle.LocalChangeWindows

/-!
# The curl at a cusp event, with parameters

`TangleB.IsCuspEvent.exists_isCurlMove` compares the images of the member `F s` of a family
before a cusp event and of the hybrid `H` at the event.  Here the same passage is read on the
parametrised curves: `F s` and `H` differ by a local change in one window `[τm, τp]` of the
component with the cusp, the window over the square of half-side `3ρ` round the cusp point, and
one of the two has exactly one double point in the window while the other has none
(`TangleB.IsCuspEvent.exists_isCurlChange`).

The proof follows that of `TangleB.IsCuspEvent.exists_isCurlMove`; the local change is
`TangleB.isLocalChange_of_windows` for the open and the closed square.
-/

open Set Filter Topology Reidemeister.Smooth
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-- A window strictly inside a window of the parameter set of a component, and shorter than the
period, satisfies the condition on the windows of a local change. -/
theorem window_mem_of_subset_familyDomain {k : Fin a ⊕ Fin c} {u v τm τp : ℝ} (huv : u ≤ v)
    (hdom : Icc u v ⊆ familyDomain k) (hm : u < τm) (hp : τp < v) (hlen : τp - τm < 1) :
    Sum.elim (fun _ : Fin a => 0 < τm ∧ τp < 1) (fun _ : Fin c => τp - τm < 1) k := by
  cases k with
  | inl i =>
    have h1 : u ∈ Icc (0 : ℝ) 1 := hdom (left_mem_Icc.2 huv)
    have h2 : v ∈ Icc (0 : ℝ) 1 := hdom (right_mem_Icc.2 huv)
    exact ⟨by linarith [h1.1], by linarith [h2.2]⟩
  | inr j => exact hlen

/-- **Passing a cusp event adds or removes a curl.**  In a smooth family of tangles the
component `k` has at time `e` a nondegenerate cusp of the projection over a point `x₀` of the
open strip.  Then for every small `ρ`, every smooth cut-off function `χ` with values in the unit
interval that is `1` on the closed square of half-side `ρ` round `x₀` and `0` off the open
square of half-side `2ρ`, and all times `s < e < t` close to `e`: if `F s` and the hybrid `H` of
the family for `χ` and the pair `(s, t)` are in generic position, then they differ by a local
change in one window of the component `k`, in which one of them has no double point and the
other exactly one. -/
theorem IsCuspEvent.exists_isCurlChange {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    {e : ℝ} {k : Fin a ⊕ Fin c} {t₀ : ℝ} (h : IsCuspEvent F e k t₀)
    (hx : projCurve F k e t₀ ∈ Ioo 0 (F e).width ×ˢ Ioo 0 (F e).height) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ χ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ χ →
      (∀ x ∈ Metric.closedBall (projCurve F k e t₀) ρ, χ x = 1) →
      (∀ x, x ∉ Metric.ball (projCurve F k e t₀) (2 * ρ) → χ x = 0) →
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) →
      ∃ δ > 0, ∀ s t, e - δ < s → s < e → e < t → t < e + δ →
        (F s).HasGenericProjection → ∀ H : TangleB a c, IsHybrid F e χ (s, t) H →
          H.HasGenericProjection →
          ∃ lo hi τ₁ τ₂,
            IsCurlChange (F s) H k lo hi τ₁ τ₂ ∨ IsCurlChange H (F s) k lo hi τ₁ τ₂ := by
  have hγ := hF.contDiff_projCurve k
  have hγe : ContDiff ℝ ∞ (projCurve F k e) := hγ.comp (contDiff_const.prodMk contDiff_id)
  have hγec : Continuous (projCurve F k e) := hγe.continuous
  have hγe'c : Continuous (deriv (projCurve F k e)) :=
    (contDiff_infty_iff_deriv.1 hγe).2.continuous
  -- the window of the cusp branch
  have ha₂ : iteratedDeriv 2 (projCurve F k e) t₀ ≠ 0 := by
    intro h0
    apply h.det_ne_zero
    rw [h0]
    simp [det2]
  obtain ⟨w₀, hw₀, hclean₀⟩ := exists_isCleanWindow_of_cusp h.deriv_eq_zero ha₂
  obtain ⟨w₀', hw₀', hdom₀⟩ := exists_window_subset_familyDomain F h.mem hx
  obtain ⟨κ, hκ, hcusp⟩ := exists_cusp isAreaForm_det2L hγ h.deriv_eq_zero h.injective_fderiv
    (by rw [det2L_apply]; exact h.det_ne_zero)
  obtain ⟨w, hw, hwle, ε₁, hε₁, hzero, hinjW, hdblW⟩ :=
    hcusp (min w₀ (min w₀' (1 / 4))) (lt_min hw₀ (lt_min hw₀' (by norm_num)))
  have hww₀ : w ≤ w₀ := hwle.trans (min_le_left _ _)
  have hww₀' : w ≤ w₀' := hwle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hw4 : w ≤ 1 / 4 := hwle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hdomW : Icc (t₀ - w) (t₀ + w) ⊆ familyDomain k := fun τ hτ =>
    hdom₀ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hclean : IsCleanWindow (deriv (projCurve F k e)) t₀ w := hclean₀ w hw hww₀
  obtain ⟨hdm, hdp⟩ := hclean.dist_pos hγec hγe'c hw
  -- localisation at the event time
  obtain ⟨r, hr, hloc⟩ := exists_pos_forall_mem_closedBall_imp hF e
    (x₀ := projCurve F k e t₀) (fun _ : Unit => k) (fun _ => t₀) (by
      intro k' τ' hτ' hp
      obtain ⟨h1, m, hm, h2⟩ := familyCurve_eq_imp F e hτ' h.mem (h.alone k' τ' hτ' hp)
      exact ⟨(), h1, m, hm, h2⟩) hw
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, projCurve F k e t₀ = x₀ := ⟨_, rfl⟩
  rw [hx₀] at hdm hdp hloc ⊢
  refine ⟨min (min (dist (projCurve F k e (t₀ - w)) x₀) (dist (projCurve F k e (t₀ + w)) x₀) / 6)
    (r / 4), lt_min (div_pos (lt_min hdm hdp) (by norm_num)) (by positivity),
      fun ρ hρ hρ₀ χ hχ hχ1 hχ0 hχ01 => ?_⟩
  have hρd : 3 * ρ < dist (projCurve F k e (t₀ - w)) x₀ ∧
      3 * ρ < dist (projCurve F k e (t₀ + w)) x₀ := by
    have h1 := hρ₀.trans (min_le_left _ _)
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 6)] at h1
    exact ⟨by linarith [h1.trans (min_le_left _ _)], by linarith [h1.trans (min_le_right _ _)]⟩
  have hρr : 4 * ρ ≤ r := by
    have h1 := hρ₀.trans (min_le_right _ _)
    linarith
  -- the zone of parameters over the square where the cut-off function is `1`
  obtain ⟨c₁, hc₁, hc₁w, hzone⟩ : ∃ c₁ > 0, c₁ ≤ w ∧
      ∀ τ, |τ - t₀| ≤ c₁ → projCurve F k e τ ∈ Metric.ball x₀ ρ := by
    have h1 : ∀ᶠ τ in 𝓝 t₀, projCurve F k e τ ∈ Metric.ball x₀ ρ := by
      refine hγec.continuousAt.eventually ?_
      rw [hx₀]
      exact Metric.ball_mem_nhds x₀ hρ
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨min (δ / 2) w, lt_min (by positivity) hw, min_le_right _ _, fun τ hτ => h2 ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hτ.trans (min_le_left _ _)) (by linarith)
  obtain ⟨w', hw', hw'c, ε₂, hε₂, -, -, hdblW'⟩ := hcusp c₁ hc₁
  -- the hybrid curves of the cusp branch as a family of plane curves
  have hhyb := contDiff_hybridCurve hF e hχ k
  have hPj : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => proj (hybridCurve F e χ k q.1 q.2) :=
    projL.contDiff.comp hhyb
  have hdiag : ∀ τ, proj (hybridCurve F e χ k (e, e) τ) = projCurve F k e τ := fun τ => by
    rw [hybridCurve_diag]
    rfl
  have hfun : (fun τ => proj (hybridCurve F e χ k (e, e) τ)) = projCurve F k e := funext hdiag
  have hE1 : ∀ᶠ p in 𝓝 ((e, e) : ℝ × ℝ), ∃ τm τp, t₀ - w < τm ∧ τm < t₀ ∧ t₀ < τp ∧
      τp < t₀ + w ∧
      (∀ τ ∈ Icc (t₀ - w) (t₀ + w),
        proj (hybridCurve F e χ k p τ) ∈ Metric.closedBall x₀ (3 * ρ) ↔ τ ∈ Icc τm τp) ∧
      (∀ τ ∈ Ioo τm τp, proj (hybridCurve F e χ k p τ) ∈ Metric.ball x₀ (3 * ρ)) ∧
      proj (hybridCurve F e χ k p τm) ∈ Metric.sphere x₀ (3 * ρ) ∧
      proj (hybridCurve F e χ k p τp) ∈ Metric.sphere x₀ (3 * ρ) := by
    have h1 := eventually_exists_clean_crossing
      (γ := fun (p : ℝ × ℝ) τ => proj (hybridCurve F e χ k p τ)) (p₀ := (e, e)) (τ₀ := t₀)
      (w := w) (r := 3 * ρ) hPj.continuous
      (Reidemeister.continuous_deriv_curve (hPj.of_le (by simp))) hw
      (by have := hclean; rwa [← hfun] at this) (by positivity)
      (by simp only [hdiag, hx₀]; exact hρd.1) (by simp only [hdiag, hx₀]; exact hρd.2)
    simpa only [hdiag, hx₀] using h1
  have hinj_e : InjOn (projCurve F k e) (Icc (t₀ - w) (t₀ + w)) :=
    hinjW e (by simpa using hε₁) (by simp)
  have hK : IsCompact ((Icc (t₀ - w) (t₀ + w) ×ˢ Icc (t₀ - w) (t₀ + w)) ∩
      {z : ℝ × ℝ | c₁ ≤ |z.1 - t₀|}) :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_const (by fun_prop))
  have hE2 : ∀ᶠ p in 𝓝 ((e, e) : ℝ × ℝ),
      ∀ z ∈ (Icc (t₀ - w) (t₀ + w) ×ˢ Icc (t₀ - w) (t₀ + w)) ∩ {z : ℝ × ℝ | c₁ ≤ |z.1 - t₀|},
        dslope (fun x => proj (hybridCurve F e χ k p x)) z.1 z.2 ≠ 0 := by
    refine eventually_forall_dslope_ne_zero
      (h := fun q : (ℝ × ℝ) × ℝ => proj (hybridCurve F e χ k q.1 q.2)) (hPj.of_le (by simp)) hK
      fun z hz => ?_
    show dslope (fun x => proj (hybridCurve F e χ k (e, e) x)) z.1 z.2 ≠ 0
    rw [hfun]
    obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hz
    by_cases hzz : z.2 = z.1
    · rw [hzz, dslope_same]
      intro h0
      have h1 := (hzero e z.1 (by simpa using hε₁)
        (by rw [abs_le]; constructor <;> linarith [hz1.1, hz1.2]) h0).2
      have h2 : c₁ ≤ |z.1 - t₀| := hz3
      rw [h1, sub_self, abs_zero] at h2
      linarith
    · rw [dslope_of_ne _ hzz, slope_def_module]
      intro h0
      rcases smul_eq_zero.1 h0 with h1 | h1
      · exact hzz (sub_eq_zero.1 (inv_eq_zero.1 h1))
      · exact hzz (hinj_e hz2 hz1 (sub_eq_zero.1 h1))
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.1 (hE1.and hE2)
  obtain ⟨δ₂, hδ₂, hclose₀⟩ := hF.exists_pos_forall_dist_lt e hρ
  refine ⟨min (min δ₁ δ₂) (min ε₁ ε₂), lt_min (lt_min hδ₁ hδ₂) (lt_min hε₁ hε₂),
    fun s t hs1 hs2 ht1 ht2 hgs H hH hgH => ?_⟩
  have hsabs : |s - e| < min (min δ₁ δ₂) (min ε₁ ε₂) := by
    rw [abs_lt]
    constructor <;> linarith
  have htabs : |t - e| < min (min δ₁ δ₂) (min ε₁ ε₂) := by
    rw [abs_lt]
    constructor <;> linarith
  have hsδ₁ : |s - e| < δ₁ := hsabs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have htδ₁ : |t - e| < δ₁ := htabs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hsδ₂ : |s - e| < δ₂ := hsabs.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have htδ₂ : |t - e| < δ₂ := htabs.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hsε₁ : |s - e| < ε₁ := hsabs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htε₁ : |t - e| < ε₁ := htabs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hsε₂ : |s - e| < ε₂ := hsabs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have htε₂ : |t - e| < ε₂ := htabs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  -- closeness of the hybrids to the member at the event time
  have hclose : ∀ p : ℝ × ℝ, |p.1 - e| < δ₂ → |p.2 - e| < δ₂ → ∀ k' τ, τ ∈ familyDomain k' →
      dist (proj (hybridCurve F e χ k' p τ)) (projCurve F k' e τ) < ρ := fun p h1 h2 k' τ hτ =>
    lt_of_le_of_lt (dist_proj_le _ _)
      (hclose₀ _ (abs_hybridTime_sub_lt F e hχ01 k' h1 h2 τ) k' τ hτ)
  have hχzero : ∀ p : ℝ × ℝ, |p.1 - e| < δ₂ → |p.2 - e| < δ₂ → ∀ k' τ, τ ∈ familyDomain k' →
      proj (hybridCurve F e χ k' p τ) ∉ Metric.ball x₀ (3 * ρ) →
      χ (projCurve F k' e τ) = 0 := by
    intro p h1 h2 k' τ hτ hnot
    refine hχ0 _ fun hmem => hnot ?_
    have h3 := hclose p h1 h2 k' τ hτ
    rw [Metric.mem_ball] at hmem ⊢
    have h4 := dist_triangle (proj (hybridCurve F e χ k' p τ)) (projCurve F k' e τ) x₀
    linarith
  -- the windows of `F s` and of the hybrid
  have hd₁ : dist ((s, s) : ℝ × ℝ) (e, e) < δ₁ := by
    simp only [Prod.dist_eq, Real.dist_eq]
    exact max_lt hsδ₁ hsδ₁
  have hd₂ : dist ((s, t) : ℝ × ℝ) (e, e) < δ₁ := by
    simp only [Prod.dist_eq, Real.dist_eq]
    exact max_lt hsδ₁ htδ₁
  obtain ⟨⟨τm, τp, hm1, hm2, hp1, hp2, hc1, hc2, hsm, hsp⟩, hds₁⟩ := hball₁ hd₁
  obtain ⟨⟨τm', τp', hm1', hm2', hp1', hp2', hc1', hc2', hsm', hsp'⟩, hds⟩ := hball₁ hd₂
  have hbd : ∀ τ ∈ Icc (t₀ - w) (t₀ + w),
      proj (hybridCurve F e χ k (s, s) τ) ∈ Metric.sphere x₀ (3 * ρ) →
      hybridCurve F e χ k (s, t) τ = hybridCurve F e χ k (s, s) τ := by
    intro τ hτ hsph
    have h0 := hχzero (s, s) hsδ₂ hsδ₂ k τ (hdomW hτ) (fun hb => by
      rw [Metric.mem_sphere] at hsph
      rw [Metric.mem_ball] at hb
      linarith)
    rw [hybridCurve_of_eq_zero h0, hybridCurve_of_eq_zero h0]
  have hτm_eq : τm = τm' := by
    have hτw : τm ∈ Icc (t₀ - w) (t₀ + w) := ⟨hm1.le, by linarith⟩
    have h3 := hbd τm hτw hsm
    have h1 : proj (hybridCurve F e χ k (s, t) τm) ∈ Metric.sphere x₀ (3 * ρ) := by
      rw [h3]
      exact hsm
    have h4 : τm ∈ Icc τm' τp' := (hc1' τm hτw).1 (Metric.sphere_subset_closedBall h1)
    rcases eq_or_lt_of_le h4.1 with h6 | h6
    · exact h6.symm
    · exfalso
      have h7 := hc2' τm ⟨h6, by linarith⟩
      rw [Metric.mem_sphere] at h1
      rw [Metric.mem_ball] at h7
      linarith
  have hτp_eq : τp = τp' := by
    have hτw : τp ∈ Icc (t₀ - w) (t₀ + w) := ⟨by linarith, hp2.le⟩
    have h3 := hbd τp hτw hsp
    have h1 : proj (hybridCurve F e χ k (s, t) τp) ∈ Metric.sphere x₀ (3 * ρ) := by
      rw [h3]
      exact hsp
    have h4 : τp ∈ Icc τm' τp' := (hc1' τp hτw).1 (Metric.sphere_subset_closedBall h1)
    rcases eq_or_lt_of_le h4.2 with h6 | h6
    · exact h6
    · exfalso
      have h7 := hc2' τp ⟨by linarith, h6⟩
      rw [Metric.mem_sphere] at h1
      rw [Metric.mem_ball] at h7
      linarith
  subst hτm_eq hτp_eq
  have hlt : τm < τp := by linarith
  have hlen : τp - τm < 1 := by linarith
  have hIcc : ∀ τ ∈ Icc τm τp, τ ∈ Icc (t₀ - w) (t₀ + w) := fun τ hτ =>
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hS₁ : IsHybrid F e χ (s, s) (F s) := isHybrid_diag hF e χ s
  -- double points of the members of the family and of the hybrid on the window
  have hw'w : w' ≤ w := hw'c.trans hc₁w
  have hdesc : ∀ u, |u - e| < ε₁ → |u - e| < ε₂ → 0 < κ * (u - e) →
      ∃ x y, t₀ - w' < x ∧ x < y ∧ y < t₀ + w' ∧ projCurve F k u x = projCurve F k u y ∧
        ∀ x' ∈ Icc (t₀ - w) (t₀ + w), ∀ y' ∈ Icc (t₀ - w) (t₀ + w), x' < y' →
          projCurve F k u x' = projCurve F k u y' → x' = x ∧ y' = y := by
    intro u h1 h2 h3
    obtain ⟨x, y, -, -, -, -, -, huniq⟩ := hdblW u h1 h3
    obtain ⟨x', y', hx', hxy', hy', heq', -, -⟩ := hdblW' u h2 h3
    obtain ⟨rfl, rfl⟩ := huniq x' ⟨by linarith, by linarith⟩ y' ⟨by linarith, by linarith⟩
      hxy' heq'
    exact ⟨x', y', hx', hxy', hy', heq', huniq⟩
  have hzone1 : ∀ τ, |τ - t₀| ≤ c₁ → χ (projCurve F k e τ) = 1 := fun τ hτ =>
    hχ1 _ (Metric.ball_subset_closedBall (hzone τ hτ))
  have hzoneW : ∀ τ, |τ - t₀| ≤ c₁ → τ ∈ Icc (t₀ - w) (t₀ + w) := fun τ hτ => by
    rw [abs_le] at hτ
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hzone_ball : ∀ p : ℝ × ℝ, |p.1 - e| < δ₂ → |p.2 - e| < δ₂ → ∀ τ, |τ - t₀| ≤ c₁ →
      proj (hybridCurve F e χ k p τ) ∈ Metric.closedBall x₀ (3 * ρ) := by
    intro p h1 h2 τ hτ
    have h3 := hclose p h1 h2 k τ (hdomW (hzoneW τ hτ))
    have h4 := hzone τ hτ
    rw [Metric.mem_ball] at h4
    rw [Metric.mem_closedBall]
    have h5 := dist_triangle (proj (hybridCurve F e χ k p τ)) (projCurve F k e τ) x₀
    linarith
  have hHt : ∀ τ, |τ - t₀| ≤ c₁ → hybridCurve F e χ k (s, t) τ = familyCurve F k t τ :=
    fun τ hτ => hybridCurve_of_eq_one (hzone1 τ hτ)
  have hSs : ∀ τ, hybridCurve F e χ k (s, s) τ = familyCurve F k s τ := fun τ =>
    hybridCurve_diag F e χ k s τ
  have hDH : ∀ x y, x ∈ Icc (t₀ - w) (t₀ + w) → y ∈ Icc (t₀ - w) (t₀ + w) → x ≠ y →
      proj (hybridCurve F e χ k (s, t) x) = proj (hybridCurve F e χ k (s, t) y) →
      |x - t₀| < c₁ ∧ |y - t₀| < c₁ := by
    have key : ∀ x y, x ∈ Icc (t₀ - w) (t₀ + w) → y ∈ Icc (t₀ - w) (t₀ + w) → x ≠ y →
        proj (hybridCurve F e χ k (s, t) x) = proj (hybridCurve F e χ k (s, t) y) →
        |x - t₀| < c₁ := by
      intro x y hx hy hne heq
      by_contra hcon
      rw [not_lt] at hcon
      refine hds (x, y) ⟨⟨hx, hy⟩, hcon⟩ ?_
      show dslope (fun x' => proj (hybridCurve F e χ k (s, t) x')) x y = 0
      rw [dslope_of_ne _ hne.symm, slope_def_module]
      show (y - x)⁻¹ • (proj (hybridCurve F e χ k (s, t) y) -
        proj (hybridCurve F e χ k (s, t) x)) = 0
      rw [heq, sub_self, smul_zero]
    exact fun x y hx hy hne heq => ⟨key x y hx hy hne heq, key y x hy hx hne.symm heq.symm⟩
  -- the curves of the two tangles are the hybrid curves
  have hcurve₁ : ∀ y τ, (F s).curve y τ = hybridCurve F e χ y (s, s) τ := by
    intro y τ
    cases y with
    | inl i => exact hS₁.2.2.1 i τ
    | inr j => exact hS₁.2.2.2 j τ
  have hcurve₂ : ∀ y τ, H.curve y τ = hybridCurve F e χ y (s, t) τ := by
    intro y τ
    cases y with
    | inl i => exact hH.2.2.1 i τ
    | inr j => exact hH.2.2.2 j τ
  -- the parameters at which a hybrid lies over the closed square
  have hparam : ∀ p : ℝ × ℝ, |p.1 - e| < δ₂ → |p.2 - e| < δ₂ →
      (∀ τ ∈ Icc (t₀ - w) (t₀ + w),
        proj (hybridCurve F e χ k p τ) ∈ Metric.closedBall x₀ (3 * ρ) ↔ τ ∈ Icc τm τp) →
      ∀ y, ∀ τ ∈ familyDomain y,
        proj (hybridCurve F e χ y p τ) ∈ Metric.closedBall x₀ (3 * ρ) →
        ∃ j : Fin 1, (fun _ : Fin 1 => k) j = y ∧ ∃ σ ∈ Icc τm τp, SameParam y σ τ := by
    intro p h1 h2 hcl y τ hτ hqr
    have h3 := hclose p h1 h2 y τ hτ
    have h4 : projCurve F y e τ ∈ Metric.closedBall x₀ r := by
      rw [Metric.mem_closedBall] at hqr ⊢
      have h5 := dist_triangle (projCurve F y e τ) (proj (hybridCurve F e χ y p τ)) x₀
      rw [dist_comm] at h3
      linarith
    obtain ⟨-, hy, m, hm0, hmw⟩ := hloc y τ hτ h4
    have h5 : hybridCurve F e χ y p (τ - m) = hybridCurve F e χ y p τ :=
      hybridCurve_sub_int F e χ y p τ m fun i hi => hm0 (by rw [hi]; rfl)
    have h6 : τ - m ∈ Icc (t₀ - w) (t₀ + w) := by
      rw [abs_lt] at hmw
      exact ⟨by linarith [hmw.1], by linarith [hmw.2]⟩
    refine ⟨0, hy.symm, τ - m, (hcl _ h6).1 ?_, ?_⟩
    · rw [← hy, h5]
      exact hqr
    · cases y with
      | inl i =>
        have hm : m = 0 := hm0 rfl
        show τ - (m : ℝ) = τ
        rw [hm, Int.cast_zero, sub_zero]
      | inr j => exact ⟨-m, by push_cast; ring⟩
  -- the two hybrids are the same curves where one of them does not lie over the open square
  have hagree : ∀ y, ∀ τ ∈ familyDomain y,
      (proj (hybridCurve F e χ y (s, s) τ) ∉ Metric.ball x₀ (3 * ρ) ∨
        proj (hybridCurve F e χ y (s, t) τ) ∉ Metric.ball x₀ (3 * ρ)) →
      hybridCurve F e χ y (s, t) τ = hybridCurve F e χ y (s, s) τ := by
    intro y τ hτ hn
    have h0 : χ (projCurve F y e τ) = 0 := by
      rcases hn with hn | hn
      · exact hχzero (s, s) hsδ₂ hsδ₂ y τ hτ hn
      · exact hχzero (s, t) hsδ₂ htδ₂ y τ hτ hn
    rw [hybridCurve_of_eq_zero h0, hybridCurve_of_eq_zero h0]
  -- the ends of the window are far from the cusp parameter and lie over different points
  have hzone_lt : ∀ τ, |τ - t₀| ≤ c₁ →
      dist (proj (hybridCurve F e χ k (s, s) τ)) x₀ < 2 * ρ := by
    intro τ hτ
    have h3 := hclose (s, s) hsδ₂ hsδ₂ k τ (hdomW (hzoneW τ hτ))
    have h4 := hzone τ hτ
    rw [Metric.mem_ball] at h4
    have h5 := dist_triangle (proj (hybridCurve F e χ k (s, s) τ)) (projCurve F k e τ) x₀
    linarith
  have hfar : ∀ τ, proj (hybridCurve F e χ k (s, s) τ) ∈ Metric.sphere x₀ (3 * ρ) →
      c₁ < |τ - t₀| := by
    intro τ hτ
    by_contra hcon
    have h1 := hzone_lt τ (not_lt.1 hcon)
    rw [Metric.mem_sphere] at hτ
    linarith
  have hne_ends : proj (hybridCurve F e χ k (s, s) τm) ≠
      proj (hybridCurve F e χ k (s, s) τp) := by
    intro heq0
    refine hds₁ (τm, τp) ⟨⟨hIcc τm (left_mem_Icc.2 hlt.le), hIcc τp (right_mem_Icc.2 hlt.le)⟩,
      (hfar τm hsm).le⟩ ?_
    show dslope (fun x' => proj (hybridCurve F e χ k (s, s) x')) τm τp = 0
    rw [dslope_of_ne _ hlt.ne', slope_def_module]
    show (τp - τm)⁻¹ • (proj (hybridCurve F e χ k (s, s) τp) -
      proj (hybridCurve F e χ k (s, s) τm)) = 0
    rw [heq0, sub_self, smul_zero]
  have hsph : ∀ q : ℝ × ℝ, q ∈ Metric.sphere x₀ (3 * ρ) →
      q ∈ Metric.closedBall x₀ (3 * ρ) \ Metric.ball x₀ (3 * ρ) := fun q hq =>
    ⟨Metric.sphere_subset_closedBall hq, fun hb => by
      rw [Metric.mem_sphere] at hq
      rw [Metric.mem_ball] at hb
      linarith⟩
  -- the local change
  have base : IsLocalChange (F s) H (fun _ : Fin 1 => k) (fun _ => τm) fun _ => τp := by
    refine isLocalChange_of_windows (D := Metric.closedBall x₀ (3 * ρ))
      (U := Metric.ball x₀ (3 * ρ)) Metric.ball_subset_closedBall
      (hH.1.trans (hF.width_eq s e).symm) (hH.2.1.trans (hF.height_eq s e).symm) hgs hgH
      (fun _ => hlt)
      (fun _ => window_mem_of_subset_familyDomain (by linarith) hdomW hm1 hp2 hlen)
      (fun j j' hjj' => absurd (Subsingleton.elim j j') hjj') ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro y τ hτ hD
      rw [hcurve₁] at hD
      exact hparam (s, s) hsδ₂ hsδ₂ hc1 y τ hτ hD
    · intro y τ hτ hD
      rw [hcurve₂] at hD
      exact hparam (s, t) hsδ₂ htδ₂ hc1' y τ hτ hD
    · intro j σ hσ
      rw [hcurve₁]
      exact hc2 σ hσ
    · intro j σ hσ
      rw [hcurve₂]
      exact hc2' σ hσ
    · intro j
      rw [hcurve₁]
      exact hsph _ hsm
    · intro j
      rw [hcurve₁]
      exact hsph _ hsp
    · intro y τ hτ hn
      rw [hcurve₁] at hn
      rw [hcurve₁, hcurve₂]
      exact hagree y τ hτ (Or.inl hn)
    · intro j j' σ σ' hσ hσ' hne
      rw [hcurve₁, hcurve₁] at hne ⊢
      rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl
      · exact absurd rfl hne
      · exact hne_ends
      · exact fun h' => hne_ends h'.symm
      · exact absurd rfl hne
  -- the parameters of the double point lie inside the window
  have hin_window : ∀ x, |x - t₀| ≤ c₁ → x ∈ Ioo τm τp := by
    intro x hxz
    have h1 : x ∈ Icc τm τp :=
      (hc1 x (hzoneW x hxz)).1 (hzone_ball (s, s) hsδ₂ hsδ₂ x hxz)
    refine ⟨lt_of_le_of_ne h1.1 ?_, lt_of_le_of_ne h1.2 ?_⟩
    · rintro rfl
      exact absurd hxz (not_le.2 (hfar _ hsm))
    · rintro rfl
      exact absurd hxz (not_le.2 (hfar _ hsp))
  -- the two cases: the curl is on the earlier or on the later side of the event
  rcases lt_or_gt_of_ne hκ with hκ | hκ
  · have h1 : 0 < κ * (s - e) := mul_pos_of_neg_of_neg hκ (by linarith)
    have h2 : κ * (t - e) ≤ 0 := (mul_neg_of_neg_of_pos hκ (by linarith)).le
    obtain ⟨x, y, hx, hxy, hy, heq, huniq⟩ := hdesc s hsε₁ hsε₂ h1
    have hinj_t := hinjW t htε₁ h2
    have hxz : |x - t₀| ≤ c₁ := by
      rw [abs_le]
      constructor <;> linarith
    have hyz : |y - t₀| ≤ c₁ := by
      rw [abs_le]
      constructor <;> linarith
    refine ⟨τm, τp, x, y, Or.inr ⟨base.symm, ?_, (hin_window x hxz).1, hxy,
      (hin_window y hyz).2, ?_, ?_⟩⟩
    · intro u hu v hv huv
      have huv' : proj (H.curve k u) = proj (H.curve k v) := huv
      rw [hcurve₂, hcurve₂] at huv'
      by_contra hne
      obtain ⟨hu1, hv1⟩ := hDH u v (hIcc u hu) (hIcc v hv) hne huv'
      rw [hHt u hu1.le, hHt v hv1.le] at huv'
      exact hne (hinj_t (hIcc u hu) (hIcc v hv) huv')
    · rw [hcurve₁, hcurve₁, hSs, hSs]
      exact heq
    · intro x' hx' y' hy' hlt' heq'
      rw [hcurve₁, hcurve₁, hSs, hSs] at heq'
      exact huniq x' (hIcc x' hx') y' (hIcc y' hy') hlt' heq'
  · have h1 : κ * (s - e) ≤ 0 := (mul_neg_of_pos_of_neg hκ (by linarith)).le
    have h2 : 0 < κ * (t - e) := mul_pos hκ (by linarith)
    obtain ⟨x, y, hx, hxy, hy, heq, huniq⟩ := hdesc t htε₁ htε₂ h2
    have hinj_s := hinjW s hsε₁ h1
    have hxz : |x - t₀| ≤ c₁ := by
      rw [abs_le]
      constructor <;> linarith
    have hyz : |y - t₀| ≤ c₁ := by
      rw [abs_le]
      constructor <;> linarith
    refine ⟨τm, τp, x, y, Or.inl ⟨base, ?_, (hin_window x hxz).1, hxy,
      (hin_window y hyz).2, ?_, ?_⟩⟩
    · intro u hu v hv huv
      have huv' : proj ((F s).curve k u) = proj ((F s).curve k v) := huv
      rw [hcurve₁, hcurve₁, hSs, hSs] at huv'
      exact hinj_s (hIcc u hu) (hIcc v hv) huv'
    · rw [hcurve₂, hcurve₂, hHt x hxz, hHt y hyz]
      exact heq
    · intro x' hx' y' hy' hlt' heq'
      rw [hcurve₂, hcurve₂] at heq'
      obtain ⟨hx1, hy1⟩ := hDH x' y' (hIcc x' hx') (hIcc y' hy') hlt'.ne heq'
      rw [hHt x' hx1.le, hHt y' hy1.le] at heq'
      exact huniq x' (hIcc x' hx') y' (hIcc y' hy') hlt' heq'

end TangleB
