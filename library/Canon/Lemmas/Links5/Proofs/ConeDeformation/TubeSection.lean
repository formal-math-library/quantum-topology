import Canon.Lemmas.Hyperbolic.TubeEndLattice
import Canon.Lemmas.Links5.Proofs.ConeDeformation.TubeChart

/-!
# A tube end has a chart

The covering of a deleted tube by a neighbourhood of the cusp has a section over the universal cover
of the deleted tube, which is a chart of the end.

## Main results

* `eqOn_of_dev_eq`: two continuous maps of a connected set with the same development agree when they
  agree at a point.
* `exists_isTubeChart_of_isTubeEnd`: a tube end has a chart whose image lies between two horoballs
  of the cusp.
-/

noncomputable section

open Hyperbolic Set Topology
open scoped MatrixGroups

namespace Links5.ConeDeformation

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {P : DevelopingPair S.homeomorph} {m l : S.Γ} {u v : ℂ} {g₀ : SL(2, ℂ)} {a b : ℂ}

/-- Two continuous maps of a connected set with the same development agree when they agree at a
point. -/
theorem eqOn_of_dev_eq {A : Type*} [TopologicalSpace A] {s : Set A} (hs : IsPreconnected s)
    {f₁ f₂ : A → UpperHalfSpace} (h₁ : ContinuousOn f₁ s) (h₂ : ContinuousOn f₂ s)
    (he : ∀ x ∈ s, P.dev (f₁ x) = P.dev (f₂ x)) {x : A} (hx : x ∈ s) (hfx : f₁ x = f₂ x) :
    EqOn f₁ f₂ s :=
  (T2Space.isSeparatedMap P.dev).eqOn_of_comp_eqOn (isLocalHomeomorph_dev P).isLocallyInjective hs
    h₁ h₂ he hx hfx

/-- A set between two horoballs that a generator of a cusp keeps lies between two horoballs in the
frame of the cusp. -/
theorem IsCuspFrame.exists_subset_subset (hc : IsCuspFrame S m l g₀ a b) {g₁ g₂ : SL(2, ℂ)}
    {N : Set UpperHalfSpace} (h₂ : horoball g₂ ⊆ N) (h₁ : N ⊆ horoball g₁)
    (hm : (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' N = N) :
    ∃ c > 0, ∃ T, 0 ≤ T ∧ {p | T < height g₀ p} ⊆ N ∧ N ⊆ {p | c < height g₀ p} := by
  obtain ⟨T, hT, hTN⟩ := exists_forall_lt_t_smul_mem_horoball
    (hc.linearIndependent.ne_zero 0) hc.left h₂ h₁ hm
  have hsub : {p | T < height g₀ p} ⊆ N := fun p hp => h₂ (smul_inv_smul g₀ p ▸ hTN _ hp)
  have h0 : (g₁⁻¹ * g₀) 1 0 = 0 := by
    refine lower_left_eq_zero_of_forall_shift_mem_horoball (hc.linearIndependent.ne_zero 0)
      (y := UpperHalfSpace.mk 0 (T + 1) (by linarith)) fun n => h₁ (hsub ?_)
    show T < height g₀ _
    rw [height_smul]
    exact lt_add_one T
  have hn : 0 < Complex.normSq ((g₁⁻¹ * g₀) 0 0) := by
    refine Complex.normSq_pos.2 fun h => ?_
    have := diag_mul_eq_one_of_lower_left_eq_zero _ h0
    rw [h, zero_mul] at this
    exact zero_ne_one this
  refine ⟨1 / Complex.normSq ((g₁⁻¹ * g₀) 0 0), one_div_pos.2 hn, T, hT, hsub, fun p hp => ?_⟩
  have h1 := h₁ hp
  rw [horoball_eq_setOf_one_lt] at h1
  have e : g₁⁻¹ • p = (g₁⁻¹ * g₀) • g₀⁻¹ • p := by rw [mul_smul, smul_inv_smul]
  change 1 < (g₁⁻¹ • p).t at h1
  rw [e, smul_t_of_lower_left_eq_zero _ h0] at h1
  show _ < (g₀⁻¹ • p).t
  rwa [div_lt_iff₀' hn]

/-- **A tube end has a chart** whose image lies between two horoballs of the cusp. -/
theorem exists_isTubeChart_of_isTubeEnd (hc : IsCuspFrame S m l g₀ a b)
    (h : P.IsTubeEnd m l u v) : ∃ (g : SL(2, ℂ)) (R : ℝ) (ψ : ℝ × ℂ → UpperHalfSpace),
      IsTubeChart P m l g u v R ψ ∧ ∃ c > 0, ∃ T, 0 ≤ T ∧
        {p | T < height g₀ p} ⊆ ψ '' tubeDomain R ∧ ψ '' tubeDomain R ⊆ {p | c < height g₀ p} := by
  classical
  obtain ⟨g₁, g₂, g, r, N, ζ, h1, h2, h3, h4, himg, hcov, hhol, hζ, he, hs⟩ := h
  obtain ⟨c, hc0, T, hT0, hTN, hNc⟩ := hc.exists_subset_subset h1 h2 h3
  set p₀ : UpperHalfSpace := g₀ • UpperHalfSpace.mk 0 (T + 1) (by linarith) with hp₀
  have hp₀T : T < height g₀ p₀ := by
    rw [hp₀, height_smul]
    exact lt_add_one T
  have hmem : ∀ p ∈ N, P.dev p ∈ Metric.thickening r ((fun p => g • p) '' {p | p.z = 0}) \
      ((fun p => g • p) '' {p | p.z = 0}) := fun p hp => himg ▸ mem_image_of_mem _ hp
  have hΦmem : ∀ p ∈ N, Real.exp (ζ p).re < Real.sinh r * (g⁻¹ • P.dev p).t := fun p hp => by
    have h := (mem_thickening_smul_setOf_z_eq_zero_iff g r _).1 (hmem p hp).1
    rwa [he p hp, Complex.norm_exp] at h
  have hr : 0 < r := by
    have h := (Real.exp_pos _).trans (hΦmem p₀ (hTN hp₀T))
    exact Real.sinh_pos_iff.1 ((pos_iff_pos_of_mul_pos h).2 (UpperHalfSpace.t_pos _))
  rw [himg] at hcov
  obtain ⟨F, hF, hFd, hF0⟩ := exists_continuous_lift_of_isCoveringMapOn_tube
    (f := N.domRestrict P.dev) (e₀ := (⟨p₀, hTN hp₀T⟩ : N)) hcov (hmem _ (hTN hp₀T))
    (ζ₀ := ζ p₀) (he _ (hTN hp₀T))
  -- the chart
  have hlog : ∀ x ∈ tubeDomain r, Real.exp (tubeLog x).1.re < Real.sinh r * (tubeLog x).2 :=
    fun x hx => by
      have h : tubeLog x ∈ range fun x : tubeDomain r => tubeLog x.1 := ⟨⟨x, hx⟩, rfl⟩
      rw [range_tubeLog] at h
      exact h.1
  let ψ : ℝ × ℂ → UpperHalfSpace := fun x =>
    if hx : x ∈ tubeDomain r then F ⟨tubeLog x, hlog x hx⟩ else p₀
  have hψ : ∀ x (hx : x ∈ tubeDomain r), ψ x = F ⟨tubeLog x, hlog x hx⟩ := fun x hx => dif_pos hx
  have hψN : ∀ x ∈ tubeDomain r, ψ x ∈ N := fun x hx => by
    rw [hψ x hx]
    exact Subtype.coe_prop _
  have hψc : ContinuousOn ψ (tubeDomain r) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : Continuous fun x : tubeDomain r => (F ⟨tubeLog x.1, hlog x.1 x.2⟩ : UpperHalfSpace) :=
      continuous_subtype_val.comp (hF.comp ((isEmbedding_tubeLog r).continuous.subtype_mk _))
    convert h using 1
    exact funext fun x => hψ x.1 x.2
  have hψd : ∀ x ∈ tubeDomain r, P.dev (ψ x) = g • tubePoint x.1 x.2 := fun x hx => by
    have h := hFd ⟨tubeLog x, hlog x hx⟩
    rw [← inv_smul_eq_iff, hψ x hx]
    exact UpperHalfSpace.ext (h.1.trans (exp_tubeLog hx.1.1 x.2)) h.2
  -- the coordinates of a point
  have hcoord : ∀ p ∈ N, ∃ x ∈ tubeDomain r, tubeLog x = (ζ p, (g⁻¹ • P.dev p).t) := fun p hp => by
    have h : ((ζ p, (g⁻¹ • P.dev p).t) : ℂ × ℝ) ∈ range fun x : tubeDomain r => tubeLog x.1 := by
      rw [range_tubeLog]
      exact ⟨hΦmem p hp, UpperHalfSpace.t_pos _⟩
    obtain ⟨x, hx⟩ := h
    exact ⟨x.1, x.2, hx⟩
  choose! Φ hΦ hΦl using hcoord
  have hinj : ∀ x ∈ tubeDomain r, ∀ y ∈ tubeDomain r, tubeLog x = tubeLog y → x = y :=
    fun x hx y hy hxy => congrArg Subtype.val
      ((isEmbedding_tubeLog r).injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  have hΦc : ContinuousOn Φ N := by
    have h : ContinuousOn (fun p => ((ζ p, (g⁻¹ • P.dev p).t) : ℂ × ℝ)) N :=
      hζ.prodMk ((continuous_snd.comp UpperHalfSpace.continuous_coords).comp
        ((moebius g⁻¹).continuous.comp P.continuous_dev)).continuousOn
    rw [continuousOn_iff_continuous_domRestrict] at h ⊢
    have h' : Continuous fun p : N => (⟨Φ p, hΦ p p.2⟩ : tubeDomain r) := by
      rw [(isEmbedding_tubeLog r).isInducing.continuous_iff]
      convert h using 1
      exact funext fun p => hΦl p p.2
    exact continuous_subtype_val.comp h'
  have hΦd : ∀ p ∈ N, g • tubePoint (Φ p).1 (Φ p).2 = P.dev p := fun p hp => by
    rw [← eq_inv_smul_iff]
    refine UpperHalfSpace.ext ?_ (Prod.ext_iff.1 (hΦl p hp)).2
    rw [← exp_tubeLog (hΦ p hp).1.1, Prod.mk.eta, (Prod.ext_iff.1 (hΦl p hp)).1, he p hp]
  -- the chart and the coordinates are inverse to each other
  have hψ₀ : ψ (Φ p₀) = p₀ := by
    rw [hψ _ (hΦ p₀ (hTN hp₀T))]
    refine Eq.trans ?_ (congrArg Subtype.val (hF0 (hΦmem _ (hTN hp₀T))))
    exact congrArg (fun q => (F q : UpperHalfSpace)) (Subtype.ext (hΦl p₀ (hTN hp₀T)))
  have hψΦ : EqOn (fun p => ψ (Φ p)) id {p | T < height g₀ p} :=
    eqOn_of_dev_eq (P := P) (isPreconnected_setOf_lt_height g₀ hT0)
      (hψc.comp (hΦc.mono hTN) fun p hp => hΦ p (hTN hp)) continuousOn_id
      (fun p hp => (hψd _ (hΦ p (hTN hp))).trans (hΦd p (hTN hp))) hp₀T hψ₀
  have hζψ : ∀ x ∈ tubeDomain r, ζ (ψ x) = (tubeLog x).1 := fun x hx => by
    have h := sub_eq_sub_of_exp_eq_exp (isPreconnected_tubeDomain r)
      (ζ := fun x => ζ (ψ x)) (ζ' := fun x => (tubeLog x).1) (hζ.comp hψc hψN)
      (continuousOn_iff_continuous_domRestrict.2
        (continuous_fst.comp (isEmbedding_tubeLog r).continuous))
      (fun x hx => by
        rw [← he _ (hψN x hx), hψd x hx, inv_smul_smul]
        exact (exp_tubeLog hx.1.1 x.2).symm) hx (hΦ p₀ (hTN hp₀T))
    beta_reduce at h
    rwa [hψ₀, hΦl p₀ (hTN hp₀T), sub_self, sub_eq_zero] at h
  have heq : ∀ (γ : S.Γ) (w : ℂ),
      (∀ p, P.hol γ (g • p) = g • UpperHalfSpace.axial w p) →
      (∀ p ∈ N, ζ ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) = ζ p + w) →
      height g₀ ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p₀) = height g₀ p₀ →
      ∀ x ∈ tubeDomain r, ψ (x.1, x.2 + w) = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ x) := by
    intro γ w hγ hγζ hγh
    have hsh : ∀ x ∈ tubeDomain r, ((x.1, x.2 + w) : ℝ × ℂ) ∈ tubeDomain r :=
      fun x hx => ⟨hx.1, trivial⟩
    have hdγ : ∀ p, P.dev ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) = P.hol γ (P.dev p) :=
      fun p => P.dev_apply γ p
    have hγ₀ : T < height g₀ ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p₀) := hγh ▸ hp₀T
    refine eqOn_of_dev_eq (P := P) (isPreconnected_tubeDomain r)
      (hψc.comp (by fun_prop) hsh)
      ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace).continuous.comp_continuousOn hψc) (fun x hx => ?_)
      (hΦ p₀ (hTN hp₀T)) ?_
    · rw [hdγ, hψd x hx, hψd _ (hsh x hx), hγ, axial_tubePoint]
    · have h1 : (((Φ p₀).1, (Φ p₀).2 + w) : ℝ × ℂ) =
          Φ ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p₀) := by
        refine hinj _ (hsh _ (hΦ p₀ (hTN hp₀T))) _ (hΦ _ (hTN hγ₀)) ?_
        rw [hΦl _ (hTN hγ₀), hγζ p₀ (hTN hp₀T), hdγ, ← hΦd p₀ (hTN hp₀T), hγ, inv_smul_smul,
          axial_tubePoint]
        have h1 : (tubeLog (Φ p₀)).1 = ζ p₀ := (Prod.ext_iff.1 (hΦl p₀ (hTN hp₀T))).1
        refine Prod.ext ?_ rfl
        rw [← h1]
        simp only [tubeLog]
        ring
      rw [h1, hψ₀]
      exact hψΦ hγ₀
  refine ⟨g, r, ψ, ⟨hr, hψc, hψd, heq m u (fun p => (hhol p).1) (fun p hp => (hs p hp).1) ?_,
    heq l v (fun p => (hhol p).2) (fun p hp => (hs p hp).2) ?_, fun x hx y hy hxy => ?_⟩,
    c, hc0, T, hT0, fun p hp => ⟨Φ p, hΦ p (hTN hp), hψΦ hp⟩, ?_⟩
  · simpa using hc.height_apply 1 0 p₀
  · simpa using hc.height_apply 0 1 p₀
  · refine hinj x hx y hy (Prod.ext ?_ ?_)
    · rw [← hζψ x hx, ← hζψ y hy, hxy]
    · have h1 := (hψd x hx).symm.trans ((congrArg P.dev hxy).trans (hψd y hy))
      exact congrArg UpperHalfSpace.t (smul_left_cancel g h1)
  · rintro _ ⟨x, hx, rfl⟩
    exact hNc (hψN x hx)

end Links5.ConeDeformation

end
