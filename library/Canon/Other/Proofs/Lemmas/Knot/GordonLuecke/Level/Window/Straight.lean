import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.AdaptTube
import Canon.Other.Proofs.Manifold.SphereOrientation

/-!
# Straightening a tube over an interval of levels

Over a closed interval without critical values of the height along the core of a tube the height
near the core is carried to that along the core by a small slide of the normal discs.

## Main results

* `Canon.GordonLuecke.isOrientationPreserving_of_eqOn_id`
* `Canon.GordonLuecke.exists_straightSlide`
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke

open ThinPosition

attribute [local instance] ThinPosition.adaptTube_fact_four

variable {f : Circle × ℂ → SphereThree}

/-- A diffeomorphism of the three-sphere that is the identity on a nonempty open set preserves
orientations. -/
theorem isOrientationPreserving_of_eqOn_id
    {Φ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {U : Set SphereThree} (hU : IsOpen U)
    (hne : U.Nonempty) (hid : ∀ x ∈ U, Φ x = x) :
    IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) Φ := by
  obtain ⟨x, hx⟩ := hne
  have hcon : IsPreconnected (univ : Set SphereThree) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, image_univ, Subtype.range_coe]
    exact isPreconnected_sphere
      (by rw [← Module.finrank_eq_rank]; simp) (0 : EuclideanSpace ℝ (Fin 4)) 1
  exact fun y => ((preservesOrientationAt_id x).congr (f' := Φ)
      ((hU.eventually_mem hx).mono hid)).of_isPreconnected (s := univ)
    (fun p _ => (Φ.contMDiff.of_le (by simp)).contMDiffAt)
    (fun p _ => bijective_differential (Φ.isLocalDiffeomorph p) (by simp)) (mem_univ _)
    (mem_univ y) (hs := hcon)

/-- The height along a core increases or decreases through the levels of a slightly larger
interval, uniformly. -/
private theorem exists_margin (hf : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) {lo hi : ℝ}
    (hcore : ∀ θ, tubeHeight f (θ, 0) ∈ Icc lo hi →
      deriv (fun t => tubeHeight f (t, 0)) θ ≠ 0) :
    ∃ ε > 0, ∀ s t, tubeHeight f (s, 0) ∈ Icc (lo - ε) (hi + ε) → |t| ≤ ε →
      deriv (fun t => tubeHeight f (t, 0)) (s + t) ≠ 0 := by
  set g : ℝ → ℝ := fun s => tubeHeight f (s, 0)
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_tubeHeight hf).comp (contDiff_id.prodMk contDiff_const)
  have hg' : Continuous (deriv g) := hg.continuous_deriv (by simp)
  have hev : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)), ∀ s ∈ Icc 0 (2 * Real.pi),
      g s ∈ Icc (lo - q.1) (hi + q.1) → deriv g (s + q.2) ≠ 0 :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => by
      by_cases hs : g s ∈ Icc lo hi
      · filter_upwards [(hg'.comp (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ =>
          p.2 + p.1.2)).continuousAt.eventually_ne (by simpa using hcore s hs)] with p hp _
        exact hp
      · have hcl : IsClosed {p : (ℝ × ℝ) × ℝ | g p.2 ∈ Icc (lo - p.1.1) (hi + p.1.1)} :=
          (isClosed_le (by fun_prop) (hg.continuous.comp continuous_snd)).inter
            (isClosed_le (hg.continuous.comp continuous_snd) (by fun_prop))
        filter_upwards [hcl.isOpen_compl.mem_nhds (by simpa using hs)] with p hp h
        exact absurd h hp
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hper : Periodic g (2 * Real.pi) := fun s => by
    simpa using tubeHeight_add_two_pi (f := f) (s, (0 : ℂ))
  refine ⟨r / 2, half_pos hr, fun s t hs ht => ?_⟩
  obtain ⟨s', hs', e⟩ := Periodic.exists_mem_Ico₀
    (f := fun s => (g s, deriv g (s + t))) (fun s => Prod.ext (hper s) (by
      show deriv g (s + 2 * Real.pi + t) = _
      rw [show s + 2 * Real.pi + t = s + t + 2 * Real.pi by ring,
        ← deriv_comp_add_const g (2 * Real.pi) (s + t), funext hper])) Real.two_pi_pos s
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
  simp only at e₁ e₂
  rw [e₂]
  refine hball (y := (r / 2, t)) ?_ s' ⟨hs'.1, hs'.2.le⟩ ?_
  · rw [Prod.dist_eq, Real.dist_0_eq_abs, Real.dist_0_eq_abs, abs_of_pos (half_pos hr)]
    exact max_lt (by linarith) (by linarith)
  · exact e₁ ▸ hs

/-- Next to the core, over a slightly larger interval, an angle that vanishes on the core leads to
the point of the core of the same height. -/
private theorem exists_windowAngle (hf : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f)
    {lo hi : ℝ} (hle : lo ≤ hi)
    (hcore : ∀ θ, tubeHeight f (θ, 0) ∈ Icc lo hi →
      deriv (fun t => tubeHeight f (t, 0)) θ ≠ 0) :
    ∃ ε > 0, ∃ r > 0, ∃ E : Circle × ℂ → ℝ,
      (∀ z, ∀ w ∈ ball (0 : ℂ) r, ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ) ∞ E (z, w)) ∧
      (∀ z, E (z, 0) = 0) ∧
      ∀ z, ∀ w ∈ ball (0 : ℂ) r, (f (z, 0)).1 3 ∈ Icc (lo - 2 * ε) (hi + 2 * ε) →
        (f (z * Circle.exp (E (z, w)), 0)).1 3 = (f (z, w)).1 3 := by
  set h : Circle × ℂ → ℝ := fun p => (f p).1 3
  set g : Circle → ℝ := fun z => h (z, 0)
  set gl : ℝ → ℝ := fun s => tubeHeight f (s, 0)
  have hgl : ContDiff ℝ ∞ gl :=
    (contDiff_tubeHeight hf.contMDiff).comp (contDiff_id.prodMk contDiff_const)
  have hhs : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ) ∞ h :=
    ((EuclideanSpace.proj (3 : Fin 4) :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.contMDiff).comp
      (contMDiff_coe_sphere.comp hf.contMDiff)
  have hgs : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ g := hhs.comp (contMDiff_id.prodMk contMDiff_const)
  have hgexp : ∀ s, g (Circle.exp s) = gl s := fun s => rfl
  obtain ⟨e, he, hmono⟩ := exists_margin hf.contMDiff hcore
  set τ := min e 1
  have hτ : 0 < τ := lt_min he one_pos
  set ε := e / 4 with hε
  have hε0 : 0 < ε := by positivity
  set J := Ioo (lo - 4 * ε) (hi + 4 * ε)
  -- on the levels near the interval the height has one value in a short arc
  have huniq : ∀ z a b, g z ∈ J → |a| ≤ τ → |b| ≤ τ →
      g (z * Circle.exp a) = g (z * Circle.exp b) → a = b := by
    intro z a b hz ha hb hab
    obtain ⟨s, rfl⟩ : ∃ s, Circle.exp s = z := ⟨_, Circle.exp_arg z⟩
    rw [← Circle.exp_add, ← Circle.exp_add, hgexp, hgexp] at hab
    have key : ∀ a b, |a| ≤ τ → |b| ≤ τ → gl (s + a) = gl (s + b) → ¬a < b := by
      intro a b ha hb hab hlt
      obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero (show s + a < s + b by linarith)
        hgl.continuous.continuousOn hab
      refine hmono s (c - s) ⟨?_, ?_⟩ ?_ (by rwa [add_sub_cancel])
      · linarith [hz.1, hgexp s]
      · linarith [hz.2, hgexp s]
      · have := abs_le.1 ha
        have := abs_le.1 hb
        exact abs_le.2 ⟨by linarith [hc.1, min_le_left e 1], by linarith [hc.2, min_le_left e 1]⟩
    exact le_antisymm (not_lt.1 (key b a hb ha hab.symm)) (not_lt.1 (key a b ha hb hab))
  -- the angle to the core point of the same height
  let Δ : Circle × ℂ → ℝ := fun p =>
    invFunOn (fun t => g (p.1 * Circle.exp t)) (Ioo (-τ) τ) (h p)
  have hΔ : ∀ p : Circle × ℂ, g p.1 ∈ J → ∀ t, |t| < τ → g (p.1 * Circle.exp t) = h p →
      Δ p = t := by
    intro p hp t ht he
    have hex : ∃ a ∈ Ioo (-τ) τ, g (p.1 * Circle.exp a) = h p := ⟨t, abs_lt.1 ht, he⟩
    exact huniq _ _ _ hp (abs_lt.2 (invFunOn_mem hex)).le ht.le
      ((invFunOn_eq hex).trans he.symm)
  have hlocal : ∀ (z₀ : Circle) (w₀ : ℂ) (t₀ : ℝ), g z₀ ∈ J → |t₀| < τ →
      g (z₀ * Circle.exp t₀) = h (z₀, w₀) →
      ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ) ∞ Δ (z₀, w₀) ∧
        ∀ᶠ p in 𝓝 (z₀, w₀), |Δ p| < τ ∧ g (p.1 * Circle.exp (Δ p)) = h p := by
    intro z₀ w₀ t₀ hz₀ ht₀ hval
    obtain ⟨s₀, rfl⟩ : ∃ s₀, Circle.exp s₀ = z₀ := ⟨_, Circle.exp_arg z₀⟩
    rw [← Circle.exp_add, hgexp] at hval
    have hc : deriv gl (s₀ + t₀) ≠ 0 := hmono s₀ t₀
      ⟨by linarith [hz₀.1, hgexp s₀], by linarith [hz₀.2, hgexp s₀]⟩
      (ht₀.le.trans (min_le_left _ _))
    have hd := ((hgl.differentiable (by simp) (s₀ + t₀)).hasDerivAt).hasFDerivAt_equiv hc
    set ψ := hgl.contDiffAt.localInverse hd (by simp)
    have hψ₀ : ψ (h (Circle.exp s₀, w₀)) = s₀ + t₀ := by
      rw [← hval]
      exact hgl.contDiffAt.localInverse_apply_image hd (by simp)
    let σ : Circle × ℂ → ℝ := fun p => s₀ + Complex.arg (p.1 / Circle.exp s₀ : Circle)
    have hσexp : ∀ p, Circle.exp (σ p) = p.1 := fun p => by
      rw [Circle.exp_add, Circle.exp_arg, mul_div_cancel]
    have hσ₀ : σ (Circle.exp s₀, w₀) = s₀ := by simp [σ]
    have hσs : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ) ∞ σ (Circle.exp s₀, w₀) :=
      contMDiffAt_const.add ((TQFT.contMDiffAt_circleArg (z := Circle.exp s₀ / Circle.exp s₀)
        (by simp [Real.pi_ne_zero.symm])).comp (Circle.exp s₀, w₀)
          (f := fun q : Circle × ℂ => q.1 / Circle.exp s₀)
          (by simp only [div_eq_mul_inv]; exact contMDiffAt_fst.mul contMDiffAt_const))
    let d : Circle × ℂ → ℝ := fun p => ψ (h p) - σ p
    have hds : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ) ∞ d (Circle.exp s₀, w₀) := by
      refine (ContMDiffAt.comp (Circle.exp s₀, w₀) (g := ψ) ?_ (hhs _)).sub hσs
      rw [← hval]
      exact (hgl.contDiffAt.to_localInverse hd (by simp)).contMDiffAt
    have hd₀ : d (Circle.exp s₀, w₀) = t₀ := by simp only [d, hψ₀, hσ₀, add_sub_cancel_left]
    have hright : ∀ᶠ y in 𝓝 (h (Circle.exp s₀, w₀)), gl (ψ y) = y := by
      rw [← hval]
      exact (hgl.contDiffAt.hasStrictFDerivAt' hd (by simp)).eventually_right_inverse
    have hev : ∀ᶠ p in 𝓝 (Circle.exp s₀, w₀),
        |d p| < τ ∧ g (p.1 * Circle.exp (d p)) = h p ∧ Δ p = d p := by
      filter_upwards [(hhs.continuous.tendsto _).eventually hright,
        hds.continuousAt.abs.eventually_lt continuousAt_const (by rwa [hd₀]),
        (hgs.continuous.comp continuous_fst).continuousAt.eventually_mem
          (isOpen_Ioo.mem_nhds hz₀)] with p hp hdp hgp
      have he : g (p.1 * Circle.exp (d p)) = h p := by
        rw [← hσexp p, ← Circle.exp_add, hgexp]
        simpa [d] using hp
      exact ⟨hdp, he, hΔ p hgp _ hdp he⟩
    exact ⟨hds.congr_of_eventuallyEq (hev.mono fun p hp => hp.2.2),
      hev.mono fun p hp => hp.2.2.symm ▸ ⟨hp.1, hp.2.1⟩⟩
  -- the window
  let χb : ContDiffBump ((lo + hi) / 2) :=
    ⟨(hi - lo) / 2 + 2 * ε, (hi - lo) / 2 + 3 * ε, by linarith, by linarith⟩
  let χ : Circle → ℝ := fun z => χb (g z)
  have hχs : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ χ := χb.contDiff.contMDiff.comp hgs
  have hχ1 : ∀ z, g z ∈ Icc (lo - 2 * ε) (hi + 2 * ε) → χ z = 1 := fun z hz =>
    χb.one_of_mem_closedBall (by
      rw [mem_closedBall, Real.dist_eq]
      show _ ≤ (hi - lo) / 2 + 2 * ε
      exact abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  set C := g ⁻¹' Icc (lo - 3 * ε) (hi + 3 * ε)
  have hCc : IsClosed C := isClosed_Icc.preimage hgs.continuous
  have hχ0 : ∀ z ∉ C, χ z = 0 := fun z hz => χb.zero_of_le_dist (by
    show (hi - lo) / 2 + 3 * ε ≤ _
    rw [Real.dist_eq]
    by_contra hlt
    have := abs_lt.1 (not_le.1 hlt)
    exact hz ⟨by linarith, by linarith⟩)
  have hCJ : ∀ z ∈ C, g z ∈ J := fun z hz =>
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hnear : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ z ∈ C,
      |Δ (z, w)| < τ ∧ g (z * Circle.exp (Δ (z, w))) = h (z, w) :=
    hCc.isCompact.eventually_forall_of_forall_eventually fun z hz =>
      (continuous_swap.tendsto (((0 : ℂ), z))).eventually
        (hlocal z 0 0 (hCJ z hz) (by simpa using hτ) (by simp [g])).2
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff.1 hnear
  let E : Circle × ℂ → ℝ := fun p => χ p.1 * Δ p
  have hEs : ∀ z, ∀ w ∈ ball (0 : ℂ) r, ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ) ∞ E (z, w) := by
    intro z w hw
    by_cases hz : z ∈ C
    · obtain ⟨h₁, h₂⟩ := hrb hw z hz
      exact ((hχs _).comp (z, w) contMDiffAt_fst).mul (hlocal z w _ (hCJ z hz) h₁ h₂).1
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually_mem (hCc.isOpen_compl.mem_nhds hz)]
        with q hq
      simp [E, hχ0 _ hq]
  have hE0 : ∀ z, E (z, 0) = 0 := fun z => by
    by_cases hz : z ∈ C
    · simp [E, hΔ (z, 0) (hCJ z hz) 0 (by simpa using hτ) (by simp [g])]
    · simp [E, hχ0 z hz]
  refine ⟨ε, hε0, r, hr, E, hEs, hE0, fun z w hw hz => ?_⟩
  have hEΔ : E (z, w) = Δ (z, w) := by
    show χ z * _ = _
    rw [hχ1 z hz, one_mul]
  rw [hEΔ]
  exact (hrb (y := w) hw z ⟨by linarith [hz.1], by linarith [hz.2]⟩).2

/-- **Over an interval without critical values a small slide makes the levels straight near the
core.** -/
theorem exists_straightSlide (hfo : IsOpenEmbedding f)
    (hf : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) {lo hi : ℝ} (hle : lo ≤ hi)
    (hcore : ∀ θ, tubeHeight f (θ, 0) ∈ Icc lo hi → deriv (fun t => tubeHeight f (t, 0)) θ ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (A : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (D : Circle × ℂ → ℝ) (ρ : ℝ), 0 < ρ ∧
      (∀ p, |D p| ≤ δ) ∧ (∀ z, D (z, 0) = 0) ∧
      (∀ z w, A (f (z, w)) = f (z * Circle.exp (D (z, w)), w)) ∧ (∀ x ∉ range f, A x = x) ∧
      IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) A ∧
      ∀ z v, ‖v‖ ≤ ρ → ((A (f (z, v))).1 3 ∈ Icc lo hi ∨ (f (z, 0)).1 3 ∈ Icc lo hi) →
        (A (f (z, v))).1 3 = (f (z, 0)).1 3 := by
  set h : Circle × ℂ → ℝ := fun p => (f p).1 3
  set g : Circle → ℝ := fun z => h (z, 0)
  have hhs : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ) ∞ h :=
    ((EuclideanSpace.proj (3 : Fin 4) :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.contMDiff).comp
      (contMDiff_coe_sphere.comp hf.contMDiff)
  have hgs : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ g := hhs.comp (contMDiff_id.prodMk contMDiff_const)
  obtain ⟨ε, hε0, r, hr, E, hEs, hE0, hE⟩ := exists_windowAngle hf hle hcore
  -- how little the height moves
  have hmod : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℂ)), ∀ z ∈ (univ : Set Circle),
      |h (z * Circle.exp q.1, q.2) - g z| < ε :=
    isCompact_univ.eventually_forall_of_forall_eventually fun z _ => by
      have hc : Continuous fun p : (ℝ × ℂ) × Circle =>
          |h (p.2 * Circle.exp p.1.1, p.1.2) - g p.2| :=
        ((hhs.continuous.comp (by fun_prop)).sub (hgs.continuous.comp continuous_snd)).abs
      exact hc.continuousAt.eventually_lt continuousAt_const (by simpa [g] using hε0)
  obtain ⟨μ, hμ, hμb⟩ := Metric.eventually_nhds_iff.1 hmod
  set η := min δ (μ / 2)
  have hη : 0 < η := lt_min hδ (half_pos hμ)
  -- the slide
  let Et : ℝ × ℂ → ℝ := fun q => E (Circle.exp q.1, q.2)
  have hU : IsOpen ((univ : Set ℝ) ×ˢ ball (0 : ℂ) r) := isOpen_univ.prod isOpen_ball
  have hEt : ContDiffOn ℝ ∞ Et (univ ×ˢ ball 0 r) := fun q hq =>
    (contMDiffAt_iff_contDiffAt.1
      ((hEs (Circle.exp q.1) q.2 hq.2).comp q (g := E)
        (f := fun q : ℝ × ℂ => (Circle.exp q.1, q.2)) (contMDiff_unrollTube q))).contDiffWithinAt
  have hEd : ∀ s, ∀ w ∈ ball (0 : ℂ) r,
      HasDerivAt (fun t => E (Circle.exp t, w)) (fderiv ℝ Et (s, w) (1, 0)) s := fun s w hw =>
    ((hEt.differentiableOn (by simp)).differentiableAt (hU.mem_nhds ⟨trivial, hw⟩)).hasFDerivAt
      |>.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s w))
  have hsmall : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ s ∈ Icc 0 (2 * Real.pi),
      |Et (s, w)| < η ∧ |fderiv ℝ Et (s, w) (1, 0)| < 1 :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => by
      have hmem : (s, (0 : ℂ)) ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) r := ⟨trivial, mem_ball_self hr⟩
      have hsw : Tendsto Prod.swap (𝓝 ((0 : ℂ), s)) (𝓝 (s, (0 : ℂ))) := continuous_swap.tendsto _
      refine hsw.eventually (Eventually.and (p := fun q => |Et q| < η)
        (q := fun q => |fderiv ℝ Et q (1, 0)| < 1) ?_ ?_)
      · exact (hEt.continuousOn.continuousAt (hU.mem_nhds hmem)).abs.eventually_lt
          continuousAt_const (by simpa [Et, hE0] using hη)
      · refine (((hEt.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt
          (hU.mem_nhds hmem)).clm_apply continuousAt_const).abs.eventually_lt continuousAt_const ?_
        rw [← (hEd s 0 (mem_ball_self hr)).deriv]
        simp [hE0]
  obtain ⟨r', hr', hrb'⟩ := Metric.eventually_nhds_iff.1 hsmall
  set ρ := min (min r r') μ / 4 with hρdef
  have hρ : 0 < ρ := by positivity
  have hρr : 2 * ρ < r ∧ 2 * ρ < r' ∧ ρ < μ := by
    refine ⟨?_, ?_, ?_⟩ <;>
      linarith [min_le_left (min r r') μ, min_le_right (min r r') μ, min_le_left r r',
        min_le_right r r']
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let fade : ℂ → ℝ := fun w => b (‖w‖ ^ 2 / (4 * ρ ^ 2))
  have hfade0 : ∀ w : ℂ, 2 * ρ ≤ ‖w‖ → fade w = 0 := fun w hw => b.zero_of_le_dist (by
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
    show (1 : ℝ) ≤ _
    rw [le_div_iff₀ (by positivity)]
    nlinarith)
  have hfade1 : ∀ w : ℂ, ‖w‖ ≤ ρ → fade w = 1 := fun w hw => b.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (by positivity)]
    show _ ≤ (1 / 2 : ℝ)
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg w])
  let D : Circle × ℂ → ℝ := fun p => fade p.2 * E p
  have hDs : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ) ∞ D := fun p => by
    by_cases hp : ‖p.2‖ < r
    · exact (((b.contDiff.comp ((contDiff_norm_sq ℝ).div_const _)).contMDiff.comp
        contMDiff_snd) p).mul (hEs p.1 p.2 (mem_ball_zero_iff.2 hp))
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds
        (show 2 * ρ < ‖p.2‖ by linarith [hρr.1])] with q hq
      simp [D, hfade0 _ (show 2 * ρ ≤ ‖q.2‖ from le_of_lt hq)]
  have hper : ∀ w θ, w ∈ ball (0 : ℂ) r' → |E (Circle.exp θ, w)| < η ∧
      (w ∈ ball (0 : ℂ) r → |deriv (fun t => E (Circle.exp t, w)) θ| < 1) := fun w θ hw => by
    have hp : Periodic (fun t => E (Circle.exp t, w)) (2 * Real.pi) := fun t => by
      simp [Circle.exp_add, Circle.exp_two_pi]
    obtain ⟨θ', hθ', eq⟩ := Periodic.exists_mem_Ico₀
      (f := fun s => (E (Circle.exp s, w), deriv (fun t => E (Circle.exp t, w)) s))
      (fun s => Prod.ext (hp s) (by
        show deriv _ (s + 2 * Real.pi) = _
        rw [← deriv_comp_add_const (fun t => E (Circle.exp t, w)) (2 * Real.pi) s, funext hp]))
      Real.two_pi_pos θ
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 eq
    have := hrb' hw θ' ⟨hθ'.1, hθ'.2.le⟩
    simp only at e₁ e₂
    rw [e₁, e₂]
    exact ⟨this.1, fun hwr => by rw [(hEd θ' w hwr).deriv]; exact this.2⟩
  have hfade : ∀ w, |fade w| ≤ 1 := fun w => by
    rw [abs_of_nonneg b.nonneg]; exact b.le_one
  have hDle : ∀ p, |D p| ≤ η := fun p => by
    by_cases hp : ‖p.2‖ < 2 * ρ
    · have := (hper p.2 (Complex.arg p.1) (mem_ball_zero_iff.2 (by linarith [hρr.2.1]))).1
      rw [Circle.exp_arg] at this
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hfade _)).trans this.le
    · simp [D, hfade0 _ (not_lt.1 hp), hη.le]
  have hinc : ∀ θ w, 0 < 1 + deriv (fun t => D (Circle.exp t, w)) θ := fun θ w => by
    by_cases hw : ‖w‖ < 2 * ρ
    · have h1 := (hper w θ (mem_ball_zero_iff.2 (by linarith [hρr.2.1]))).2
        (mem_ball_zero_iff.2 (by linarith [hρr.1]))
      have h2 : |fade w * deriv (fun t => E (Circle.exp t, w)) θ| < 1 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hfade _)).trans_lt h1
      simp only [D, deriv_const_mul_field']
      linarith [(abs_lt.1 h2).1]
    · simp [D, hfade0 _ (not_lt.1 hw)]
  obtain ⟨B, hB, hBfix⟩ := exists_angleSlide hfo hf hDs (R := 2 * ρ)
    (fun p hp => by simp [D, hfade0 _ hp.le]) hinc
  obtain ⟨y, -, hy⟩ := exists_symm_slide hfo hB hBfix
  have hBsymm : ∀ z w, B.symm (f (z, w)) = f (z * Circle.exp (-D (y (z, w), w)), w) :=
    fun z w => (hy (z, w)).1.trans (congrArg (fun a => f (a, w))
      (show y (z, w) = z * Circle.exp (-D (y (z, w), w)) by
        rw [Circle.exp_neg, eq_mul_inv_iff_mul_eq]; exact (hy (z, w)).2))
  refine ⟨B.symm, fun p => -D (y p, p.2), ρ, hρ,
    fun p => (abs_neg _).trans_le ((hDle _).trans (min_le_left _ _)),
    fun z => by simp [D, hE0], hBsymm, fun x hx => ?_, ?_, fun z v hv hor => ?_⟩
  · conv_lhs => rw [← hBfix x hx]
    exact B.symm_apply_apply x
  · refine isOrientationPreserving_of_eqOn_id
      (U := f '' {p : Circle × ℂ | 2 * ρ < ‖p.2‖})
      (hfo.isOpenMap _ (isOpen_lt continuous_const continuous_snd.norm))
      ⟨_, mem_image_of_mem f (show ((1 : Circle), ((3 * ρ : ℝ) : ℂ)) ∈ _ from by
        simp only [mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_pos (by positivity)]
        linarith)⟩ ?_
    rintro _ ⟨⟨z, w⟩, hw, rfl⟩
    have hB0 : B (f (z, w)) = f (z, w) := by
      rw [hB, show D (z, w) = 0 from by simp [D, hfade0 w (le_of_lt hw)]]
      simp
    conv_lhs => rw [← hB0]
    exact B.symm_apply_apply _
  · rw [(hy (z, v)).1] at hor ⊢
    change h (y (z, v), v) ∈ _ ∨ g z ∈ _ at hor
    show h (y (z, v), v) = g z
    have hrec : y (z, v) * Circle.exp (D (y (z, v), v)) = z := (hy (z, v)).2
    set y₀ := y (z, v)
    set a := D (y₀, v)
    have hy₀ : y₀ = z * Circle.exp (-a) := by
      rw [Circle.exp_neg, eq_mul_inv_iff_mul_eq]; exact hrec
    have ha : |-a| < μ := by
      rw [abs_neg]
      exact (hDle _).trans_lt (by linarith [min_le_right δ (μ / 2)])
    have h₁ : |h (y₀, v) - g z| < ε := by
      rw [hy₀]
      exact hμb (y := (-a, v)) (by
        rw [Prod.dist_eq, Real.dist_0_eq_abs, dist_zero_right]
        exact max_lt ha (by linarith [hρr.2.2])) z trivial
    have h₂ : |g y₀ - g z| < ε := by
      rw [hy₀]
      exact hμb (y := (-a, 0)) (by
        rw [Prod.dist_eq, Real.dist_0_eq_abs, dist_zero_right, norm_zero]
        exact max_lt ha hμ) z trivial
    rw [abs_lt] at h₁ h₂
    have hgy : g y₀ ∈ Icc (lo - 2 * ε) (hi + 2 * ε) := by
      rcases hor with h' | h' <;> exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
    have hval : g (y₀ * Circle.exp (E (y₀, v))) = h (y₀, v) :=
      hE y₀ v (mem_ball_zero_iff.2 (by linarith [hρr.1])) hgy
    have hDy : a = E (y₀, v) := by
      show fade v * E (y₀, v) = _
      rw [hfade1 v hv, one_mul]
    rw [← hval, ← hDy, hrec]

end Canon.GordonLuecke

end
