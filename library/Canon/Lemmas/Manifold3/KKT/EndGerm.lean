/-
Framings and propagators see only the germ of the parametrisation at infinity.
-/
import Canon.Manifold.FramingNumber

/-!
# The germ of the parametrisation at infinity

A framing standard at infinity, a propagator and a Pontryagin number for the parametrisation `e`
are of the same kind for any parametrisation that agrees with `e` on a smaller ball, with the
radius of that ball.  For the Pontryagin number, whose definition fills the framing inside the
radius, the passage goes from the smaller radius to the larger one.

## Main results

* `Manifold.IsStandardAtInfinity.of_eqOn`.
* `Manifold.IsPropagator.of_eqOn`.
* `Manifold.IsAsymptoticFramingNumber.of_eqOn`.
-/

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- A boundary value is one on a smaller domain for a map that agrees with the given one near
the points of positive depth of that domain. -/
theorem HasBoundaryValue.of_eventuallyEq {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {k : ℕ}
    {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ} {Q Q' : P → M × M}
    {dom dom' : Set P} {depth : Fin k → P →L[ℝ] ℝ} {G : P → EuclideanSpace ℝ (Fin 3)}
    (h : HasBoundaryValue η Q dom depth G) (hsub : dom' ⊆ dom)
    (hQ : ∀ q ∈ dom', (∀ i, 0 < depth i q) → Q' =ᶠ[𝓝 q] Q) :
    HasBoundaryValue η Q' dom' depth G := by
  obtain ⟨F, hF, hin, hbd⟩ := h
  refine ⟨F, hF.mono hsub, fun q hq hpos => ?_, fun i q hq => hbd i q (hsub hq)⟩
  rw [hin q (hsub hq) hpos, (hQ q hq hpos).mfderiv_eq]
  exact (congrArg (fun p => (η p).compContinuousLinearMap
    (mfderiv 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q q)) (hQ q hq hpos).self_of_nhds).symm

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  {e e' : EuclideanSpace ℝ (Fin 3) → M} {r r' : ℝ}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- Parametrisations that agree on a ball agree near the points whose parameters lie in it. -/
theorem comp_eventuallyEq_of_eqOn_ball {P : Type*} [TopologicalSpace P]
    (h : EqOn e' e (ball 0 r')) {u : P → EuclideanSpace ℝ (Fin 3)} (hu : Continuous u) {q : P}
    (hq : ‖u q‖ < r') : e' ∘ u =ᶠ[𝓝 q] e ∘ u := by
  filter_upwards [hu.continuousAt.preimage_mem_nhds
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hq))] with p hp
  exact h hp

/-- **A framing standard at infinity sees the germ of the parametrisation only.** -/
theorem IsStandardAtInfinity.of_eqOn (h : IsStandardAtInfinity o e r τ)
    (he' : IsEndParametrisation o e') (hr' : 0 < r') (hle : r' ≤ r)
    (heq : EqOn e' e (ball 0 r')) : IsStandardAtInfinity o e' r' τ := by
  obtain ⟨-, -, hr1, hfr, hpos, hstd⟩ := h
  have h0 : e' 0 = e 0 := heq (mem_ball_self hr')
  refine ⟨he', hr', hle.trans hr1, by rwa [h0], fun p hp => hpos p (by rwa [← h0]),
    fun w hw hwr v => ?_⟩
  have hm : w ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r' := mem_ball_zero_iff.2 hwr
  have hev : e' =ᶠ[𝓝 w] e :=
    eventually_of_mem (isOpen_ball.mem_nhds hm) fun y hy => heq hy
  rw [hev.mfderiv_eq, heq hm]
  exact hstd w hw (hwr.trans_le hle) v

/-- **A propagator sees the germ of the parametrisation only.** -/
theorem IsPropagator.of_eqOn
    {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
    (h : IsPropagator o e r τ η) (he' : IsEndParametrisation o e') (hr' : 0 < r') (hle : r' ≤ r)
    (heq : EqOn e' e (ball 0 r')) : IsPropagator o e' r' τ η := by
  obtain ⟨hstd, hsm, hcl, hanti, hloc, hinf, hfast⟩ := h
  have h0 : e' 0 = e 0 := heq (mem_ball_self hr')
  refine ⟨hstd.of_eqOn he' hr' hle heq, by rwa [h0], by rwa [h0], by rwa [h0],
    fun x₀ => ⟨?_, ?_⟩, ?_, ?_⟩
  · have := (hloc x₀).1
    unfold HasDiagonalValue at this ⊢
    rwa [h0]
  · refine (hloc x₀).2.of_eventuallyEq ?_ ?_
    · rintro q ⟨h1, h2, h3, h4, h5, h6⟩
      rw [heq (mem_ball_zero_iff.2 h3)] at h6
      exact ⟨h1, h2, h3.trans_le hle, h4, h0 ▸ h5, h6⟩
    · rintro q ⟨-, -, h3, -⟩ -
      filter_upwards [comp_eventuallyEq_of_eqOn_ball heq
        (u := fun q : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => q.1 • q.2.1)
        (continuous_fst.smul (continuous_fst.comp continuous_snd)) h3] with p hp
      exact Prod.ext hp rfl
  · refine hinf.of_eventuallyEq ?_ ?_
    · rintro q ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨h1, h2, h3, h4, h5, h6.trans_le hle, h7.trans_le hle⟩
    · rintro q ⟨-, -, -, -, -, h6, h7⟩ -
      filter_upwards [comp_eventuallyEq_of_eqOn_ball heq
          (u := fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
            q.1 • q.2.2.1) (by fun_prop) h6,
        comp_eventuallyEq_of_eqOn_ball heq
          (u := fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
            q.1 • (q.2.2.1 + q.2.1 • q.2.2.2)) (by fun_prop) h7] with p hp hp'
      exact Prod.ext hp hp'
  · refine hfast.of_eventuallyEq ?_ ?_
    · rintro q ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨h1, h2, h3, h4, h5, h6.trans_le hle, h7.trans_le hle⟩
    · rintro q ⟨-, -, -, -, -, h6, h7⟩ -
      filter_upwards [comp_eventuallyEq_of_eqOn_ball heq
          (u := fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
            (q.1 * q.2.1) • q.2.2.1) (by fun_prop) h6,
        comp_eventuallyEq_of_eqOn_ball heq
          (u := fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
            q.1 • q.2.2.2) (by fun_prop) h7] with p hp hp'
      exact Prod.ext hp hp'

omit [IsManifold (𝓡 3) ∞ M] in
/-- A filled framing sees the parametrisation only near the closed ball that it fills. -/
theorem IsFilledFraming.of_eqOn {ρ : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {τ' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hf : IsFilledFraming e ρ h τ τ') (hρ : ρ < r') (heq : EqOn e' e (ball 0 r')) :
    IsFilledFraming e' ρ h τ τ' := by
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin 3)) ρ ⊆ ball 0 r' :=
    closedBall_subset_ball hρ
  refine ⟨fun x hx => hf.1 x (by rwa [← image_congr fun w hw => heq (hsub hw)]),
    fun w hw v => ?_⟩
  have hev : e' =ᶠ[𝓝 w] e :=
    eventually_of_mem (isOpen_ball.mem_nhds (hsub hw)) fun y hy => heq hy
  rw [hev.mfderiv_eq, heq (hsub hw)]
  exact hf.2 w hw v

/-- **The Pontryagin number at a small radius is one at a larger radius**, for parametrisations
that agree on the small ball. -/
theorem IsAsymptoticFramingNumber.of_eqOn [T2Space M] {p : ℝ}
    (h : IsAsymptoticFramingNumber o e' r' τ p) (hstd : IsStandardAtInfinity o e r τ)
    (hle : r' ≤ r) (heq : EqOn e' e (ball 0 r')) : IsAsymptoticFramingNumber o e r τ p := by
  obtain ⟨-, ρ, h', e₀, φ₀, τ₀, τ₀', τ', q, q₀, hρ, hρr, h1, h2, h3, h4, h5, h6, hfill, hrest⟩ :=
    h
  exact ⟨hstd, ρ, h', e₀, φ₀, τ₀, τ₀', τ', q, q₀, hρ, hρr.trans_le hle, h1, h2, h3, h4, h5, h6,
    hfill.of_eqOn hρr heq.symm, hrest⟩

/-- When the Pontryagin number exists and is unique for the framings standard at infinity, it
sees the germ of the parametrisation only. -/
theorem IsAsymptoticFramingNumber.iff_of_eqOn [T2Space M] {p : ℝ}
    (huniq : ∀ e r τ, IsStandardAtInfinity o e r τ →
      ∃! p, IsAsymptoticFramingNumber o e r τ p)
    (hstd : IsStandardAtInfinity o e r τ) (he' : IsEndParametrisation o e') (hr' : 0 < r')
    (hle : r' ≤ r) (heq : EqOn e' e (ball 0 r')) :
    IsAsymptoticFramingNumber o e' r' τ p ↔ IsAsymptoticFramingNumber o e r τ p := by
  refine ⟨fun h => h.of_eqOn hstd hle heq, fun h => ?_⟩
  obtain ⟨p', hp', -⟩ := huniq e' r' τ (hstd.of_eqOn he' hr' hle heq)
  rwa [(huniq e r τ hstd).unique h (hp'.of_eqOn hstd hle heq)]

end Manifold
