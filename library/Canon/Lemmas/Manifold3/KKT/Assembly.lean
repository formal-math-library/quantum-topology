/-
Assembly of the invariance of the corrected series.
-/
import Canon.Lemmas.Jacobi.Vacuum.LogConnected
import Canon.Lemmas.Manifold3.KKT.EndGerm
import Canon.Lemmas.Manifold3.KKT.EndParametrisation
import Canon.Lemmas.Manifold3.KKT.Transport.Propagator
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Canon.Manifold.OrientedDiffeomorphic
import Canon.Manifold3.KKTInvariant

/-!
# Assembly of the invariance of the corrected series

The corrected series is determined by its logarithm, `log Z - (p/4) δ`.  So if for one manifold
and one parametrisation at infinity a change of the framing and of the propagator changes `log Z`
by the change of `p/4` times `δ`, the corrected series takes one value for all choices of framing
and propagator.  A change of the parametrisation or of the manifold is undone by a
diffeomorphism.

## Main results

* `Manifold3.IsFramingAnomaly.component_zero`: the framing anomaly has no term of degree zero.
* `Manifold3.KKT.log_correctedSeries`: the logarithm of the corrected series.
* `Manifold3.KKT.correctedSeries_eq_mul`: the corrected series as a product.
* `Manifold3.KKT.correctedSeries_eq_of_log`: equal logarithms give equal corrected series.
* `Manifold3.KKT.isKKTValue_unique_of`: one value, given the variation of `log Z`.
* `Manifold3.KKT.hasVariation_of`: the variation from its two halves.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

/-- The framing anomaly has no term of degree zero. -/
theorem Manifold3.IsFramingAnomaly.component_zero {δ : Jacobi.Space.Completed ℝ}
    (h : IsFramingAnomaly δ) : GradedCompletion.component (Jacobi.Space.degreePart ℝ) 0 δ = 0 := by
  obtain ⟨-, -, -, -, -, -, Z, -, -, -, rfl⟩ := h
  exact GradedCompletion.component_zero_log Z

namespace Manifold3.KKT

open Manifold

/-- The logarithm of the corrected series. -/
theorem log_correctedSeries {δ : Jacobi.Space.Completed ℝ}
    (hδ : GradedCompletion.component (Jacobi.Space.degreePart ℝ) 0 δ = 0) (p : ℝ)
    (Z : Jacobi.Space.Completed ℝ) :
    GradedCompletion.log (correctedSeries δ p Z) = GradedCompletion.log Z - (p / 4) • δ :=
  GradedCompletion.log_exp (by
    rw [map_sub, map_smul, GradedCompletion.component_zero_log, hδ, smul_zero, sub_zero])

/-- The corrected series as a product. -/
theorem correctedSeries_eq_mul {δ Z : Jacobi.Space.Completed ℝ} (p : ℝ)
    (hδ : GradedCompletion.component (Jacobi.Space.degreePart ℝ) 0 δ = 0)
    (hZ : GradedCompletion.component (Jacobi.Space.degreePart ℝ) 0 Z = 1) :
    correctedSeries δ p Z = GradedCompletion.exp (-(p / 4) • δ) * Z := by
  rw [correctedSeries, sub_eq_neg_add, ← neg_smul, GradedCompletion.exp_add
    (by rw [map_smul, hδ, smul_zero]) (GradedCompletion.component_zero_log _) (Commute.all _ _),
    GradedCompletion.exp_log hZ]

/-- Two series whose logarithms differ by the change of `p/4` times `δ` have one corrected
series. -/
theorem correctedSeries_eq_of_log {δ Z Z' : Jacobi.Space.Completed ℝ} {p p' : ℝ}
    (h : GradedCompletion.log Z' = ((p' - p) / 4) • δ + GradedCompletion.log Z) :
    correctedSeries δ p Z = correctedSeries δ p' Z' := by
  rw [correctedSeries, correctedSeries, h]
  congr 1
  module

/-- A configuration series has degree zero term one. -/
theorem component_zero_series {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    {o : Orientation (𝓡 3) M}
    {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
    {Z : Jacobi.Space.Completed ℝ} (hZ : Jacobi.Space.IsConfigurationSeries o η Z) :
    GradedCompletion.component (Jacobi.Space.degreePart ℝ) 0 Z = 1 :=
  Jacobi.Vacuum.component_series_zero hZ

/-- The variation hypothesis: for one parametrisation at infinity, changing the framing and the
propagator changes `log Z` by the change of `p/4` times `δ`. -/
def HasVariation (δ : Jacobi.Space.Completed ℝ) (M : BordismB.ClosedOrientedManifold 3) : Prop :=
  ∀ (e : EuclideanSpace ℝ (Fin 3) → M.carrier) (r : ℝ)
    (τ τ' : (x : M.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x)
    (η η' : (q : M.carrier × M.carrier) →
      TangentSpace ((𝓡 3).prod (𝓡 3)) q [⋀^Fin 2]→L[ℝ] ℝ)
    (p p' : ℝ) (Z Z' : Jacobi.Space.Completed ℝ),
    IsPropagator M.orientation e r τ η → IsPropagator M.orientation e r τ' η' →
    IsAsymptoticFramingNumber M.orientation e r τ p →
    IsAsymptoticFramingNumber M.orientation e r τ' p' →
    Jacobi.Space.IsConfigurationSeries M.orientation η Z →
    Jacobi.Space.IsConfigurationSeries M.orientation η' Z' →
    GradedCompletion.log Z' = ((p' - p) / 4) • δ + GradedCompletion.log Z

/-- The transport hypotheses: the Pontryagin number and the series go along orientation
preserving diffeomorphisms. -/
def HasTransport (M N : BordismB.ClosedOrientedManifold 3) : Prop :=
  ∀ Φ : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N.carrier, M.orientation.Preserves N.orientation Φ →
    (∀ e r τ p, IsAsymptoticFramingNumber M.orientation e r τ p →
      IsAsymptoticFramingNumber N.orientation (Φ ∘ e) r (mapFraming Φ (by simp) τ) p) ∧
    ∀ η Z, Jacobi.Space.IsConfigurationSeries M.orientation η Z →
      Jacobi.Space.IsConfigurationSeries N.orientation (formImage Φ η) Z

/-- A value on `M` is a value on an oriented diffeomorphic manifold, read at any parametrisation
at infinity of it that has, up to the diffeomorphism, the germ of the first. -/
theorem exists_value_at {M N : BordismB.ClosedOrientedManifold 3}
    (htr : HasTransport M N)
    (huniq : ∀ e r τ, IsStandardAtInfinity N.orientation e r τ →
      ∃! p, IsAsymptoticFramingNumber N.orientation e r τ p)
    (Φ : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N.carrier) (hΦ : M.orientation.Preserves N.orientation Φ)
    {e : EuclideanSpace ℝ (Fin 3) → M.carrier} {r : ℝ}
    {τ : (x : M.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x}
    {η : (q : M.carrier × M.carrier) →
      TangentSpace ((𝓡 3).prod (𝓡 3)) q [⋀^Fin 2]→L[ℝ] ℝ}
    {p : ℝ} {Z : Jacobi.Space.Completed ℝ}
    (hη : IsPropagator M.orientation e r τ η)
    (hp : IsAsymptoticFramingNumber M.orientation e r τ p)
    (hZ : Jacobi.Space.IsConfigurationSeries M.orientation η Z)
    {e' : EuclideanSpace ℝ (Fin 3) → N.carrier} (he' : IsEndParametrisation N.orientation e')
    (hev : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), Φ (e w) = e' w) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r', 0 < r' → r' ≤ ρ → ∃ τ' η',
      IsPropagator N.orientation e' r' τ' η' ∧
      IsAsymptoticFramingNumber N.orientation e' r' τ' p ∧
      Jacobi.Space.IsConfigurationSeries N.orientation η' Z := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hη' := hη.image Φ hΦ
  refine ⟨min ρ r, lt_min hρ hη.1.2.1, fun r' hr' hle =>
    ⟨mapFraming Φ (by simp) τ, formImage Φ η, ?_, ?_, (htr Φ hΦ).2 η Z hZ⟩⟩
  · exact hη'.of_eqOn he' hr' (hle.trans (min_le_right _ _))
      fun w hw => (hball w (ball_subset_ball (hle.trans (min_le_left _ _)) hw)).symm
  · refine (IsAsymptoticFramingNumber.iff_of_eqOn huniq hη'.1 he' hr'
      (hle.trans (min_le_right _ _))
      fun w hw => (hball w (ball_subset_ball (hle.trans (min_le_left _ _)) hw)).symm).2 ?_
    exact (htr Φ hΦ).1 e r τ p hp

/-- Two choices on oriented diffeomorphic manifolds have one corrected series, given the variation
and the transport. -/
theorem correctedSeries_eq_of_choices {δ : Jacobi.Space.Completed ℝ}
    {M N : BordismB.ClosedOrientedManifold 3} [ConnectedSpace N.carrier]
    (hvar : HasVariation δ N) (htrM : HasTransport M N) (htrN : HasTransport N N)
    (huniq : ∀ e r τ, IsStandardAtInfinity N.orientation e r τ →
      ∃! p, IsAsymptoticFramingNumber N.orientation e r τ p)
    (hMN : M.orientation.Diffeomorphic N.orientation)
    {e : EuclideanSpace ℝ (Fin 3) → M.carrier} {r : ℝ}
    {τ : (x : M.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x}
    {η : (q : M.carrier × M.carrier) →
      TangentSpace ((𝓡 3).prod (𝓡 3)) q [⋀^Fin 2]→L[ℝ] ℝ}
    {p : ℝ} {Z : Jacobi.Space.Completed ℝ} (hη : IsPropagator M.orientation e r τ η)
    (hp : IsAsymptoticFramingNumber M.orientation e r τ p)
    (hZ : Jacobi.Space.IsConfigurationSeries M.orientation η Z)
    {e' : EuclideanSpace ℝ (Fin 3) → N.carrier} {r' : ℝ}
    {τ' : (x : N.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x}
    {η' : (q : N.carrier × N.carrier) →
      TangentSpace ((𝓡 3).prod (𝓡 3)) q [⋀^Fin 2]→L[ℝ] ℝ}
    {p' : ℝ} {Z' : Jacobi.Space.Completed ℝ} (hη' : IsPropagator N.orientation e' r' τ' η')
    (hp' : IsAsymptoticFramingNumber N.orientation e' r' τ' p')
    (hZ' : Jacobi.Space.IsConfigurationSeries N.orientation η' Z') :
    correctedSeries δ p Z = correctedSeries δ p' Z' := by
  obtain ⟨Φ, hΦ⟩ := hMN
  -- the parametrisation of `M` carried to `N`, and moved there to that of `N`
  have he1 : IsEndParametrisation N.orientation (Φ ∘ e) := hη.1.1.image Φ hΦ
  obtain ⟨ρ₁, hρ₁, h₁⟩ := exists_value_at htrM huniq Φ hΦ hη hp hZ he1
    (Eventually.of_forall fun w => rfl)
  obtain ⟨τ₁, η₁, hη₁, hp₁, hZ₁⟩ := h₁ ρ₁ hρ₁ le_rfl
  obtain ⟨f, hf, hev⟩ := exists_diffeomorph_eventuallyEq_endParametrisation he1 hη'.1.1
  obtain ⟨ρ₂, hρ₂, h₂⟩ := exists_value_at htrN huniq f hf hη₁ hp₁ hZ₁ hη'.1.1 hev
  set s := min ρ₂ r' with hs
  have hs0 : 0 < s := lt_min hρ₂ hη'.1.2.1
  obtain ⟨τ₂, η₂, hη₂, hp₂, hZ₂⟩ := h₂ s hs0 (min_le_left _ _)
  have hη'' : IsPropagator N.orientation e' s τ' η' :=
    hη'.of_eqOn hη'.1.1 hs0 (min_le_right _ _) fun w _ => rfl
  have hp'' : IsAsymptoticFramingNumber N.orientation e' s τ' p' :=
    (IsAsymptoticFramingNumber.iff_of_eqOn huniq hη'.1 hη'.1.1 hs0 (min_le_right _ _)
      fun w _ => rfl).2 hp'
  exact correctedSeries_eq_of_log
    (hvar e' s τ₂ τ' η₂ η' p p' Z Z' hη₂ hη'' hp₂ hp'' hZ₂ hZ')

/-- An oriented manifold is diffeomorphic to itself. -/
theorem diffeomorphic_refl (M : BordismB.ClosedOrientedManifold 3) :
    M.orientation.Diffeomorphic M.orientation :=
  ⟨Diffeomorph.refl (𝓡 3) M.carrier ∞, Orientation.preserves_diffeomorph_refl _⟩

/-- **One value**, given the variation and the transport. -/
theorem isKKTValue_unique_of {δ : Jacobi.Space.Completed ℝ}
    {M N : BordismB.ClosedOrientedManifold 3} [ConnectedSpace N.carrier]
    (hvar : HasVariation δ N) (htrM : HasTransport M N) (htrN : HasTransport N N)
    (huniq : ∀ e r τ, IsStandardAtInfinity N.orientation e r τ →
      ∃! p, IsAsymptoticFramingNumber N.orientation e r τ p)
    (hMN : M.orientation.Diffeomorphic N.orientation)
    {z z' : Jacobi.Space.Completed ℝ} (hz : IsKKTValue δ M z) (hz' : IsKKTValue δ N z') :
    z = z' := by
  obtain ⟨-, -, e, r, τ, η, p, Z, hη, hp, hZ, rfl⟩ := hz
  obtain ⟨-, -, e', r', τ', η', p', Z', hη', hp', hZ', rfl⟩ := hz'
  exact correctedSeries_eq_of_choices hvar htrM htrN huniq hMN hη hp hZ hη' hp' hZ'

/-- The variation follows from its two halves: for one framing the series does not depend on the
propagator, and for two framings some propagator of the second gives the change of `p/4` times
`δ`, degree by degree. -/
theorem hasVariation_of {δ : Jacobi.Space.Completed ℝ} {M : BordismB.ClosedOrientedManifold 3}
    (hseries : ∀ e r τ η, IsPropagator M.orientation e r τ η →
      ∃ Z, Jacobi.Space.IsConfigurationSeries M.orientation η Z)
    (hsame : ∀ e r τ η η' Z Z', IsPropagator M.orientation e r τ η →
      IsPropagator M.orientation e r τ η' → Jacobi.Space.IsConfigurationSeries M.orientation η Z →
      Jacobi.Space.IsConfigurationSeries M.orientation η' Z' → ∀ d,
        GradedCompletion.component (Jacobi.Space.degreePart ℝ) d (GradedCompletion.log Z') =
          GradedCompletion.component (Jacobi.Space.degreePart ℝ) d (GradedCompletion.log Z))
    (hframe : ∀ e r τ τ' η p p', IsPropagator M.orientation e r τ η →
      IsStandardAtInfinity M.orientation e r τ' →
      IsAsymptoticFramingNumber M.orientation e r τ p →
      IsAsymptoticFramingNumber M.orientation e r τ' p' →
      ∃ η', IsPropagator M.orientation e r τ' η' ∧ ∀ Z Z',
        Jacobi.Space.IsConfigurationSeries M.orientation η Z →
        Jacobi.Space.IsConfigurationSeries M.orientation η' Z' → ∀ d,
          GradedCompletion.component (Jacobi.Space.degreePart ℝ) d (GradedCompletion.log Z') -
              GradedCompletion.component (Jacobi.Space.degreePart ℝ) d (GradedCompletion.log Z) =
            ((p' - p) / 4) • GradedCompletion.component (Jacobi.Space.degreePart ℝ) d δ) :
    HasVariation δ M := by
  intro e r τ τ' η η' p p' Z Z' hη hη' hp hp' hZ hZ'
  obtain ⟨η₁, hη₁, h₁⟩ := hframe e r τ τ' η p p' hη hη'.1 hp hp'
  obtain ⟨Z₁, hZ₁⟩ := hseries e r τ' η₁ hη₁
  refine GradedCompletion.ext fun d => ?_
  rw [map_add, map_smul, ← h₁ Z Z₁ hZ hZ₁ d, sub_add_cancel,
    hsame e r τ' η₁ η' Z₁ Z' hη₁ hη' hZ₁ hZ' d]

end Manifold3.KKT

end
