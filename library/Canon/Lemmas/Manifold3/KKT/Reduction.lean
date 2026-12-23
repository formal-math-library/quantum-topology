/-
The invariance of the corrected series, reduced to propagators and their variation.
-/
import Canon.Lemmas.Jacobi.PropagatorSeries
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold3.KKT.Assembly
import Canon.Lemmas.Manifold3.KKT.Transport.Value
import Canon.Manifold3.RationalHomologySphere

/-!
# The invariance reduced to propagators and their variation

On a rational homology sphere every propagator has one series
of configuration space integrals and all ingredients go along diffeomorphisms.  So the invariance
of the corrected series follows from the existence of
framings standard at infinity and propagators, the existence and uniqueness of
the Pontryagin number, and the variation of the logarithm of the series in its two halves.

## Main results

* `Manifold3.KKT.invariance_of`: the reduction.
* `Manifold3.KKT.existsUnique_value_of`: the one value of each manifold.
* `Manifold3.KKT.eq_correctedSeries_of`: the value is the corrected series of every choice.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.KKT

open Manifold

/-- For one framing the series does not depend on the propagator. -/
def HasPropagatorIndependence (M : BordismB.ClosedOrientedManifold 3) : Prop :=
  ∀ e r τ η η' Z Z', IsPropagator M.orientation e r τ η → IsPropagator M.orientation e r τ η' →
    Jacobi.Space.IsConfigurationSeries M.orientation η Z →
    Jacobi.Space.IsConfigurationSeries M.orientation η' Z' → ∀ d,
      GradedCompletion.component (Jacobi.Space.degreePart ℝ) d (GradedCompletion.log Z') =
        GradedCompletion.component (Jacobi.Space.degreePart ℝ) d (GradedCompletion.log Z)

/-- For a second framing some propagator changes the logarithm of the series by the change of
`p/4` times `δ`. -/
def HasFramingVariation (δ : Jacobi.Space.Completed ℝ) (M : BordismB.ClosedOrientedManifold 3) :
    Prop :=
  ∀ e r τ τ' η p p', IsPropagator M.orientation e r τ η →
    IsStandardAtInfinity M.orientation e r τ' →
    IsAsymptoticFramingNumber M.orientation e r τ p →
    IsAsymptoticFramingNumber M.orientation e r τ' p' →
    ∃ η', IsPropagator M.orientation e r τ' η' ∧ ∀ Z Z',
      Jacobi.Space.IsConfigurationSeries M.orientation η Z →
      Jacobi.Space.IsConfigurationSeries M.orientation η' Z' → ∀ d,
        GradedCompletion.component (Jacobi.Space.degreePart ℝ) d (GradedCompletion.log Z') -
            GradedCompletion.component (Jacobi.Space.degreePart ℝ) d (GradedCompletion.log Z) =
          ((p' - p) / 4) • GradedCompletion.component (Jacobi.Space.degreePart ℝ) d δ

/-- The two halves give the variation. -/
theorem hasVariation_of_halves {δ : Jacobi.Space.Completed ℝ}
    {M : BordismB.ClosedOrientedManifold 3} (hsame : HasPropagatorIndependence M)
    (hframe : HasFramingVariation δ M) : HasVariation δ M :=
  hasVariation_of
    (fun _ _ _ _ hη => (Jacobi.PropagatorSeries.existsUnique_isConfigurationSeries hη).exists)
    hsame hframe

/-- **The invariance**, given framings, propagators, Pontryagin numbers and the variation. -/
theorem invariance_of {δ : Jacobi.Space.Completed ℝ}
    (hfr : ∀ M : BordismB.ClosedOrientedManifold 3, IsRationalHomologySphere (𝓡 3) M.carrier →
      ∃ e r τ, IsStandardAtInfinity M.orientation e r τ)
    (hprop : ∀ M : BordismB.ClosedOrientedManifold 3, IsRationalHomologySphere (𝓡 3) M.carrier →
      ∀ e r τ, IsStandardAtInfinity M.orientation e r τ →
        ∃ η, IsPropagator M.orientation e r τ η)
    (hnum : ∀ M : BordismB.ClosedOrientedManifold 3, IsRationalHomologySphere (𝓡 3) M.carrier →
      ∀ e r τ, IsStandardAtInfinity M.orientation e r τ →
        ∃! p, IsAsymptoticFramingNumber M.orientation e r τ p)
    (hsame : ∀ M : BordismB.ClosedOrientedManifold 3, IsRationalHomologySphere (𝓡 3) M.carrier →
      HasPropagatorIndependence M)
    (hframe : ∀ M : BordismB.ClosedOrientedManifold 3, IsRationalHomologySphere (𝓡 3) M.carrier →
      HasFramingVariation δ M) :
    (∀ M : BordismB.ClosedOrientedManifold 3, IsRationalHomologySphere (𝓡 3) M.carrier →
      (∃ e r τ, IsStandardAtInfinity M.orientation e r τ) ∧
      (∀ e r τ, IsStandardAtInfinity M.orientation e r τ →
        (∃ η, IsPropagator M.orientation e r τ η) ∧
          ∃! p, IsAsymptoticFramingNumber M.orientation e r τ p) ∧
      ∀ e r τ η, IsPropagator M.orientation e r τ η →
        ∃! Z, Jacobi.Space.IsConfigurationSeries M.orientation η Z) ∧
    ∀ M N : BordismB.ClosedOrientedManifold 3,
      IsRationalHomologySphere (𝓡 3) M.carrier → IsRationalHomologySphere (𝓡 3) N.carrier →
      M.orientation.Diffeomorphic N.orientation →
      ∀ z z', IsKKTValue δ M z → IsKKTValue δ N z' → z = z' := by
  refine ⟨fun M hM => ?_, fun M N _ hN hMN z z' hz hz' => ?_⟩
  · have := hM.2.2.2.2.1
    obtain ⟨e, r, τ, hτ⟩ := hfr M hM
    exact ⟨⟨e, r, τ, hτ⟩, fun e r τ h => ⟨hprop M hM e r τ h, hnum M hM e r τ h⟩,
      fun e r τ η h => Jacobi.PropagatorSeries.existsUnique_isConfigurationSeries h⟩
  · have := hN.2.2.2.2.1
    exact isKKTValue_unique_of (hasVariation_of_halves (hsame N hN) (hframe N hN))
      (hasTransport M N) (hasTransport N N) (hnum N hN) hMN hz hz'

/-- **One value of each manifold.** -/
theorem existsUnique_value_of {δ : Jacobi.Space.Completed ℝ} (hδ : IsFramingAnomaly δ)
    {M : BordismB.ClosedOrientedManifold 3} (hM : IsRationalHomologySphere (𝓡 3) M.carrier)
    (hfr : ∃ e r τ, IsStandardAtInfinity M.orientation e r τ)
    (hprop : ∀ e r τ, IsStandardAtInfinity M.orientation e r τ →
      ∃ η, IsPropagator M.orientation e r τ η)
    (hnum : ∀ e r τ, IsStandardAtInfinity M.orientation e r τ →
      ∃! p, IsAsymptoticFramingNumber M.orientation e r τ p)
    (hvar : HasVariation δ M) : ∃! z, IsKKTValue δ M z := by
  have := hM.2.2.2.2.1
  obtain ⟨e, r, τ, hτ⟩ := hfr
  obtain ⟨η, hη⟩ := hprop e r τ hτ
  obtain ⟨p, hp, -⟩ := hnum e r τ hτ
  obtain ⟨Z, hZ, -⟩ := Jacobi.PropagatorSeries.existsUnique_isConfigurationSeries hη
  have hz : IsKKTValue δ M (correctedSeries δ p Z) :=
    ⟨hM, hδ, e, r, τ, η, p, Z, hη, hp, hZ, rfl⟩
  exact ⟨_, hz, fun z' hz' => isKKTValue_unique_of hvar (hasTransport M M) (hasTransport M M)
    hnum (diffeomorphic_refl M) hz' hz⟩

/-- A value is the corrected series of every choice. -/
theorem eq_correctedSeries_of {δ : Jacobi.Space.Completed ℝ}
    {M : BordismB.ClosedOrientedManifold 3} {z : Jacobi.Space.Completed ℝ} (hz : IsKKTValue δ M z)
    (hvar : HasVariation δ M)
    (hnum : ∀ e r τ, IsStandardAtInfinity M.orientation e r τ →
      ∃! p, IsAsymptoticFramingNumber M.orientation e r τ p)
    {e : EuclideanSpace ℝ (Fin 3) → M.carrier} {r : ℝ}
    {τ : (x : M.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x}
    {η : (q : M.carrier × M.carrier) → TangentSpace ((𝓡 3).prod (𝓡 3)) q [⋀^Fin 2]→L[ℝ] ℝ}
    {p : ℝ} {Z : Jacobi.Space.Completed ℝ} (hη : IsPropagator M.orientation e r τ η)
    (hp : IsAsymptoticFramingNumber M.orientation e r τ p)
    (hZ : Jacobi.Space.IsConfigurationSeries M.orientation η Z) : z = correctedSeries δ p Z := by
  have := hz.1.2.2.2.2.1
  exact isKKTValue_unique_of hvar (hasTransport M M) (hasTransport M M) hnum (diffeomorphic_refl M)
    hz ⟨hz.1, hz.2.1, e, r, τ, η, p, Z, hη, hp, hZ, rfl⟩

end Manifold3.KKT

end
