/-
The series of configuration space integrals on the three-sphere.
-/
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.HeegaardFloer.SphereRationalHomology
import Canon.Lemmas.Jacobi.SphereGaussIntegral
import Canon.Lemmas.Manifold3.KKT.Proofs.Invariance
import Canon.Lemmas.Manifold3.KKT.Reduction
import Canon.Lemmas.Manifold3.KKT.Stokes.DirectionVariation
import Canon.Manifold3.KKTInvariant.Witnesses.TurnedFraming
import Canon.RozanskyWitten.Proofs.FramingDefect.Framings.Translations

/-!
# The three-sphere determines the framing anomaly

On a rational homology sphere the logarithm of the series of configuration space integrals moves
with the Pontryagin number `p` of the framing, by `p/4` times the series of the faces of total
collision.  The translations of three-space have number zero and their propagator, Gauss's form, has
the series one.  So on the three-sphere the logarithm is that multiple, and the series of the faces
of total collision is what a framing of number four gives.  There is one, the translations turned in
a ball.

## Main results

* `Manifold3.KKT.hasVariation_framingAnomaly`
* `Manifold3.KKT.log_series_of_diffeomorphic`
* `Manifold3.isFramingAnomaly_iff`
-/

open Jacobi Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

namespace KKT

open ConjectureProofs.RWKKT ConjectureProofs.RWKKT.Propagators
  ConjectureProofs.FramingDefect

/-- On a rational homology sphere the logarithm of the series moves with the Pontryagin number of
the framing and does not see the propagator. -/
theorem hasVariation_framingAnomaly {M : BordismB.ClosedOrientedManifold 3}
    (hM : IsRationalHomologySphere (𝓡 3) M.carrier) : HasVariation framingAnomaly M :=
  hasVariation_of_halves
    (hasPropagatorIndependence_of_primitives M fun _ _ _ _ _ => exists_isPrimitive hM)
    (hasFramingVariation_framingAnomaly M)

section Model

attribute [local instance] PropagatorWitnesses.chartedSpace PropagatorWitnesses.isManifold

/-- Gauss's form has the series one: no graph but the empty one has an integral. -/
theorem isConfigurationSeries_sphereForm :
    Space.IsConfigurationSeries PropagatorWitnesses.orientation PropagatorSanity.sphereForm 1 := by
  have hη := PropagatorSanity.sphereForm_isPropagator
  obtain ⟨Z, hZ, -⟩ := PropagatorSeries.existsUnique_isConfigurationSeries hη
  convert hZ
  refine (GradedCompletion.ext fun d => ?_).symm
  rcases d.eq_zero_or_pos with rfl | hd
  · rw [component_zero_series hZ, GradedCompletion.component_zero_one]
  obtain ⟨I, hI, hsum⟩ := hZ d
  rw [hsum, GradedCompletion.component_one, if_neg hd.ne', finsum_mem_congr rfl fun D hD => ?_,
    finsum_mem_zero, smul_zero]
  rw [(PropagatorSeries.existsUnique_isIntegralOverConfigurations _ hη hD).unique (hI D hD).2.2
    (D.isConfigurationIntegral_sphereForm hD ⟨0, by omega⟩).2.2, zero_smul]

/-- The translations of the round sphere have a propagator with the series one. -/
theorem isConfigurationSeries_roundPropagator :
    Space.IsConfigurationSeries (sphereOrientation 3) roundPropagator 1 :=
  (hasTransport ⟨PropagatorSanity.S, PropagatorWitnesses.orientation⟩ (.sphere 3) sphereModel
    preserves_sphereModel).2 _ _ isConfigurationSeries_sphereForm

end Model

/-- The three-sphere is a rational homology sphere. -/
theorem isRationalHomologySphere_sphere :
    IsRationalHomologySphere (𝓡 3) (BordismB.ClosedOrientedManifold.sphere 3).carrier :=
  FloerAnalysis.isRationalHomologySphere_of_homeomorph_sphere (Homeomorph.refl _)

/-- **The logarithm of the series on the three-sphere** is `p/4` times the series of the faces of
total collision, for every framing and propagator. -/
theorem log_series_of_diffeomorphic {M : BordismB.ClosedOrientedManifold 3}
    (hM : M.orientation.Diffeomorphic (sphereOrientation 3))
    {e : EuclideanSpace ℝ (Fin 3) → M.carrier} {r : ℝ}
    {τ : (x : M.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x}
    {η : (q : M.carrier × M.carrier) → TangentSpace ((𝓡 3).prod (𝓡 3)) q [⋀^Fin 2]→L[ℝ] ℝ}
    {p : ℝ} {Z : Space.Completed ℝ} (hη : IsPropagator M.orientation e r τ η)
    (hp : IsAsymptoticFramingNumber M.orientation e r τ p)
    (hZ : Space.IsConfigurationSeries M.orientation η Z) :
    GradedCompletion.log Z = (p / 4) • framingAnomaly := by
  have := isRationalHomologySphere_sphere.2.2.2.2.1
  have h := congrArg GradedCompletion.log (correctedSeries_eq_of_choices
    (N := .sphere 3) (hasVariation_framingAnomaly isRationalHomologySphere_sphere)
    (hasTransport _ _) (hasTransport _ _) (fun _ _ _ => existsUnique_number _) hM hη hp hZ
    isPropagator_roundPropagator isAsymptoticFramingNumber_roundFraming
    isConfigurationSeries_roundPropagator)
  rwa [log_correctedSeries component_zero_framingAnomaly,
    log_correctedSeries component_zero_framingAnomaly, GradedCompletion.log_one, zero_div,
    zero_smul, sub_zero, sub_eq_zero] at h

end KKT

open KKT ConjectureProofs.RWKKT.Propagators ConjectureProofs.FramingDefect in
/-- **There is exactly one framing anomaly**, the series of the faces of total collision. -/
theorem isFramingAnomaly_iff {δ : Space.Completed ℝ} :
    IsFramingAnomaly δ ↔ δ = KKT.framingAnomaly := by
  constructor
  · rintro ⟨M, hM, e, r, τ, η, Z, hη, hp, hZ, rfl⟩
    rw [log_series_of_diffeomorphic hM hη hp hZ, div_self four_ne_zero, one_smul]
  · rintro rfl
    have hη := isPropagator_roundPropagator
    obtain ⟨τ, η, Z, hη', hZ, hlog, hnum⟩ := KKTInvariantWitnesses.exists_turned
      (M := .sphere 3) hη isConfigurationSeries_roundPropagator
    have h0 := (IsAsymptoticFramingNumber.iff_of_eqOn
      (fun _ _ _ => existsUnique_number (.sphere 3)) hη.1 hη.1.1 one_half_pos one_half_lt_one.le
      fun _ _ => rfl).2 isAsymptoticFramingNumber_roundFraming
    refine ⟨.sphere 3, diffeomorphic_refl _, _, _, τ, η, Z, hη', zero_add (4 : ℝ) ▸ hnum 0 h0, hZ,
      ?_⟩
    rw [hlog, GradedCompletion.log_one, zero_add]

end Manifold3

end
