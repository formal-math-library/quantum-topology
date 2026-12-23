/-
The invariance of the Kontsevich–Kuperberg–Thurston invariant.
-/
import Canon.Lemmas.Manifold.Propagator.Existence
import Canon.Lemmas.Manifold3.KKT.Proofs.Invariance
import Canon.Lemmas.Manifold3.KKT.Reduction
import Canon.Lemmas.Manifold3.KKT.Stokes.DirectionVariation
import Canon.Manifold3.KKTInvariant.Proofs.Uniqueness
import Canon.Manifold3.KKTInvariant.Statements

/-!
# The invariance of the Kontsevich–Kuperberg–Thurston invariant: proof

The anomaly is a universal multiple of the sum of the connected graphs weighted by the integrals
of their face of total collision.  The logarithm of the series of configuration space integrals
does not see the propagator and moves with the Pontryagin number of the framing by this anomaly.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

/-- **Invariance of the Kontsevich–Kuperberg–Thurston invariant.** For rational homology spheres
framings standard at infinity, their propagators, one Pontryagin number and one series of
configuration space integrals exist, and for the framing anomaly the corrected series takes one
value for all choices, the same for diffeomorphic oriented manifolds.

Route: that of Kuperberg and Thurston. Their results are here: a framing standard at infinity,
`BordismB.ClosedOrientedManifold.exists_isStandardAtInfinity`; its propagator,
`Manifold.IsStandardAtInfinity.exists_isPropagator`; the series does not depend on it,
`Manifold3.KKT.hasPropagatorIndependence_of_primitives` with `Manifold3.KKT.exists_isPrimitive`,
as the principal and the hidden faces cancel,
`Manifold3.KKT.BlockMap.sum_integral_faceDensity_smul_eq_zero`, and those at infinity vanish,
`Manifold3.KKT.BlockMap.fluxDensity_eq_zero_of_none`; the Pontryagin number of a framing does not
depend on the bounding manifold, `Manifold.existsUnique_isAsymptoticFramingNumber`, by the signature
theorem, `Supplements.integral_form_eq_three_mul_signature`; a change of framing moves the
logarithm by a multiple of the change of this number,
`Manifold3.KKT.hasFramingVariation_framingAnomaly`. `Manifold3.KKT.invariance_of` and
`Manifold3.KKT.existsUnique_isKKTValue` put them together.
Departures: the propagators are differential forms, not cohomology classes of glued configuration
spaces; the integrals are taken on configurations of distinct points, with Stokes' formula for
cut-off forms in place of compactified configuration spaces; primitives of differences of
propagators are found on the square of the manifold; the anomaly comes from a family of forms that
joins two framings, not from a bundle over a bounding four-manifold. -/
theorem exists_kktAnomaly_proved :
    (∀ M : BordismB.ClosedOrientedManifold 3, IsRationalHomologySphere (𝓡 3) M.carrier →
      (∃ e r τ, Manifold.IsStandardAtInfinity M.orientation e r τ) ∧
      (∀ e r τ, Manifold.IsStandardAtInfinity M.orientation e r τ →
        (∃ η, Manifold.IsPropagator M.orientation e r τ η) ∧
          ∃! p, Manifold.IsAsymptoticFramingNumber M.orientation e r τ p) ∧
      ∀ e r τ η, Manifold.IsPropagator M.orientation e r τ η →
        ∃! Z, Jacobi.Space.IsConfigurationSeries M.orientation η Z) ∧
    ∃ δ : Jacobi.Space.Completed ℝ,
      GradedCompletion.component (Jacobi.Space.degreePart ℝ) 0 δ = 0 ∧
      (∀ M : BordismB.ClosedOrientedManifold 3, IsRationalHomologySphere (𝓡 3) M.carrier →
        ∃ z, IsKKTValue δ M z) ∧
      ∀ M N : BordismB.ClosedOrientedManifold 3,
        IsRationalHomologySphere (𝓡 3) M.carrier → IsRationalHomologySphere (𝓡 3) N.carrier →
        M.orientation.Diffeomorphic N.orientation →
        ∀ z z', IsKKTValue δ M z → IsKKTValue δ N z' → z = z' := by
  have hsame : ∀ M : BordismB.ClosedOrientedManifold 3, IsRationalHomologySphere (𝓡 3) M.carrier →
      KKT.HasPropagatorIndependence M := fun M hM =>
    KKT.hasPropagatorIndependence_of_primitives M
      fun _ _ _ _ _ h h' => KKT.exists_isPrimitive hM h h'
  obtain ⟨h₁, h₂⟩ := KKT.invariance_of
    KKT.exists_standardFraming (fun M hM e r τ h => h.exists_isPropagator hM)
    (fun M _ e r τ h => KKT.existsUnique_number M h) hsame
    fun M _ => KKT.hasFramingVariation_framingAnomaly M
  exact ⟨h₁, KKT.framingAnomaly, KKT.component_zero_framingAnomaly,
    fun M hM => (KKT.existsUnique_isKKTValue hM).exists, h₂⟩

end Manifold3

end
