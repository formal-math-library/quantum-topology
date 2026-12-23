/-
Every rational homology sphere has exactly one corrected series.
-/
import Canon.Lemmas.Manifold.Propagator.Existence
import Canon.Manifold3.KKTInvariant.Proofs.SphereSeries

/-!
# The choices do not matter

Every rational homology sphere has exactly one value of the configuration space invariant, which is
the corrected series of every choice.

## Main results

* `Manifold3.KKT.existsUnique_isKKTValue`
* `Manifold3.IsKKTValue.eq_correctedSeries`
-/

open scoped Manifold

noncomputable section

namespace Manifold3

/-- **A rational homology sphere has exactly one value.** -/
theorem KKT.existsUnique_isKKTValue {M : BordismB.ClosedOrientedManifold 3}
    (hM : IsRationalHomologySphere (𝓡 3) M.carrier) : ∃! z, IsKKTValue framingAnomaly M z :=
  existsUnique_value_of (isFramingAnomaly_iff.2 rfl) hM (exists_standardFraming M hM)
    (fun _ _ _ h => h.exists_isPropagator hM) (fun _ _ _ h => existsUnique_number M h)
    (hasVariation_framingAnomaly hM)

/-- A value is the corrected series of every choice. -/
theorem IsKKTValue.eq_correctedSeries {δ : Jacobi.Space.Completed ℝ}
    {M : BordismB.ClosedOrientedManifold 3} {z : Jacobi.Space.Completed ℝ} (hz : IsKKTValue δ M z)
    {e : EuclideanSpace ℝ (Fin 3) → M.carrier} {r : ℝ}
    {τ : (x : M.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x}
    {η : (q : M.carrier × M.carrier) → TangentSpace ((𝓡 3).prod (𝓡 3)) q [⋀^Fin 2]→L[ℝ] ℝ}
    {p : ℝ} {Z : Jacobi.Space.Completed ℝ} (hη : Manifold.IsPropagator M.orientation e r τ η)
    (hp : Manifold.IsAsymptoticFramingNumber M.orientation e r τ p)
    (hZ : Jacobi.Space.IsConfigurationSeries M.orientation η Z) : z = correctedSeries δ p Z := by
  obtain rfl := isFramingAnomaly_iff.1 hz.2.1
  exact KKT.eq_correctedSeries_of hz (KKT.hasVariation_framingAnomaly hz.1)
    (fun _ _ _ h => KKT.existsUnique_number M h) hη hp hZ

end Manifold3

end
