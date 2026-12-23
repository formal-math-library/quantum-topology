/-
The framing anomaly and the existence of framings on rational homology spheres.
-/
import Canon.Lemmas.Manifold.StandardFraming.Proofs.Exists
import Canon.Lemmas.Manifold3.KKT.Anomaly.DataIntegral
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingVariation.Assembly
import Canon.Lemmas.Manifold3.KKT.Primitive.Existence
import Canon.Lemmas.Manifold3.KKT.Proofs.Numbers
import Canon.Lemmas.Manifold3.KKT.Stokes.DiagonalVariation
import Canon.Manifold3.RationalHomologySphere

/-!
# The framing anomaly

The anomaly `δ`, `Manifold3.KKT.framingAnomaly`, is `-64 π²` times the sum of the connected graphs
weighted by the screen integrals of their total collision.  For every closed oriented
three-manifold a change of the framing moves the logarithm of the series by the change of `p / 4`
times `δ`.

## Main results

* `Manifold3.KKT.hasFramingVariation_framingAnomaly`
* `Manifold3.KKT.exists_standardFraming`
* `Manifold3.KKT.existsUnique_number`

This file contains lemmas and auxiliary definitions only.
-/

open Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.KKT

/-- A framing standard at infinity has exactly one Pontryagin number. -/
theorem existsUnique_number (M : BordismB.ClosedOrientedManifold 3)
    {e : EuclideanSpace ℝ (Fin 3) → M.carrier} {r : ℝ}
    {τ : (p : M.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (h : IsStandardAtInfinity M.orientation e r τ) :
    ∃! p, IsAsymptoticFramingNumber M.orientation e r τ p :=
  Manifold.existsUnique_isAsymptoticFramingNumber h

/-- **A change of framing moves the logarithm by the anomaly.** -/
theorem hasFramingVariation_framingAnomaly (M : BordismB.ClosedOrientedManifold 3) :
    HasFramingVariation framingAnomaly M := by
  rw [framingAnomaly, show -(64 * Real.pi ^ 2) = 96 * Real.pi ^ 2 * -(2 / 3) by ring]
  exact hasFramingVariation_of (fun e r σ p₁ p₂ h₁ h₂ => (existsUnique_number M h₁.1).unique h₁ h₂)
    (fun _ _ _ _ _ _ _ _ hΩ _ _ h0 h1 _ hc => hasLogVariation_of_isFamily hΩ h0 h1 hc)
    fun rows hd hs => exists_rate_framingData hd hs M.orientation

/-- A rational homology sphere has framings standard at infinity. -/
theorem exists_standardFraming (M : BordismB.ClosedOrientedManifold 3)
    (hM : IsRationalHomologySphere (𝓡 3) M.carrier) :
    ∃ e r τ, IsStandardAtInfinity M.orientation e r τ := by
  have := hM.2.2.2.2.1
  obtain ⟨e, r, τ, -, h⟩ := M.exists_isStandardAtInfinity (Classical.arbitrary M.carrier)
  exact ⟨e, r, τ, h⟩

end Manifold3.KKT

end
