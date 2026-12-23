/-
The Pontryagin number of a framing.
-/
import Canon.Lemmas.Manifold.Pontryagin.FramingNumberIndependence
import Canon.Lemmas.Manifold.SignatureFormula.SignatureTheorem

/-!
# The Pontryagin number of a framing

A framed closed three-manifold has one Pontryagin number, whatever four-manifold it bounds, and so
has a framing of a homology sphere that is standard at infinity.

## Main results

* `Supplements.isFramingNumber_unique`.
* `Supplements.isAsymptoticFramingNumber_unique`.
-/

open scoped Manifold ContDiff

namespace Supplements

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [Nonempty M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **A framing of a closed manifold has one Pontryagin number.** -/
theorem isFramingNumber_unique
    {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {p p' : ℝ}
    (hp : Manifold.IsFramingNumber o τ p) (hp' : Manifold.IsFramingNumber o τ p') : p = p' :=
  hp.eq_of_signatureFormula
    (fun _ V D => integral_form_eq_three_mul_signature V.orientation D) hp'

/-- **A framing standard at infinity has one Pontryagin number.** -/
theorem isAsymptoticFramingNumber_unique {e : EuclideanSpace ℝ (Fin 3) → M} {r : ℝ}
    {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {p p' : ℝ}
    (hp : Manifold.IsAsymptoticFramingNumber o e r τ p)
    (hp' : Manifold.IsAsymptoticFramingNumber o e r τ p') : p = p' :=
  hp.eq_of_signatureFormula
    (fun _ V D => integral_form_eq_three_mul_signature V.orientation D) hp'

end Supplements
