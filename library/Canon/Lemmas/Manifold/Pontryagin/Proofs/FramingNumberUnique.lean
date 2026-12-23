/-
A smooth framing of a closed three-manifold has at most one Pontryagin number.
-/
import Canon.Lemmas.Manifold.Pontryagin.FramingNumberIndependence
import Canon.Lemmas.Manifold.Pontryagin.Proofs.SignatureTheorem

/-!
# Uniqueness of Pontryagin numbers of framings

The signature theorem discharges the hypothesis under which a framing has at most one Pontryagin
number, for closed framings and for framings standard at infinity.

## Main results

* `Manifold.IsFramingNumber.unique`.
* `Manifold.IsAsymptoticFramingNumber.unique`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [Nonempty M] {o : Orientation (𝓡 3) M}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- **A smooth framing of a closed three-manifold has at most one Pontryagin number.** -/
theorem IsFramingNumber.unique {p p' : ℝ} (h : IsFramingNumber o τ p)
    (h' : IsFramingNumber o τ p') : p = p' :=
  h.eq_of_signatureFormula (fun _ V D => integral_form_eq_three_mul_signature V D) h'

/-- **A framing standard at infinity has at most one Pontryagin number.** -/
theorem IsAsymptoticFramingNumber.unique {e : EuclideanSpace ℝ (Fin 3) → M} {r p p' : ℝ}
    (h : IsAsymptoticFramingNumber o e r τ p) (h' : IsAsymptoticFramingNumber o e r τ p') :
    p = p' :=
  h.eq_of_signatureFormula (fun _ V D => integral_form_eq_three_mul_signature V D) h'

end Manifold

end
