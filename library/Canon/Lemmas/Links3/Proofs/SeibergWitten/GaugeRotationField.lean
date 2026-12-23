import Canon.Lemmas.SeibergWitten.GaugeRotationField
import Canon.Published3.SeibergWitten.TangentGaugeAction

/-!
# The gauge action on classes of triples

A complex function acts on the classes, modulo equality almost everywhere, of functions with values
in the triples of a spinor, a one-form and a function.  For the inverse of a gauge transformation
and the direction of the field `u` of the spin-c structure this is the official action on the
tangent vectors formed by the spinor and the one-form, and it keeps the function.

## Main results

* `germRotationField_coe`: the action of the inverse of a gauge transformation.
* `germRotationFieldEquiv_coe`: the same as an equivalence, whose inverse is the action of the
  inverse gauge transformation.
-/

open scoped Manifold ContDiff
open Filter MeasureTheory Quaternion Set

namespace Published3.Links.GaugeRotationField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
  (u : (x : M) → TangentSpace I x) (μ : Measure M) (γ : M → Circle) (v : M → ℍ[ℝ] × (Fin 3 → ℝ))
  (f : M → ℝ)

/-- The class of the triples that consist of a tangent vector and a function. -/
def triples : (ae μ).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :=
  ((fun x => ((v x).1, (v x).2, f x) : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) : (ae μ).Germ _)

/-- **The gauge action on classes.**  The inverse of a gauge transformation `γ` acts on the class of
the triples `(v, f)` by the official action of `γ` on `v`. -/
theorem germRotationField_coe :
    SeibergWitten.germRotationField μ (SeibergWitten.direction he u) (fun x => (γ x : ℂ)⁻¹)
      (triples μ v f) = triples μ (SeibergWitten.tangentGaugeAction he u γ v) f :=
  rfl

/-- **The gauge action as an equivalence.**  Its inverse is the official action of the inverse gauge
transformation. -/
theorem germRotationFieldEquiv_coe (hn : ∀ x, SeibergWitten.direction he u x 0 ^ 2 +
      SeibergWitten.direction he u x 1 ^ 2 + SeibergWitten.direction he u x 2 ^ 2 = 1)
    (h : ∀ᵐ x ∂μ, (γ x : ℂ)⁻¹ * γ x = 1) :
    SeibergWitten.germRotationFieldEquiv μ (SeibergWitten.direction he u) hn
        (fun x => (γ x : ℂ)⁻¹) (fun x => γ x) h (triples μ v f) =
        triples μ (SeibergWitten.tangentGaugeAction he u γ v) f ∧
      (SeibergWitten.germRotationFieldEquiv μ (SeibergWitten.direction he u) hn
        (fun x => (γ x : ℂ)⁻¹) (fun x => γ x) h).symm (triples μ v f) =
        triples μ (SeibergWitten.tangentGaugeAction he u γ⁻¹ v) f := by
  refine ⟨rfl, ?_⟩
  have h : (fun x => (γ x : ℂ)) = fun x => ((γ⁻¹ : M → Circle) x : ℂ)⁻¹ := by
    funext x
    simp
  change SeibergWitten.germRotationField μ _ (fun x => (γ x : ℂ)) _ = _
  rw [h, germRotationField_coe]

end Published3.Links.GaugeRotationField
