/-
The gauge-fixed Seiberg-Witten equations of the gluing proofs are the official ones.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration.Newton
import Canon.Published3.SeibergWitten.GaugeFixing

/-!
# The gauge-fixed Seiberg-Witten equations: two versions that agree

The gluing proofs write the gauge-fixed equations at a configuration as one equation for triples,
with the residual, the linearised operator and the part of degree two
(`SeibergWitten.Cylinder.IsGaugedZero`). The official equations are the Seiberg-Witten equations of
the changed configuration with the term of the infinitesimal gauge action, and the equation of the
slice (`Published3.SeibergWitten.IsGaugeFixedSolution`).

## Main results

* `Published3.Links.GaugedZero.isGaugedZero_iff`: the two versions have the same solutions.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory SeibergWitten

namespace Published3.Links.GaugedZero

/-- A sum of triples vanishes when the sum of the pairs and the function do. -/
theorem pairToTriple_add_eq_zero_iff (s q l g : ℍ[ℝ] × (Fin 3 → ℝ)) (f : ℝ) :
    pairToTriple (s + q) + (pairToTriple (l + g) + (0, 0, f)) = 0 ↔
      s + l + q + g = 0 ∧ f = 0 := by
  rw [← add_assoc, ← map_add, show s + q + (l + g) = s + l + q + g by abel]
  simp [Prod.ext_iff, and_assoc]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The linearised operator on a triple, from its values on the pair of the spinor and the one-form,
the infinitesimal gauge action on the function, and the adjoint of this action on the pair. -/
theorem linearizationSymbol_eq (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (x : M) (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    linearizationSymbol he u x ψ a J = pairToTriple
        (tripleToPair (linearizationSymbol he u x ψ a (pairJetToTriple (jetSplit J).1)) +
          gaugeBlock he u x ψ (jetSplit J).2) +
      (0, 0, gaugeAdjointBlock he u x ψ (jetSplit J).1) := by
  refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
  · simp [linearizationSymbol, linearizationSpinor, gaugeBlock, jetSplit, sub_eq_add_neg]
  · simp [linearizationSymbol, linearizationForm, gaugeBlock, jetSplit]
  · simp [linearizationSymbol, linearizationFunction, gaugeAdjointBlock, jetSplit]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]

/-- **The gauge-fixed equations agree**: the solutions at a configuration in the sense of the
gluing proofs are the official ones. -/
theorem isGaugedZero_iff (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (c : Configuration he)
    (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)) :
    Cylinder.IsGaugedZero he u η c J ↔ SeibergWitten.IsGaugeFixedSolution he u η c J := by
  refine Filter.eventually_congr (.of_forall fun x => ?_)
  rw [linearizationSymbol_eq, Cylinder.seibergWittenAt_add_quadratic]
  exact pairToTriple_add_eq_zero_iff _ _ _ _ _

end Published3.Links.GaugedZero
