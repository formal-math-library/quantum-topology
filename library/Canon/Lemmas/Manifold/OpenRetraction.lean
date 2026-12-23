/-
Manifolds without boundary are smooth retracts of open sets of Euclidean spaces.
-/
import Canon.Lemmas.BareCurves.EmbeddedRetract
import Canon.Lemmas.Checks.Manifold.WhitneyEmbedding

/-!
# Smooth retractions onto manifolds that need not be compact

A σ-compact Hausdorff manifold without boundary has a closed embedding in a Euclidean space, and an
open set around its image has a smooth retraction onto it.

## Main results

* `Manifold.exists_retraction_of_sigmaCompact`
-/

open Function Set Topology
open scoped ContDiff Manifold

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A manifold without boundary is a smooth retract** of an open set of a Euclidean space, in
which it is embedded as a closed set. -/
theorem exists_retraction_of_sigmaCompact (X : Type) [TopologicalSpace X] [T2Space X]
    [SigmaCompactSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [Nonempty X] :
    ∃ (N : ℕ) (e : X → EuclideanSpace ℝ (Fin N)) (O : Set (EuclideanSpace ℝ (Fin N)))
      (ρ : EuclideanSpace ℝ (Fin N) → X),
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e ∧ IsClosedEmbedding e ∧
        (∀ x, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x)) ∧ IsOpen O ∧
          ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, E) ∞ ρ O ∧ (∀ x, e x ∈ O) ∧
            ∀ x, ρ (e x) = x := by
  obtain ⟨N, e, he, hc, hd⟩ :=
    Checks.WhitneyEmbedding.exists_embedding_euclidean_of_sigmaCompact 𝓘(ℝ, E) X
  obtain ⟨O, ρ, h⟩ := BareCurves.exists_retraction_of_isEmbeddedSubmanifold ⟨hc.isEmbedding, he, hd⟩
  exact ⟨N, e, O, ρ, he, hc, hd, h⟩

end Manifold
