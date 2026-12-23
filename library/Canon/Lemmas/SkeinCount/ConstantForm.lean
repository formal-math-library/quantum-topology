/-
Lemmas only: a constant family of symplectic forms.
-/
import Canon.Geometry.Manifold.Symplectic.Tame

/-!
# A constant family of symplectic forms

For branes whose symplectic form does not depend on the time.
-/

open scoped Manifold ContDiff

/-- A symplectic form that does not depend on the time is smooth in it. -/
theorem SymplecticForm.contDiffAt_localTwoForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    (σ : SymplecticForm 𝓘(ℝ, E) X) (s : ℝ) (x : X) :
    ContDiffAt ℝ ∞ (fun q : ℝ × E => Manifold.localTwoForm 𝓘(ℝ, E) X σ.toFun x q.2)
      (s, extChartAt 𝓘(ℝ, E) x x) := by
  have h := σ.contDiffWithinAt x
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h
  exact h.comp (s, extChartAt 𝓘(ℝ, E) x x) contDiffAt_snd
