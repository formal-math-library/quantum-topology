/-
The quantum observables on an open set form a differentiable module over formal series.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Convenient.Dual
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Difference
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Shrinking

/-!
# Quantum observables as a differentiable module over `ℝ[[ħ]]`

The quantum observables of one degree on an open set, with the linear forms that are bounded on
their bounded sets, are the main example of a differentiable module over `ℝ[[ħ]]`.

## Main results

* `Supplements.isDifferentiableSeriesModule_observables`: they form such a module.
-/

open scoped Manifold ContDiff
open BVTheory

noncomputable section

universe u

namespace Supplements

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} (I : Quantisation G) {U : Set M}
  {p : ℤ}

/-- **The quantum observables of one degree on an open set are a differentiable
`ℝ[[ħ]]`-module**, with their bornological dual. -/
theorem isDifferentiableSeriesModule_observables (hU : IsOpen U) :
    IsDifferentiableSeriesModule (fun φ : I.observablesDual U p => φ.1)
      {O | I.IsObservable U p O.family} := by
  have hP := exists_isPropagatorDifference (G := G)
  have hwithin := fun (W : Set (Fin 2 → M)) (hW : IsDiagonalNhd W) => G.exists_isWithin hW
  refine ⟨I.isConvenientOn_observablesDual hP hwithin hU,
    fun c O hO => I.isObservable_powerSeries_smul (fun _ _ _ h => h.isContractionKernel) c hO,
    fun r O _ => ?_, fun A hA B hB hbd => ?_⟩
  · funext a Φ s
    rw [QuantumSeries.smul_apply, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    rfl
  · have hAB : Set.image2 (· • ·) A B ⊆ {O | I.IsObservable U p O.family} := by
      rintro _ ⟨c, -, O, hO, rfl⟩
      exact I.isObservable_powerSeries_smul (fun _ _ _ h => h.isContractionKernel) c (hB hO)
    rw [I.isScalarlyBounded_observablesDual_iff hP hwithin hU hB] at hbd
    rw [I.isScalarlyBounded_observablesDual_iff hP hwithin hU hAB]
    exact I.isScalarlyBounded_smul_observables hP hwithin hU hB hA hbd

end Supplements
