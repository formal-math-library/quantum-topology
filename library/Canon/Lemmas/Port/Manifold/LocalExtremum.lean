import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Local minima on a manifold

Fermat's theorem on a manifold without boundary.

## Main results

* `IsLocalMin.mfderiv_eq_zero`
-/

open Set Filter Topology
open scoped Manifold

/-- The derivative vanishes at a local minimum of a function on a manifold without boundary. -/
theorem IsLocalMin.mfderiv_eq_zero' {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {f : M → ℝ} {x : M} (h : IsLocalMin f x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x = 0 := by
  by_cases hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x
  · have hmin : IsLocalMin (f ∘ (chartAt E x).symm) (chartAt E x x) := by
      refine IsLocalMin.comp_continuous ?_
        ((chartAt E x).continuousAt_symm (mem_chart_target E x))
      rwa [(chartAt E x).left_inv (mem_chart_source E x)]
    simp [mfderiv, hf, writtenInExtChartAt, extChartAt, chartAt_self_eq]
    exact hmin.fderiv_eq_zero
  · exact mfderiv_zero_of_not_mdifferentiableAt hf
