/-
The imaginary quaternion of a vector, as a continuous linear map.
-/
import Canon.Lemmas.SeibergWitten.Spinor
import Canon.SeibergWitten.Monopole
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Vectors of space as imaginary quaternions

## Main definitions and results

* `SeibergWitten.imQCLM`: the imaginary quaternion of a vector, as a continuous linear map.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory Matrix

noncomputable section

namespace SeibergWitten

section Pointwise

/-- The imaginary quaternion of a vector, as a continuous linear map. -/
def imQCLM : (Fin 3 → ℝ) →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    ({ toFun := imQ, map_add' := imQ_add, map_smul' := imQ_smul } : (Fin 3 → ℝ) →ₗ[ℝ] ℍ[ℝ])

end Pointwise

end SeibergWitten
