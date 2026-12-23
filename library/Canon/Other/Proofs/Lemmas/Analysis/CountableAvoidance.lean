import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Countably many sets of small dimension

The union of countably many sets of a finite-dimensional space, each of smaller dimension, is null,
hence its complement is dense.
-/

noncomputable section

open Set Module MeasureTheory
open scoped NNReal

namespace Canon

/-- Countably many sets of smaller dimension leave a dense complement. -/
theorem dense_compl_iUnion_of_dimH_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Sort*} [Countable ι] {s : ι → Set E}
    (h : ∀ i, dimH (s i) < finrank ℝ E) : Dense (⋃ i, s i)ᶜ := by
  borelize E
  have hnull : Measure.hausdorffMeasure (finrank ℝ E : ℝ) (⋃ i, s i) = 0 :=
    measure_iUnion_null fun i => by
      simpa using hausdorffMeasure_of_dimH_lt (d := (finrank ℝ E : ℝ≥0)) (by simpa using h i)
  exact interior_eq_empty_iff_dense_compl.1 (Measure.interior_eq_empty_of_null hnull)

end Canon
