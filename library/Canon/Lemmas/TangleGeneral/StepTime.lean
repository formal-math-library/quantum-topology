import Canon.Lemmas.Bordism.Higher.ShiftPath

/-!
# Smooth times on extended simplices

The time given by values at the vertices through the smooth step is smooth and lies in the unit
interval.

## Main results

* `TangleGeneral.isSmooth_stepTime`, `TangleGeneral.stepTime_mem`
-/

open HigherBord

namespace TangleGeneral

variable {l : ℕ}

/-- The time given by values at the vertices is smooth. -/
theorem isSmooth_stepTime (w : Fin (l + 1) → ℝ) : ExtSimplex.IsSmooth (ExtSimplex.stepTime w) :=
  (ExtSimplex.isSmooth_affine w).comp_contDiff Real.smoothTransition.contDiff

/-- The time given by values at the vertices lies in the unit interval. -/
theorem stepTime_mem (w : Fin (l + 1) → ℝ) (s : ExtSimplex l) :
    ExtSimplex.stepTime w s ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

end TangleGeneral
