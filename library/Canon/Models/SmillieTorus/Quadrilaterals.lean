import Mathlib.Analysis.Complex.Basic

namespace SmillieQuadrilaterals

/-- The unit square, listed counterclockwise. -/
noncomputable def square : Fin 4 → ℂ := ![0, 1, 1 + Complex.I, Complex.I]

/-- A trapezoid with one pair of parallel sides of lengths `2` and `1`: not a parallelogram. -/
noncomputable def trapezoid : Fin 4 → ℂ := ![0, 2, 1 + Complex.I, Complex.I]

end SmillieQuadrilaterals
