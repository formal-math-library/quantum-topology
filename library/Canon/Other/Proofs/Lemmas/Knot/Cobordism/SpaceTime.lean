import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Space-time

The product of three-space with the time axis, in which cobordisms of links live.
-/

namespace Canon

/-- The space `ℝ³ × ℝ`. -/
abbrev SpaceTime : Type := EuclideanSpace ℝ (Fin 3) × ℝ

end Canon
