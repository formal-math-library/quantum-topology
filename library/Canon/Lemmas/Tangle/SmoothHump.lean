/-
The derivative of the smooth hump.
-/
import Canon.Lemmas.Tangle.CollaredCurves

/-!
# The derivative of the smooth hump
-/

open Set Filter Topology
open scoped ContDiff

namespace TangleB

open Curve (smoothStep smoothHump)

/-! ### The hump and the lowered heights -/

/-- The hump rises before the time `1 / 2`. -/
theorem deriv_smoothHump_pos {t : ℝ} (h : t < 1 / 2) : 0 < deriv smoothHump t := by
  rw [(Curve.smoothHump_hasDerivAt t).deriv]
  have hd := Curve.deriv_smoothStep_nonneg t
  have := Curve.smoothStep_lt_half h
  have : 0 ≤ (1 - 2 * t) * deriv smoothStep t := mul_nonneg (by linarith) hd
  linarith

/-- The hump falls after the time `1 / 2`. -/
theorem deriv_smoothHump_neg {t : ℝ} (h : 1 / 2 < t) : deriv smoothHump t < 0 := by
  rw [(Curve.smoothHump_hasDerivAt t).deriv]
  have hd := Curve.deriv_smoothStep_nonneg t
  have := Curve.half_lt_smoothStep h
  have : (1 - 2 * t) * deriv smoothStep t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hd
  linarith

end TangleB
