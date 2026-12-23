import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The logarithm grows more slowly than the natural numbers

* `VolumeConjecture.tendsto_log_natCast_div_natCast`: `log N / N` tends to `0`.
-/

open Real Filter Topology

namespace VolumeConjecture

/-- `log N / N` tends to `0` along the natural numbers. -/
theorem tendsto_log_natCast_div_natCast :
    Tendsto (fun N : ℕ => log (N : ℝ) / N) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

end VolumeConjecture
