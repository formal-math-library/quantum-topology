/-
The strips of a crossing are smooth.
-/
import Canon.Skein.Module
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The strips of a crossing are smooth

* `Skein.contDiff_overStrip`, `Skein.contDiff_underStrip`
-/

open scoped ContDiff

noncomputable section

namespace Skein.Fibred

/-- The hill function is smooth. -/
private theorem contDiff_hill' : ContDiff ℝ ∞ hill :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.mul contDiff_id))

/-- The upper band of the standard crossing is a smooth map. -/
theorem _root_.Skein.contDiff_overStrip : ContDiff ℝ ∞ overStrip := by
  unfold overStrip
  refine (contDiff_euclidean (𝕜 := ℝ)).mpr fun k => ?_
  fin_cases k
  · exact contDiff_fst
  · exact contDiff_snd.div_const (4 : ℝ)
  · exact contDiff_hill'.comp contDiff_fst

/-- The lower band of the standard crossing is a smooth map. -/
theorem _root_.Skein.contDiff_underStrip : ContDiff ℝ ∞ underStrip := by
  unfold underStrip
  refine (contDiff_euclidean (𝕜 := ℝ)).mpr fun k => ?_
  fin_cases k
  · exact contDiff_snd.div_const (4 : ℝ)
  · exact contDiff_fst
  · exact (contDiff_hill'.comp contDiff_fst).neg

end Skein.Fibred
