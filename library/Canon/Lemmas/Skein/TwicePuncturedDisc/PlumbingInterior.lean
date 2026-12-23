/-
The immersion of the plumbing of two bands takes its values in the interior of the
twice-punctured disc.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingBounds
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingPlane

/-!
# The plumbing of two bands lies in the interior of the twice-punctured disc

The map `Skein.TwicePuncturedDisc.Plumbing.planeMap` carries the bands and the strips of the
plane into the interior of the twice-punctured disc: on a band its transverse coordinate differs
from the sine of its angle by at most `1/40`, and on a strip its angle is at most the base angle
of the strip in absolute value, which lies between `0` and `61/100`, while its transverse
coordinate exceeds the sine of the base angle by at most `1/40`.  These are the two cases of
`Skein.TwicePuncturedDisc.PlumbingBounds`.

## Main results

* `Skein.TwicePuncturedDisc.Plumbing.planeMap_mem_interior`: the values of the map on the union
  of the bands and the strips lie in the interior of the twice-punctured disc.
-/

open Real

noncomputable section

namespace Skein.TwicePuncturedDisc.Plumbing

/-- The transverse coordinate of a point of the band differs from the sine of its angle by at
most `1/40`. -/
theorem abs_bandMu_sub_le (q : ℝ × ℝ) : |bandMu q - sin (bandAngle q)| ≤ 1 / 40 := by
  rw [bandMu, add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 40)]
  exact mul_le_of_le_one_right (by norm_num) (abs_sin_le_one _)

/-- The base angle of a point of a strip lies between `0` and `61/100`. -/
theorem stripBase_mem {q : ℝ × ℝ} (hq : q ∈ strip) : 0 < stripBase q ∧ stripBase q ≤ 61 / 100 := by
  have h := abs_lt.1 (mem_strip.1 hq)
  have hpi : π < 3.15 := pi_lt_d2
  have hpi' : 0 < π := pi_pos
  rw [stripBase]
  constructor <;> nlinarith [h.1, h.2]

/-- The angle of a point of a strip is at most its base angle in absolute value. -/
theorem abs_stripAngle_le {q : ℝ × ℝ} (hq : q ∈ strip) : |stripAngle q| ≤ stripBase q := by
  rw [stripAngle, abs_neg, abs_mul, abs_of_pos (stripBase_mem hq).1]
  exact mul_le_of_le_one_right (stripBase_mem hq).1.le (abs_turn_le_one _)

/-- The transverse coordinate of a point of the plane, computed by the formula of the strips,
exceeds the sine of the base angle by at most `1/40`. -/
theorem stripMu_mem (q : ℝ × ℝ) :
    sin (stripBase q) ≤ stripMu q ∧ stripMu q ≤ sin (stripBase q) + 1 / 40 := by
  have h := abs_le.1 (abs_offInt_le q.2)
  have hpi : 0 < π := pi_pos
  have h0 : 0 ≤ cos (π * offInt q.2) :=
    cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith [h.1]) (by nlinarith [h.2])
  have h1 : cos (π * offInt q.2) ≤ 1 := cos_le_one _
  rw [stripMu]
  constructor <;> linarith

/-- The map of the plane carries the bands and the strips into the interior of the
twice-punctured disc. -/
theorem planeMap_mem_interior {q : ℝ × ℝ} (hq : q ∈ band ∪ strip) :
    planeMap q ∈ TopologicalSpace.Opens.interior twicePuncturedDisc := by
  by_cases hb : q ∈ band
  · rw [planeMap_of_mem_band hb]
    exact PlumbingBounds.band_mem_interior (abs_bandMu_sub_le q)
  · have hs : q ∈ strip := hq.resolve_left hb
    rw [planeMap_of_notMem_band hb]
    exact PlumbingBounds.bridge_mem_interior (stripBase_mem hs).1 (stripBase_mem hs).2
      (abs_stripAngle_le hs) (stripMu_mem q).1 (stripMu_mem q).2

end Skein.TwicePuncturedDisc.Plumbing
