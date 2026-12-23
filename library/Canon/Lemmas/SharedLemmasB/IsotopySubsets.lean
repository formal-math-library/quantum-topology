/-
Ambient isotopy of subsets, relative to no point.
-/
import Canon.Knot.Ambient
import Canon.Skein.MultiCurve.DehnThurston

/-!
# Ambient isotopy of subsets

Subsets are ambient isotopic when they are isotopic relative to the empty set.

## Main results

* `SharedLemmasB.IsotopySubsets.isotopicRel_empty_iff`: the two notions agree.
-/

namespace SharedLemmasB.IsotopySubsets

/-- An isotopy relative to the empty set is an ambient isotopy. -/
theorem isotopicRel_empty_iff {S : Type*} [TopologicalSpace S] (X Y : Set S) :
    SimpleCurveSystem.IsotopicRel ∅ X Y ↔ Knot.AmbientIsotopic X Y := by
  simp [SimpleCurveSystem.IsotopicRel, Knot.AmbientIsotopic]

end SharedLemmasB.IsotopySubsets
