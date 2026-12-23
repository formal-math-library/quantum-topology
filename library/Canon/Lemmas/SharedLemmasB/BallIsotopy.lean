/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Knot.BallSurface
import Canon.Skein.MultiCurve.DehnThurston

/-!
# Isotopies of the four-ball and of surfaces that fix a set

Topological isotopy rel boundary of subsets of the four-ball and isotopy of curve systems relative
to a set are one notion: a path of homeomorphisms from the identity that fixes a set.  For the
ball the set is its boundary sphere.

## Main results

* `SharedLemmasB.topologicallyIsotopicRelBoundary_iff`
-/

open Metric

namespace SharedLemmasB

/-- Subsets of the four-ball are topologically isotopic rel boundary exactly when they are isotopic
relative to the boundary sphere. -/
theorem topologicallyIsotopicRelBoundary_iff {S S' : Set (EuclideanSpace ℝ (Fin 4))} :
    Knot.TopologicallyIsotopicRelBoundary S S' ↔ S ⊆ closedBall 0 1 ∧ S' ⊆ closedBall 0 1 ∧
      SimpleCurveSystem.IsotopicRel
        {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 | ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1}
        (Subtype.val ⁻¹' S) (Subtype.val ⁻¹' S') := by
  refine and_congr_right fun _ => and_congr_right fun hS' => exists_congr fun h =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [← Set.image_image Subtype.val (h 1), ← Set.image_eq_image Subtype.val_injective,
    Subtype.image_preimage_coe, Set.inter_eq_right.2 hS']

end SharedLemmasB
