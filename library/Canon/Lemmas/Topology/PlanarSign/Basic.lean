/-
First lemmas: the sign of a planar local homeomorphism.
-/
import Canon.Lemmas.Topology.AnnulusCore

/-!
# The sign of a planar local homeomorphism: first lemmas

## Main results

* `Circle.degree_invMap_comp`: inverting a self-map of the circle changes the sign of its
  degree.
-/

open scoped ComplexConjugate
open Metric Filter Topology Set

namespace Circle

/-- Inverting a self-map of the circle changes the sign of its degree. -/
theorem degree_invMap_comp (f : C(Circle, Circle)) : degree (invMap.comp f) = -degree f := by
  obtain ⟨F, hF⟩ := exists_lift f
  refine degree_eq_of_lift (F := fun t => -F t) (by fun_prop) (fun t => ?_) (t := 0) ?_
  · rw [ContinuousMap.comp_apply, invMap_apply, Circle.exp_neg, hF]
  · rw [lift_add_two_pi F.continuous hF]
    push_cast
    ring

end Circle
