/-
The two stabilization maps of collections of little boxes are the same.
-/
import Canon.Lemmas.Burnside.RefinementSuspend
import Canon.Published5.BoxStabilization

/-!
# The stabilization of little boxes and the suspension of a spatial refinement

`BoxMap.Config.suspend`, by which the spatial refinements of a diagram in the Burnside category are
suspended, is the stabilization map `Published5.boxStabilization` of collections of little boxes.

## Main results

* `Published5.boxStabilization_apply`: the two maps agree.
-/

namespace Published5

open BoxMap

variable {k : ℕ} {A X : Type*} {s : A → X}

/-- The stabilization map sends a collection of little boxes to its product with the full interval
`[0, 1]` in a new last coordinate, the collection from which the suspension of a spatial refinement
is made. -/
theorem boxStabilization_apply (e : Config k s) : boxStabilization k s e = e.suspend :=
  rfl

end Published5
