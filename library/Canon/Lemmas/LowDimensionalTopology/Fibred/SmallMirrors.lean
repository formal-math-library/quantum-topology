/-
The mirrors of small vertices.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.SmallMembers
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.AllMirrors

/-!
# All mirrors of an even vertex

A vertex whose parity is trivial, such as a Klein vertex, has no odd involution, so it has all its
mirrors.

## Main results

* `LowDimensionalTopology.GraphSystems.hasAllMirrors_of_parity_eq_one`.
-/

open DihedralGroup LowDimensionalTopology.GraphSystems

namespace LowDimensionalTopology.GraphSystems

/-- A vertex without odd elements has all mirrors. -/
theorem hasAllMirrors_of_parity_eq_one {G : Type*} [Group G] {X : MarkedVertex G}
    (h : ∀ x, X.parity x = 1) : HasAllMirrors X := fun x _ hodd => absurd (h x) hodd

end LowDimensionalTopology.GraphSystems

namespace LowDimensionalTopology.Fibred

variable {G : Type*} [Group G] {X : MarkedVertex G}

end LowDimensionalTopology.Fibred
