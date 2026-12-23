import Canon.Lemmas.Port.Topology.CircleFundamentalGroup
import Canon.Lemmas.Port.Topology.CircleWinding
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Product
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# The orbit loop of a circle action

In a space on which the circle acts the orbit of a point is central in the fundamental group. It
lies outside the commutator subgroup when a map to the circle winds along it.
-/

noncomputable section

open scoped unitInterval

namespace Port

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem mapOfEq_fromPath (f : C(X, Y)) {x : X} {y : Y} (h : f x = y) (p : Path x x) :
    FundamentalGroup.mapOfEq f h (FundamentalGroup.fromPath (.mk p)) =
      FundamentalGroup.fromPath (.mk ((p.map f.continuous).cast h.symm h.symm)) := by
  rw [FundamentalGroup.mapOfEq_apply]
  rfl

end Port

end
