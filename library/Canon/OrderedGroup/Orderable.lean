import Mathlib.Algebra.Group.Defs
import Mathlib.Order.Defs.Unbundled

/-!
# Orderable groups

A group is left-orderable when it admits a strict total order that is preserved by multiplication
on the left, and bi-orderable when it admits one that is preserved by multiplication on both
sides.

## Main definitions

* `Group.LeftOrderable G`: the group `G` is left-orderable.
* `Group.BiOrderable G`: the group `G` is bi-orderable.
-/

namespace Group

/-- A group `G` is left-orderable when there is a strict total order on `G` that is invariant
under multiplication on the left: `g < h` implies `f * g < f * h`.

See more: clay-rolfsen-ordered-groups p.8 -/
def LeftOrderable (G : Type*) [Group G] : Prop :=
  ∃ lt : G → G → Prop, IsStrictTotalOrder G lt ∧ ∀ f g h : G, lt g h → lt (f * g) (f * h)

/-- A group `G` is bi-orderable when there is a strict total order on `G` that is invariant
under multiplication on the left and on the right: `g < h` implies `f * g < f * h` and
`g * f < h * f`.

See more: clay-rolfsen-ordered-groups p.8 -/
def BiOrderable (G : Type*) [Group G] : Prop :=
  ∃ lt : G → G → Prop, IsStrictTotalOrder G lt ∧
    (∀ f g h : G, lt g h → lt (f * g) (f * h)) ∧ ∀ f g h : G, lt g h → lt (g * f) (h * f)

end Group
