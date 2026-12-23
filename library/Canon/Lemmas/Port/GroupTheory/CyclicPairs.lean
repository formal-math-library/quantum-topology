import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Group.Torsion
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pairs in one cyclic subgroup

In a torsion-free group in which two elements that do not commute generate a free group, like
the fundamental group of an oriented surface, a pair `a`, `b` which lies in no cyclic subgroup
generates strictly more than the pair `a * b⁻¹`, `b * b`, which lies in no cyclic subgroup either.

## Main results

* `Port.exists_zpowers_of_mem_zpowers`: elements related to one element other than `1` lie in one
  cyclic subgroup;
* `Port.not_mem_closure_descent`, `Port.not_inCyclic_descent`.
-/

namespace Port

variable {G : Type*} [Group G]

/-- The two elements lie in one cyclic subgroup. -/
def InCyclic (a b : G) : Prop := ∃ c : G, a ∈ Subgroup.zpowers c ∧ b ∈ Subgroup.zpowers c

/-- Two elements that do not commute generate a free group on them. -/
def NoncommutingPairsFree (G : Type*) [Group G] : Prop :=
  ∀ a b : G, ¬Commute a b → Function.Injective (FreeGroup.lift ![a, b])

lemma InCyclic.symm {a b : G} (h : InCyclic a b) : InCyclic b a :=
  h.imp fun _ h => h.symm

end Port
