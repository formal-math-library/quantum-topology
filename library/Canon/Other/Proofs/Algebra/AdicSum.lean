import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Set.Finite.Basic

/-!
# Sums of families in the adic topology of an element

For an element `t` of a ring `R` and an `R`-module `M`, a family of `M` tends to zero when, for
every `N`, all but finitely many of its members are divisible by `t ^ N`, and `x` is its sum when
`x` agrees with the finite partial sums modulo every power of `t`, eventually.

## Main definitions

* `Canon.IsAdicNull`: families tending to zero.
* `Canon.HasAdicSum`: sums of families.
-/

namespace Canon

open Finset

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {t : R}

/-- All but finitely many members of the family are divisible by `t ^ N`, for every `N`. -/
def IsAdicNull (t : R) (f : ι → M) : Prop :=
  ∀ N : ℕ, {i | ¬ ∃ y : M, f i = t ^ N • y}.Finite

/-- `x` is the sum of the family in the `t`-adic topology: modulo every `t ^ N` it is the sum over
every large enough finite set. -/
def HasAdicSum (t : R) (f : ι → M) (x : M) : Prop :=
  ∀ N : ℕ, ∃ s : Finset ι, ∀ s' : Finset ι, s ⊆ s' → ∃ y : M, x - ∑ i ∈ s', f i = t ^ N • y

theorem IsAdicNull.zero : IsAdicNull t (0 : ι → M) := fun N ↦
  Set.finite_empty.subset fun _ hi ↦ hi ⟨0, by simp⟩

theorem IsAdicNull.add {f g : ι → M} (hf : IsAdicNull t f) (hg : IsAdicNull t g) :
    IsAdicNull t (f + g) := fun N ↦ by
  refine ((hf N).union (hg N)).subset fun i hi ↦ ?_
  by_contra h
  rw [Set.mem_union, not_or, Set.mem_setOf_eq, Set.mem_setOf_eq, not_not, not_not] at h
  obtain ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ := h
  exact hi ⟨y + z, by simp [hy, hz, smul_add]⟩

theorem IsAdicNull.smul {f : ι → M} (hf : IsAdicNull t f) (r : R) : IsAdicNull t (r • f) :=
  fun N ↦ (hf N).subset fun i hi h ↦ by
    obtain ⟨y, hy⟩ := h
    exact hi ⟨r • y, by simp [hy, smul_comm r]⟩

theorem HasAdicSum.zero : HasAdicSum t (0 : ι → M) 0 := fun N ↦ ⟨∅, fun _ _ ↦ ⟨0, by simp⟩⟩

theorem HasAdicSum.add {f g : ι → M} {x z : M} (hf : HasAdicSum t f x) (hg : HasAdicSum t g z) :
    HasAdicSum t (f + g) (x + z) := fun N ↦ by
  classical
  obtain ⟨s, hs⟩ := hf N
  obtain ⟨u, hu⟩ := hg N
  refine ⟨s ∪ u, fun s' h ↦ ?_⟩
  obtain ⟨a, ha⟩ := hs s' (subset_union_left.trans h)
  obtain ⟨b, hb⟩ := hu s' (subset_union_right.trans h)
  exact ⟨a + b, by rw [smul_add, ← ha, ← hb]; simp [sum_add_distrib]; abel⟩

theorem HasAdicSum.smul {f : ι → M} {x : M} (hf : HasAdicSum t f x) (r : R) :
    HasAdicSum t (r • f) (r • x) := fun N ↦ by
  obtain ⟨s, hs⟩ := hf N
  refine ⟨s, fun s' h ↦ ?_⟩
  obtain ⟨a, ha⟩ := hs s' h
  exact ⟨r • a, by rw [smul_comm (t ^ N), ← ha]; simp [smul_sub, smul_sum]⟩

/-- A family with one non-zero member has that member for its sum. -/
theorem hasAdicSum_single [DecidableEq ι] (i : ι) (x : M) :
    HasAdicSum t (Pi.single i x) x := fun N ↦
  ⟨{i}, fun s' h ↦ ⟨0, by simp [Finset.sum_pi_single', singleton_subset_iff.1 h]⟩⟩

theorem isAdicNull_single [DecidableEq ι] (i : ι) (x : M) : IsAdicNull t (Pi.single i x) :=
  fun N ↦ (Set.finite_singleton i).subset fun j hj ↦ by
    by_contra h
    exact hj ⟨0, by simp [Pi.single_eq_of_ne h]⟩

/-- Sums are unique when no non-zero element is divisible by every power of `t`. -/
theorem HasAdicSum.unique (h0 : ∀ x : M, (∀ N : ℕ, ∃ y, x = t ^ N • y) → x = 0)
    {f : ι → M} {x z : M} (hx : HasAdicSum t f x) (hz : HasAdicSum t f z) : x = z := by
  classical
  refine sub_eq_zero.1 (h0 _ fun N ↦ ?_)
  obtain ⟨s, hs⟩ := hx N
  obtain ⟨u, hu⟩ := hz N
  obtain ⟨a, ha⟩ := hs (s ∪ u) subset_union_left
  obtain ⟨b, hb⟩ := hu (s ∪ u) subset_union_right
  exact ⟨a - b, by rw [smul_sub, ← ha, ← hb]; abel⟩

/-- The sum of a reindexed family is the sum of the family. -/
theorem HasAdicSum.comp_equiv {κ : Type*} {f : ι → M} {x : M} (hf : HasAdicSum t f x)
    (e : κ ≃ ι) : HasAdicSum t (f ∘ e) x := fun N ↦ by
  obtain ⟨s, hs⟩ := hf N
  refine ⟨s.map e.symm.toEmbedding, fun s' h ↦ ?_⟩
  obtain ⟨a, ha⟩ := hs (s'.map e.toEmbedding) fun i hi ↦
    Finset.mem_map.2 ⟨e.symm i, h (Finset.mem_map.2 ⟨i, hi, rfl⟩), by simp⟩
  exact ⟨a, by simpa using ha⟩

end Canon
