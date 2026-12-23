import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Finset.Powerset

/-!
# Alternating sums over subsets

For a function `g` on finite sets the alternating sums `f S = ∑_{T ⊆ S} (-1) ^ |S \ T| g T` have
`∑_{S ⊆ U} f S = g U`, and are the only such function. So those of a pointwise product are the
sums, over the pairs with union `S`, of the products of those of the factors.

## Main definitions

* `Canon.subsetDefect`: the alternating sum.
-/

namespace Canon

open Finset

variable {ι : Type*} [DecidableEq ι] {M : Type*} [AddCommGroup M]

/-- The alternating sum `∑_{T ⊆ S} (-1) ^ |S \ T| g T`. -/
def subsetDefect (g : Finset ι → M) (S : Finset ι) : M :=
  ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S \ T).card • g T

@[simp]
theorem subsetDefect_empty (g : Finset ι → M) : subsetDefect g ∅ = g ∅ := by
  simp [subsetDefect]

theorem subsetDefect_congr {g g' : Finset ι → M} {S : Finset ι} (h : ∀ T ⊆ S, g T = g' T) :
    subsetDefect g S = subsetDefect g' S :=
  sum_congr rfl fun T hT ↦ by rw [h T (mem_powerset.1 hT)]

theorem subsetDefect_add (g g' : Finset ι → M) (S : Finset ι) :
    subsetDefect (fun T ↦ g T + g' T) S = subsetDefect g S + subsetDefect g' S := by
  simp [subsetDefect, smul_add, sum_add_distrib]

theorem subsetDefect_sub (g g' : Finset ι → M) (S : Finset ι) :
    subsetDefect (fun T ↦ g T - g' T) S = subsetDefect g S - subsetDefect g' S := by
  simp [subsetDefect, smul_sub, sum_sub_distrib]

/-- Adding an element takes the difference. -/
theorem subsetDefect_insert (g : Finset ι → M) {a : ι} {S : Finset ι} (ha : a ∉ S) :
    subsetDefect g (insert a S) = subsetDefect (fun T ↦ g (insert a T) - g T) S := by
  rw [subsetDefect, subsetDefect, sum_powerset_insert ha, add_comm, ← sum_add_distrib]
  refine sum_congr rfl fun T hT ↦ ?_
  have haT : a ∉ T := fun h ↦ ha (mem_powerset.1 hT h)
  rw [show insert a S \ T = insert a (S \ T) from insert_sdiff_of_notMem _ haT,
    card_insert_of_notMem (fun h ↦ ha (mem_sdiff.1 h).1), pow_succ, mul_neg, mul_one, neg_smul,
    show insert a S \ insert a T = S \ T by ext b; simp; grind, smul_sub, sub_eq_add_neg]

/-- A constant has no alternating sum over a non-empty set. -/
theorem subsetDefect_const (c : M) (S : Finset ι) :
    subsetDefect (fun _ ↦ c) S = if S = ∅ then c else 0 := by
  induction S using Finset.induction generalizing c with
  | empty => simp
  | insert a S ha ih => simp [subsetDefect_insert _ ha, ih]

/-- The alternating sums over the subsets of `U` add up to the value at `U`. -/
theorem sum_powerset_subsetDefect (g : Finset ι → M) (U : Finset ι) :
    ∑ S ∈ U.powerset, subsetDefect g S = g U := by
  induction U using Finset.induction generalizing g with
  | empty => simp
  | insert a U ha ih =>
    rw [sum_powerset_insert ha, ← sum_add_distrib]
    calc ∑ S ∈ U.powerset, (subsetDefect g S + subsetDefect g (insert a S))
        = ∑ S ∈ U.powerset, subsetDefect (fun T ↦ g (insert a T)) S :=
          sum_congr rfl fun S hS ↦ by
            rw [subsetDefect_insert g fun h ↦ ha (mem_powerset.1 hS h), subsetDefect_sub]; abel
      _ = g (insert a U) := ih fun T ↦ g (insert a T)

/-- The alternating sums are the only function with these sums over subsets. -/
theorem subsetDefect_eq_of_sum_powerset {g f : Finset ι → M} {S : Finset ι}
    (h : ∀ U ⊆ S, ∑ T ∈ U.powerset, f T = g U) : subsetDefect g S = f S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    have hsplit : ∀ F : Finset ι → M,
        ∑ T ∈ S.powerset, F T = F S + ∑ T ∈ S.ssubsets, F T := fun F ↦
      (add_sum_erase _ _ (mem_powerset.2 subset_rfl)).symm
    have := (sum_powerset_subsetDefect g S).trans (h S subset_rfl).symm
    rw [hsplit, hsplit, sum_congr rfl fun T hT ↦ ih T (mem_ssubsets.1 hT) fun U hU ↦
      h U (hU.trans (mem_ssubsets.1 hT).1)] at this
    exact add_right_cancel this

variable {R : Type*} [Ring R]

/-- A constant factor comes out of the alternating sums. -/
theorem subsetDefect_const_mul (c : R) (g : Finset ι → R) (S : Finset ι) :
    subsetDefect (fun T ↦ c * g T) S = c * subsetDefect g S := by
  rw [subsetDefect, subsetDefect, mul_sum]
  exact sum_congr rfl fun T _ ↦ (mul_smul_comm _ _ _).symm

/-- The alternating sums of a product. -/
theorem subsetDefect_mul (g g' : Finset ι → R) (S : Finset ι) :
    subsetDefect (fun T ↦ g T * g' T) S =
      ∑ p ∈ (S.powerset ×ˢ S.powerset).filter (fun p ↦ p.1 ∪ p.2 = S),
        subsetDefect g p.1 * subsetDefect g' p.2 := by
  refine subsetDefect_eq_of_sum_powerset
    (f := fun T ↦ ∑ p ∈ (T.powerset ×ˢ T.powerset).filter (fun p ↦ p.1 ∪ p.2 = T),
      subsetDefect g p.1 * subsetDefect g' p.2) fun U _ ↦ ?_
  rw [← sum_powerset_subsetDefect g U, ← sum_powerset_subsetDefect g' U, sum_mul_sum,
    ← sum_product' (s := U.powerset) (t := U.powerset),
    ← sum_fiberwise_of_maps_to (g := fun p : Finset ι × Finset ι ↦ p.1 ∪ p.2) (t := U.powerset)
      fun p hp ↦ by simp only [mem_product, mem_powerset] at hp ⊢; exact union_subset hp.1 hp.2]
  refine sum_congr rfl fun T hT ↦ sum_congr ?_ fun p _ ↦ rfl
  ext p
  simp only [mem_filter, mem_product, mem_powerset] at hT ⊢
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨⟨h₁.trans hT, h₂.trans hT⟩, h₃⟩
  · rintro ⟨-, rfl⟩
    exact ⟨⟨subset_union_left, subset_union_right⟩, rfl⟩

end Canon
