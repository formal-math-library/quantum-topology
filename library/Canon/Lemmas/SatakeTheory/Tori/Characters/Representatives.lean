import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Max
import Mathlib.Data.Setoid.Basic

/-!
# Functions on the classes of an equivalence relation

Functions on a finite linearly ordered set that vanish at all elements but the least of every class
of an equivalence relation are the functions on the set of classes.

## Main definitions and results

* `SatakeTheory.Tori.leastSupported r`: the functions, with `SatakeTheory.Tori.leastSupported_anti`;
* `SatakeTheory.Tori.bijective_sum_class`: summation over the classes is a bijection.
-/

namespace SatakeTheory.Tori

variable {J : Type*} [LinearOrder J] {Λ : Type*} [AddCommMonoid Λ]

/-- The functions that vanish at all elements but the least of every class. -/
def leastSupported (r : Setoid J) : Set (J → Λ) := {l | ∀ i j, r i j → i < j → l j = 0}

/-- A larger relation has fewer functions. -/
theorem leastSupported_anti {r s : Setoid J} (h : r ≤ s) :
    (leastSupported s : Set (J → Λ)) ⊆ leastSupported r :=
  fun _ hl i j hij => hl i j (h hij)

variable [Fintype J]

/-- Every class has a least element. -/
theorem exists_least (r : Setoid J) (c : Quotient r) :
    ∃ i, Quotient.mk r i = c ∧ ∀ j, r i j → i ≤ j := by
  classical
  obtain ⟨j, rfl⟩ := Quotient.exists_rep c
  have h : (Finset.univ.filter fun i => r i j).Nonempty := ⟨j, by simp⟩
  obtain ⟨-, hi⟩ := Finset.mem_filter.1 (Finset.min'_mem _ h)
  exact ⟨_, Quotient.sound hi, fun j' hj' =>
    Finset.min'_le (Finset.univ.filter fun i => r i j) j'
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, r.trans' (r.symm' hj') hi⟩)⟩

/-- **Summation over the classes is a bijection** from these functions to those on the classes. -/
theorem bijective_sum_class (r : Setoid J) [DecidableEq (Quotient r)] :
    Function.Bijective fun (l : (leastSupported r : Set (J → Λ))) (c : Quotient r) =>
      ∑ i with Quotient.mk r i = c, l.1 i := by
  classical
  choose m hm hm' using exists_least r
  have hs : ∀ (l : (leastSupported r : Set (J → Λ))) c,
      ∑ i with Quotient.mk r i = c, l.1 i = l.1 (m c) := fun l c => by
    refine Finset.sum_eq_single_of_mem (m c) (by simp [hm]) fun j hj hne => ?_
    have hj' : r (m c) j := Quotient.exact ((hm c).trans (Finset.mem_filter.1 hj).2.symm)
    exact l.2 _ _ hj' ((hm' c j hj').lt_of_ne hne.symm)
  simp only [hs]
  refine ⟨fun l l' h => Subtype.ext (funext fun j => ?_), fun f => ⟨⟨fun j =>
    if j = m (Quotient.mk r j) then f (Quotient.mk r j) else 0, fun i j hij hlt => if_neg ?_⟩, ?_⟩⟩
  · have hj : r (m (Quotient.mk r j)) j := Quotient.exact (hm _)
    rcases (hm' _ j hj).eq_or_lt with e | hlt
    · rw [← e]
      exact congrFun h _
    · rw [l.2 _ _ hj hlt, l'.2 _ _ hj hlt]
  · intro e
    have hi : r (m (Quotient.mk r j)) i := Quotient.exact ((hm _).trans (Quotient.sound hij).symm)
    exact absurd (hm' _ i hi) (not_le.2 (e ▸ hlt))
  · funext c
    simp [hm]

end SatakeTheory.Tori
