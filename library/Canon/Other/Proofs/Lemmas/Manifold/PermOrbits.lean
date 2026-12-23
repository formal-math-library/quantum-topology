import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Fintype.Quotient

/-!
# The number of orbits of a permutation and its sign
-/

namespace Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The number of orbits of a permutation is the number of its cycles plus the number of its
fixed points. -/
theorem card_quotient_sameCycle (f : Perm α) :
    Nat.card (Quotient (SameCycle.setoid f)) =
      f.cycleFactorsFinset.card + (Fintype.card α - f.support.card) := by
  classical
  let F : Quotient (SameCycle.setoid f) → f.cycleFactorsFinset ⊕ {x // x ∉ f.support} :=
    Quotient.lift
      (fun x => if h : x ∈ f.support then
          Sum.inl ⟨f.cycleOf x, cycleOf_mem_cycleFactorsFinset_iff.mpr h⟩
        else Sum.inr ⟨x, h⟩)
      (fun x y hxy => by
        have hs : x ∈ f.support ↔ y ∈ f.support := by
          obtain ⟨i, hi⟩ := id hxy
          exact hi ▸ zpow_apply_mem_support.symm
        by_cases hx : x ∈ f.support
        · simp [hx, hs.mp hx, SameCycle.cycleOf_eq hxy]
        · have hy : y ∉ f.support := fun h => hx (hs.mpr h)
          simp only [dif_neg hx, dif_neg hy, Sum.inr.injEq, Subtype.mk.injEq]
          exact SameCycle.eq_of_left hxy (notMem_support.mp hx))
  have hF : Function.Bijective F := by
    constructor
    · intro a b
      induction a using Quotient.inductionOn with | _ x
      induction b using Quotient.inductionOn with | _ y
      intro hxy
      refine Quotient.sound ?_
      simp only [F, Quotient.lift_mk] at hxy
      by_cases hx : x ∈ f.support <;> by_cases hy : y ∈ f.support <;>
        simp only [dif_pos, dif_neg, hx, hy, not_false_eq_true, Sum.inl.injEq, Sum.inr.injEq,
          Subtype.mk.injEq, reduceCtorEq] at hxy
      · exact (sameCycle_iff_cycleOf_eq_of_mem_support hx hy).mpr hxy
      · exact hxy ▸ SameCycle.refl f x
    · rintro (⟨c, hc⟩ | ⟨x, hx⟩)
      · obtain ⟨x, hx⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
        refine ⟨Quotient.mk _ x, ?_⟩
        simp only [F, Quotient.lift_mk, dif_pos (mem_cycleFactorsFinset_support_le hc hx),
          Sum.inl.injEq, Subtype.mk.injEq]
        exact (cycle_is_cycleOf hx hc).symm
      · exact ⟨Quotient.mk _ x, by simp [F, hx]⟩
  rw [Nat.card_eq_of_bijective F hF, Nat.card_sum, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_coe]

/-- The sign of a permutation is `(-1)` to the number of points plus the number of orbits. -/
theorem sign_eq_neg_one_pow_card_quotient (f : Perm α) :
    sign f = (-1) ^ (Fintype.card α + Nat.card (Quotient (SameCycle.setoid f))) := by
  rw [sign_of_cycleType, sum_cycleType, card_quotient_sameCycle, cycleType_def,
    Multiset.card_map, Finset.card_val]
  obtain ⟨k, hk⟩ := Nat.le.dest (Finset.card_le_univ f.support)
  rw [← hk, Nat.add_sub_cancel_left]
  rw [show f.support.card + k + (f.cycleFactorsFinset.card + k) =
    f.support.card + f.cycleFactorsFinset.card + 2 * k by ring]
  simp [pow_add, pow_mul]

end Equiv.Perm
