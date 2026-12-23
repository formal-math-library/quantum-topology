import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Data.Nat.Choose.Sum

/-!
# Alternating sums of products over switched letters

In a ring filtered by additive subgroups `J 0`, `J 1`, … with `J a * J b ⊆ J (a + b)`, take a list
of letters with two values in `J 0` whose difference lies in `J 1`, each letter governed by at
most one switch. The alternating sum of the products over all subsets of a set `S` of switches
lies in `J` of the number of switches.
-/

namespace Canon.FiniteType

variable {A : Type*} [Ring A] {ι : Type*} [DecidableEq ι]

/-- The product of the letters when the switches in `U` are thrown. -/
def switchedProd (l : List (Option ι × (Bool → A))) (U : Finset ι) : A :=
  (l.map fun g => g.2 (g.1.elim false fun p => decide (p ∈ U))).prod

variable (J : ℕ → AddSubgroup A) (hone : 1 ∈ J 0)
  (hmul : ∀ a b, ∀ x ∈ J a, ∀ y ∈ J b, x * y ∈ J (a + b))

include hone hmul in
/-- The alternating sum of the switched products lies as deep as there are switches. -/
theorem sum_powerset_switchedProd_mem :
    ∀ (l : List (Option ι × (Bool → A))), (∀ g ∈ l, ∀ b, g.2 b ∈ J 0) →
      (∀ g ∈ l, g.2 false - g.2 true ∈ J 1) → ∀ S U₀ : Finset ι, Disjoint S U₀ →
        ∑ U ∈ S.powerset, (-1 : ℤ) ^ U.card • switchedProd l (U₀ ∪ U) ∈ J S.card
  | [], _, _, S, _, _ => by
    simp only [switchedProd, List.map_nil, List.prod_nil, ← Finset.sum_smul]
    rw [Finset.sum_powerset_neg_one_pow_card]
    split_ifs with h
    · subst h; simpa using hone
    · simp [zero_mem]
  | (o, g) :: l, h0, h1, S, U₀, hd => by
    have hl0 : ∀ g ∈ l, ∀ b, g.2 b ∈ J 0 := fun x hx => h0 x (List.mem_cons_of_mem _ hx)
    have hl1 : ∀ g ∈ l, g.2 false - g.2 true ∈ J 1 := fun x hx => h1 x (List.mem_cons_of_mem _ hx)
    have ih := sum_powerset_switchedProd_mem l hl0 hl1
    have hcons : ∀ U, switchedProd ((o, g) :: l) U =
        g (o.elim false fun p => decide (p ∈ U)) * switchedProd l U := fun U => by
      simp [switchedProd]
    by_cases hS : ∃ p ∈ o, p ∈ S
    · obtain ⟨p, hp, hpS⟩ := hS
      obtain rfl := Option.mem_def.1 hp
      obtain ⟨T, hpT, rfl⟩ : ∃ T, p ∉ T ∧ S = insert p T :=
        ⟨S.erase p, S.notMem_erase p, (Finset.insert_erase hpS).symm⟩
      obtain ⟨hpU, hTU⟩ := Finset.disjoint_insert_left.1 hd
      have hins : ∀ U, U₀ ∪ insert p U = insert p U₀ ∪ U := fun U => by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      have hsplit : ∀ F : Finset ι → A,
          ∑ U ∈ (insert p T).powerset, (-1 : ℤ) ^ U.card • F (U₀ ∪ U) =
            (∑ U ∈ T.powerset, (-1 : ℤ) ^ U.card • F (U₀ ∪ U)) -
              ∑ U ∈ T.powerset, (-1 : ℤ) ^ U.card • F (insert p U₀ ∪ U) := fun F => by
        rw [Finset.sum_powerset_insert hpT, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        refine congrArg₂ _ rfl (Finset.sum_congr rfl fun U hU => ?_)
        rw [Finset.card_insert_of_notMem fun h => hpT (Finset.mem_powerset.1 hU h), pow_succ,
          mul_neg_one, neg_smul, hins]
      have hsum := ih (insert p T) U₀ hd
      rw [hsplit] at hsum ⊢
      have hoff : ∀ U ∈ T.powerset, switchedProd ((some p, g) :: l) (U₀ ∪ U) =
          g false * switchedProd l (U₀ ∪ U) := fun U hU => by
        rw [hcons]
        have hpU' : p ∉ U := fun h => hpT (Finset.mem_powerset.1 hU h)
        simp [hpU, hpU']
      have hon : ∀ U ∈ T.powerset, switchedProd ((some p, g) :: l) (insert p U₀ ∪ U) =
          g true * switchedProd l (insert p U₀ ∪ U) := fun U _ => by
        rw [hcons]
        simp
      rw [Finset.sum_congr rfl fun U hU => congrArg ((-1 : ℤ) ^ U.card • ·) (hoff U hU),
        Finset.sum_congr rfl fun U hU => congrArg ((-1 : ℤ) ^ U.card • ·) (hon U hU)]
      simp only [← mul_smul_comm, ← Finset.mul_sum]
      set A₀ := ∑ U ∈ T.powerset, (-1 : ℤ) ^ U.card • switchedProd l (U₀ ∪ U)
      set A₁ := ∑ U ∈ T.powerset, (-1 : ℤ) ^ U.card • switchedProd l (insert p U₀ ∪ U)
      rw [show g false * A₀ - g true * A₁ = (g false - g true) * A₁ + g false * (A₀ - A₁) by
        rw [sub_mul, mul_sub]; abel]
      refine add_mem ?_ ?_
      · have := hmul 1 T.card _ (h1 _ List.mem_cons_self) _
          (ih T (insert p U₀) (Finset.disjoint_insert_right.2 ⟨hpT, hTU⟩))
        rwa [add_comm, ← Finset.card_insert_of_notMem hpT] at this
      · simpa using hmul 0 _ _ (h0 _ List.mem_cons_self false) _ hsum
    · push Not at hS
      have hc : ∀ U ∈ S.powerset, switchedProd ((o, g) :: l) (U₀ ∪ U) =
          g (o.elim false fun p => decide (p ∈ U₀)) * switchedProd l (U₀ ∪ U) := fun U hU => by
        rw [hcons]
        cases o with
        | none => rfl
        | some p =>
          have : p ∉ U := fun h => hS p rfl (Finset.mem_powerset.1 hU h)
          simp [this]
      rw [Finset.sum_congr rfl fun U hU => congrArg ((-1 : ℤ) ^ U.card • ·) (hc U hU)]
      simp only [← mul_smul_comm, ← Finset.mul_sum]
      simpa using hmul 0 _ _ (h0 _ List.mem_cons_self _) _ (ih S U₀ hd)

end Canon.FiniteType
