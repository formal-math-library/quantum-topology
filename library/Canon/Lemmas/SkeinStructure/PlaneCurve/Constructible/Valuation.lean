/-
Valuations on lattices of sets extend to combinations of indicators.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Tactic.LinearCombination

/-!
# Valuations on lattices of sets

An integer function on a lattice of sets with `v ∅ = 0` and `v (A ∪ B) + v (A ∩ B) = v A + v B`
takes equal values on two combinations of members with equal indicator functions.

## Main results

* `SkeinStructure.Constructible.sum_eq_zero_of_valuation`: the extension theorem.
-/

open Set

namespace SkeinStructure.Constructible

variable {α : Type*} {L : Set α → Prop} {v : Set α → ℤ}

/-- On the difference of two members, a vanishing combination of indicators and a constant has
vanishing value. -/
theorem sum_eq_zero_of_valuation_on_diff (hunion : ∀ A B, L A → L B → L (A ∪ B))
    (hinter : ∀ A B, L A → L B → L (A ∩ B))
    (hv : ∀ A B, L A → L B → v (A ∪ B) + v (A ∩ B) = v A + v B) {ι : Type*} (J : Finset ι)
    (A : ι → Set α) (hA : ∀ i ∈ J, L (A i)) (c : ι → ℤ) :
    ∀ (d : ℤ) (B C : Set α), L B → L C → C ⊆ B →
      (∀ x ∈ B \ C, ∑ i ∈ J, c i * (A i).indicator 1 x + d = 0) →
      ∑ i ∈ J, c i * (v (A i ∩ B) - v (A i ∩ C)) + d * (v B - v C) = 0 := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    intro d B C _ _ hCB h
    by_cases hne : (B \ C).Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hd : d = 0 := by simpa using h x hx
      simp [hd]
    · have : B = C := (sdiff_eq_empty.1 (not_nonempty_iff_eq_empty.1 hne)).antisymm hCB
      simp [this]
  | insert a J ha ih =>
    intro d B C hB hC hCB h
    have hAa := hA a (Finset.mem_insert_self a J)
    have hAJ : ∀ i ∈ J, L (A i) := fun i hi => hA i (Finset.mem_insert_of_mem hi)
    have hout := ih hAJ d B (C ∪ B ∩ A a) hB (hunion _ _ hC (hinter _ _ hB hAa))
      (union_subset hCB inter_subset_left) fun x ⟨hxB, hx⟩ => by
        have hxa : x ∉ A a := fun hxa => hx (Or.inr ⟨hxB, hxa⟩)
        have := h x ⟨hxB, fun hxC => hx (Or.inl hxC)⟩
        rwa [Finset.sum_insert ha, indicator_of_notMem hxa, mul_zero, zero_add] at this
    have hin := ih hAJ (d + c a) (B ∩ A a) (C ∩ A a) (hinter _ _ hB hAa) (hinter _ _ hC hAa)
      (inter_subset_inter_left _ hCB) fun x ⟨⟨hxB, hxa⟩, hx⟩ => by
        have := h x ⟨hxB, fun hxC => hx ⟨hxC, hxa⟩⟩
        rw [Finset.sum_insert ha, indicator_of_mem hxa, Pi.one_apply, mul_one] at this
        linear_combination this
    have hsplit : ∀ T, L T → v (T ∩ (C ∪ B ∩ A a)) + v (T ∩ (C ∩ A a)) =
        v (T ∩ C) + v (T ∩ (B ∩ A a)) := by
      intro T hT
      have e₁ : T ∩ (C ∪ B ∩ A a) = T ∩ C ∪ T ∩ (B ∩ A a) := inter_union_distrib_left ..
      have e₂ : T ∩ (C ∩ A a) = T ∩ C ∩ (T ∩ (B ∩ A a)) := by
        ext x
        exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨⟨h₁, h₂⟩, h₁, hCB h₂, h₃⟩,
          fun ⟨⟨h₁, h₂⟩, _, _, h₃⟩ => ⟨h₁, h₂, h₃⟩⟩
      rw [e₁, e₂]
      exact hv _ _ (hinter _ _ hT hC) (hinter _ _ hT (hinter _ _ hB hAa))
    have hwhole : v (C ∪ B ∩ A a) + v (C ∩ A a) = v C + v (B ∩ A a) := by
      rw [show C ∩ A a = C ∩ (B ∩ A a) by rw [← inter_assoc, inter_eq_self_of_subset_left hCB]]
      exact hv _ _ hC (hinter _ _ hB hAa)
    have hsum : ∑ i ∈ J, c i * (v (A i ∩ B) - v (A i ∩ C)) =
        (∑ i ∈ J, c i * (v (A i ∩ B) - v (A i ∩ (C ∪ B ∩ A a)))) +
          ∑ i ∈ J, c i * (v (A i ∩ (B ∩ A a)) - v (A i ∩ (C ∩ A a))) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi => by linear_combination c i * hsplit _ (hAJ i hi)
    rw [Finset.sum_insert ha, inter_comm (A a) B, inter_comm (A a) C, hsum]
    linear_combination hout + hin + d * hwhole

/-- A combination of members whose indicators cancel has value zero. -/
theorem sum_eq_zero_of_valuation (huniv : L univ) (hempty : L ∅) (hv₀ : v ∅ = 0)
    (hunion : ∀ A B, L A → L B → L (A ∪ B)) (hinter : ∀ A B, L A → L B → L (A ∩ B))
    (hv : ∀ A B, L A → L B → v (A ∪ B) + v (A ∩ B) = v A + v B) {ι : Type*} (J : Finset ι)
    (A : ι → Set α) (hA : ∀ i ∈ J, L (A i)) (c : ι → ℤ)
    (h : ∀ x, ∑ i ∈ J, c i * (A i).indicator 1 x = 0) : ∑ i ∈ J, c i * v (A i) = 0 := by
  simpa [hv₀] using sum_eq_zero_of_valuation_on_diff hunion hinter hv J A hA c 0 univ ∅ huniv
    hempty (empty_subset _) fun x _ => by simpa using h x

end SkeinStructure.Constructible
