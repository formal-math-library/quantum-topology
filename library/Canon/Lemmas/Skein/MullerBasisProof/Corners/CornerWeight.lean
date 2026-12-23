/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Weights and the corners of the fans

Let every vector `ν` have a number `y ν c` on every corner `c`, additively, and let the fan of
`p` be a set of corners, disjoint for different `p`, on which adding `v p` adds `2` while it
keeps the numbers on all other corners.  When `ν` has a number `≤ 0` on the fan of every `p` of
a list `L` and non-negative numbers elsewhere, the list and the vector can be read off the
weight `ν - v p₁ - ⋯ - v pₗ`.  In the reduced stated skein algebra `ν` gives the edge numbers of
the components with the states `+` of a diagram of Müller's basis and `L` the boundary punctures
of its corner arcs with the states `-`, and the weight is the degree of the class of the diagram.

## Main statements

* `Skein.eq_and_perm_of_cornerWeight_eq`: the weight determines the vector and the list.
* `Skein.sum_toNat_sub_lt`: cancelling a fan whose numbers are positive decreases their total.
-/

namespace Skein

variable {V C P : Type*} [AddCommGroup V] {y : V →+ C → ℤ} {fan : P → Set C} {v : P → V}

/-- The numbers of the sum of a list of shifts. -/
theorem apply_sum_map_shift [DecidableEq P] (hv : ∀ p, ∀ c ∈ fan p, y (v p) c = 2)
    (hv' : ∀ p q, p ≠ q → ∀ c ∈ fan p, y (v q) c = 0) {p : P} {c : C} (hc : c ∈ fan p)
    (L : List P) : y (L.map v).sum c = 2 * L.count p := by
  induction L with
  | nil => simp
  | cons q L ih =>
    rw [List.map_cons, List.sum_cons, map_add, Pi.add_apply, ih, List.count_cons]
    by_cases hq : q = p
    · subst hq
      rw [hv q c hc, if_pos (beq_self_eq_true q)]
      push_cast
      omega
    · rw [hv' p q (Ne.symm hq) c hc, if_neg (by simpa using hq)]
      simp

/-- **The weight determines the vector and the list.** -/
theorem eq_and_perm_of_cornerWeight_eq (hv : ∀ p, ∀ c ∈ fan p, y (v p) c = 2)
    (hv' : ∀ p q, p ≠ q → ∀ c ∈ fan p, y (v q) c = 0) {ν ν' : V} {L L' : List P}
    (hν : ∀ c, 0 ≤ y ν c) (hν' : ∀ c, 0 ≤ y ν' c) (hL : ∀ p ∈ L, ∃ c ∈ fan p, y ν c ≤ 0)
    (hL' : ∀ p ∈ L', ∃ c ∈ fan p, y ν' c ≤ 0) (h : ν - (L.map v).sum = ν' - (L'.map v).sum) :
    ν = ν' ∧ L.Perm L' := by
  classical
  have key : ∀ {ν ν' : V} {L L' : List P}, (∀ c, 0 ≤ y ν' c) →
      (∀ p ∈ L, ∃ c ∈ fan p, y ν c ≤ 0) → ν - (L.map v).sum = ν' - (L'.map v).sum →
      ∀ p, L.count p ≤ L'.count p := by
    intro ν ν' L L' hν' hL h p
    by_cases hp : p ∈ L
    · obtain ⟨c, hc, hc0⟩ := hL p hp
      have h1 := congrFun (congrArg y h) c
      rw [map_sub, map_sub, Pi.sub_apply, Pi.sub_apply, apply_sum_map_shift hv hv' hc,
        apply_sum_map_shift hv hv' hc] at h1
      have := hν' c
      omega
    · rw [List.count_eq_zero_of_not_mem hp]
      exact Nat.zero_le _
  have hperm : L.Perm L' :=
    List.perm_iff_count.2 fun p => le_antisymm (key hν' hL h p) (key hν hL' h.symm p)
  refine ⟨?_, hperm⟩
  rw [(hperm.map v).sum_eq] at h
  exact sub_left_injective h

/-- Cancelling a fan whose numbers are positive decreases the total of the numbers. -/
theorem sum_toNat_sub_lt [Fintype C] (hv : ∀ p, ∀ c ∈ fan p, y (v p) c = 2) {p : P}
    (hv0 : ∀ c ∉ fan p, y (v p) c = 0) (hne : (fan p).Nonempty) {ν : V}
    (h : ∀ c ∈ fan p, 0 < y ν c) :
    ∑ c, (y (ν - v p) c).toNat < ∑ c, (y ν c).toNat := by
  obtain ⟨c₀, hc₀⟩ := hne
  refine Finset.sum_lt_sum (fun c _ => ?_) ⟨c₀, Finset.mem_univ _, ?_⟩
  · rw [map_sub, Pi.sub_apply]
    by_cases hc : c ∈ fan p
    · rw [hv p c hc]
      omega
    · rw [hv0 c hc, sub_zero]
  · rw [map_sub, Pi.sub_apply, hv p c₀ hc₀]
    have := h c₀ hc₀
    omega

end Skein
