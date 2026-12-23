/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# One direction for each cycle of a permutation with a reversal

A permutation `ν` of directed pieces together with a fixed-point-free involution `rev` that
conjugates `ν` to its inverse and never agrees with `ν` has a `ν`-stable set of pieces containing
exactly one of `d`, `rev d` for every `d`: one may choose a direction for each cycle.
-/

namespace Equiv.Perm

variable {D : Type*} (ν : Equiv.Perm D) (rev : D → D)

/-- A reversal that conjugates `ν` to its inverse carries the power `ν ^ k` to `ν ^ (-k)`. -/
theorem rev_zpow_apply (hrev : ∀ d, rev (rev d) = d) (hconj : ∀ d, rev (ν (rev (ν d))) = d)
    (k : ℤ) (d : D) : rev ((ν ^ k) d) = (ν ^ (-k)) (rev d) := by
  have h1 : ∀ e, rev (ν e) = ν⁻¹ (rev e) := by
    intro e
    rw [Equiv.Perm.eq_inv_iff_eq]
    have := congrArg rev (hconj e)
    rwa [hrev] at this
  have h2 : ∀ e, rev (ν⁻¹ e) = ν (rev e) := by
    intro e
    have h3 := h1 (ν⁻¹ e)
    have h4 : ν (ν⁻¹ e) = e := ν.apply_symm_apply e
    rw [h4, Equiv.Perm.eq_inv_iff_eq] at h3
    exact h3.symm
  induction k using Int.induction_on generalizing d with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, h1, neg_add, zpow_add, zpow_neg_one,
      Equiv.Perm.mul_apply]
  | pred n ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, h2, neg_sub, sub_neg_eq_add, add_comm,
      zpow_add_one, Equiv.Perm.mul_apply, neg_neg]

/-- No piece lies in the same cycle as its reverse. -/
theorem not_sameCycle_rev (hrev : ∀ d, rev (rev d) = d) (hconj : ∀ d, rev (ν (rev (ν d))) = d)
    (hfix : ∀ d, rev d ≠ d) (hodd : ∀ d, rev d ≠ ν d) (d : D) : ¬ ν.SameCycle d (rev d) := by
  have h1 : ∀ e, rev (ν e) = ν⁻¹ (rev e) := by
    intro e
    rw [Equiv.Perm.eq_inv_iff_eq]
    have := congrArg rev (hconj e)
    rwa [hrev] at this
  -- natural exponents
  have key : ∀ k : ℕ, ∀ e, (ν ^ k) e ≠ rev e := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro e he
      match k, ih, he with
      | 0, _, he => exact hfix e (by simpa using he.symm)
      | 1, _, he => exact hodd e (by simpa using he.symm)
      | (k + 2), ih, he =>
        refine ih k (by omega) (ν e) ?_
        have h2 : rev (ν e) = ν⁻¹ ((ν ^ (k + 2)) e) := by rw [he, h1]
        have h3 : ν⁻¹ (ν ((ν ^ k) (ν e))) = (ν ^ k) (ν e) := ν.symm_apply_apply _
        rw [h2, pow_succ', pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h3]
  rintro ⟨k, hk⟩
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact key n d (by simpa using hk)
  · refine key n (rev d) ?_
    rw [hrev]
    have := congrArg (ν ^ (n : ℤ)) hk
    rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.one_apply] at this
    simpa using this.symm

/-- **One direction for each cycle.**  Let `rev` be an involution without fixed points of the
set on which the permutation `ν` acts, conjugating `ν` to its inverse and such that `rev d` is
never `ν d`.  Then there is a set `P`, stable under `ν` and `ν⁻¹`, that contains exactly one of
`d` and `rev d` for every `d`. -/
theorem exists_section_of_reversal (hrev : ∀ d, rev (rev d) = d)
    (hconj : ∀ d, rev (ν (rev (ν d))) = d) (hfix : ∀ d, rev d ≠ d) (hodd : ∀ d, rev d ≠ ν d) :
    ∃ P : Set D, (∀ d, ν d ∈ P ↔ d ∈ P) ∧ ∀ d, rev d ∈ P ↔ d ∉ P := by
  classical
  have hmap : ∀ x y, ν.SameCycle x y → ν.SameCycle (rev x) (rev y) := by
    rintro x y ⟨k, rfl⟩
    exact ⟨-k, (rev_zpow_apply ν rev hrev hconj k x).symm⟩
  let r : D → D → Prop := fun x y => ν.SameCycle x y ∨ ν.SameCycle x (rev y)
  have hr : Equivalence r := by
    refine ⟨fun x => Or.inl (Equiv.Perm.SameCycle.refl _ _), ?_, ?_⟩
    · rintro x y (h | h)
      · exact Or.inl h.symm
      · refine Or.inr ?_
        have := hmap _ _ h.symm
        rwa [hrev] at this
    · rintro x y z (h | h) (h' | h')
      · exact Or.inl (h.trans h')
      · exact Or.inr (h.trans h')
      · exact Or.inr (h.trans (hmap _ _ h'))
      · refine Or.inl (h.trans ?_)
        have := hmap _ _ h'
        rwa [hrev] at this
  let s : Setoid D := ⟨r, hr⟩
  let rep : D → D := fun d => (Quotient.mk s d).out
  have hrep : ∀ d, r (rep d) d := fun d => Quotient.mk_out (s := s) d
  have hrep_eq : ∀ x y, r x y → rep x = rep y := by
    intro x y h
    show (Quotient.mk s x).out = (Quotient.mk s y).out
    rw [Quotient.sound (s := s) h]
  refine ⟨{d | ν.SameCycle (rep d) d}, fun d => ?_, fun d => ?_⟩
  · have h1 : rep (ν d) = rep d :=
      hrep_eq _ _ (Or.inl (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)))
    show ν.SameCycle (rep (ν d)) (ν d) ↔ ν.SameCycle (rep d) d
    rw [h1, Equiv.Perm.sameCycle_apply_right]
  · have h1 : rep (rev d) = rep d :=
      hrep_eq _ _ (Or.inr (Equiv.Perm.SameCycle.refl _ _))
    show ν.SameCycle (rep (rev d)) (rev d) ↔ ¬ ν.SameCycle (rep d) d
    rw [h1]
    constructor
    · intro h2 h3
      exact not_sameCycle_rev ν rev hrev hconj hfix hodd d (h3.symm.trans h2)
    · intro h2
      rcases hrep d with h3 | h3
      · exact absurd h3 h2
      · exact h3

end Equiv.Perm
