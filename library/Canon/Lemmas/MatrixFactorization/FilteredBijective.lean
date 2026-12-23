/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Abel

/-!
# Operators that are bijective on a complement up to a filtration

Let an operator `L` map a stable subspace `P` into the kernel of an idempotent `Q`, and let `L - E`
raise a finite filtration, where `E` kills the image of `Q` and `J` inverts it outside.  Then `L`
is bijective on the part of `P` that `Q` kills.

## Main definitions

* `MatrixFactorization.Perturbation.InverseUpTo`: the data.

## Main results

* `MatrixFactorization.Perturbation.InverseUpTo.eq_zero_of_apply_eq_zero`,
  `MatrixFactorization.Perturbation.InverseUpTo.exists_apply_eq`: the bijectivity.
-/

namespace MatrixFactorization.Perturbation

variable {K M : Type*} [Ring K] [AddCommGroup M] [Module K M]

/-- An inverse `J` of `E` outside the image of an idempotent `Q` on a stable subspace `P`, and a
finite filtration `G` raised by `L - E`. -/
structure InverseUpTo (L E J Q : M →ₗ[K] M) (P : Submodule K M) (G : ℕ → Submodule K M)
    (N : ℕ) : Prop where
  top : P ≤ G 0
  bot : G N = ⊥
  map_L : ∀ x ∈ P, L x ∈ P
  map_J : ∀ x ∈ P, J x ∈ P
  map_Q : ∀ x ∈ P, Q x ∈ P
  Q_Q : ∀ x, Q (Q x) = Q x
  Q_L : ∀ x ∈ P, Q (L x) = 0
  E_Q : ∀ x ∈ P, E (Q x) = 0
  E_J : ∀ x ∈ P, x - E (J x) = Q (x - E (J x))
  J_E : ∀ x ∈ P, x - J (E x) = Q (x - J (E x))
  J_filtration : ∀ j, ∀ x ∈ G j, J x ∈ G j
  Q_filtration : ∀ j, ∀ x ∈ G j, Q x ∈ G j
  raise : ∀ j, ∀ x ∈ G j, L x - E x ∈ G (j + 1)

namespace InverseUpTo

variable {L E J Q : M →ₗ[K] M} {P : Submodule K M} {G : ℕ → Submodule K M} {N : ℕ}
  (h : InverseUpTo L E J Q P G N)
include h

theorem eq_zero_of_apply_eq_zero {x : M} (hP : x ∈ P) (hQ : Q x = 0) (hL : L x = 0) : x = 0 := by
  suffices key : ∀ j, x ∈ G j by simpa [h.bot] using key N
  intro j
  induction j with
  | zero => exact h.top hP
  | succ j ih =>
    have hE : E x ∈ G (j + 1) := by simpa [hL] using neg_mem (h.raise j x ih)
    have h1 := h.J_E x hP
    rw [map_sub, hQ, zero_sub, sub_eq_iff_eq_add] at h1
    rw [h1, neg_add_eq_sub]
    exact sub_mem (h.J_filtration _ _ hE) (h.Q_filtration _ _ (h.J_filtration _ _ hE))

theorem exists_apply_eq {x : M} (hP : x ∈ P) (hQ : Q x = 0) : ∃ y ∈ P, Q y = 0 ∧ L y = x := by
  suffices key : ∀ d j, j + d = N → ∀ x ∈ P, Q x = 0 → x ∈ G j →
      ∃ y ∈ P, Q y = 0 ∧ L y = x from key N 0 (Nat.zero_add N) x hP hQ (h.top hP)
  intro d
  induction d with
  | zero =>
    intro j hj x _ _ hx
    obtain rfl : j = N := by omega
    rw [h.bot, Submodule.mem_bot] at hx
    exact ⟨0, zero_mem _, map_zero Q, by rw [map_zero, hx]⟩
  | succ d ih =>
    intro j hj x hP hQ hx
    set y := J x - Q (J x) with hy
    have hJ := h.map_J x hP
    have hyP : y ∈ P := sub_mem hJ (h.map_Q _ hJ)
    have hyQ : Q y = 0 := by rw [hy, map_sub, h.Q_Q, sub_self]
    have hyG : y ∈ G j :=
      sub_mem (h.J_filtration j x hx) (h.Q_filtration j _ (h.J_filtration j x hx))
    have hrP : x - L y ∈ P := sub_mem hP (h.map_L y hyP)
    have hrQ : Q (x - L y) = 0 := by rw [map_sub, hQ, h.Q_L y hyP, sub_zero]
    have hrG : x - L y ∈ G (j + 1) := by
      have hE : E y = E (J x) := by rw [hy, map_sub, h.E_Q _ hJ, sub_zero]
      have e : x - L y = Q (x - E (J x)) - (L y - E y) := by rw [← h.E_J x hP, hE]; abel
      have hr : x - E (J x) = Q (L y - E y) := by
        have h1 := congrArg Q e
        rw [hrQ, map_sub, h.Q_Q, eq_comm, sub_eq_zero] at h1
        exact (h.E_J x hP).trans h1
      rw [← h.E_J x hP, hr] at e
      have h0 : x - L y = -((L y - E y) - Q (L y - E y)) := e.trans (neg_sub _ _).symm
      rw [h0]
      exact neg_mem (sub_mem (h.raise j y hyG) (h.Q_filtration _ _ (h.raise j y hyG)))
    obtain ⟨y', hy'P, hy'Q, hy'⟩ := ih (j + 1) (by omega) _ hrP hrQ hrG
    exact ⟨y + y', add_mem hyP hy'P, by rw [map_add, hyQ, hy'Q, add_zero],
      by rw [map_add, hy', add_sub_cancel]⟩

end InverseUpTo

end MatrixFactorization.Perturbation
