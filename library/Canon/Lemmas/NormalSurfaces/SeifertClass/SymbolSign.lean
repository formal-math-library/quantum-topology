/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normalised invariants that agree modulo the multiplicities

Two normalised lists of pairs that agree modulo the multiplicities, with equal Euler numbers,
are equal.

## Main results

* `NormalSurfaces.SeifertClass.eq_of_sign_pos`: the sign `1` gives equal invariants.

This file contains lemmas and auxiliary definitions only.
-/

open Finset

namespace NormalSurfaces.SeifertClass

variable {r r' : ℕ} {α : Fin r → ℕ} {α' : Fin r' → ℕ} {β : Fin r → ℤ} {β' : Fin r' → ℤ}
  {b b' : ℤ}

/-- A multiple of `n` strictly between `-n` and `n` is zero. -/
theorem eq_zero_of_dvd_of_lt {n x : ℤ} (h : n ∣ x) (h1 : -n < x) (h2 : x < n) : x = 0 := by
  obtain ⟨m, rfl⟩ := h
  have hn : 0 < n := by omega
  have h3 : m < 1 := lt_of_mul_lt_mul_left (by linarith) hn.le
  have h4 : -1 < m := lt_of_mul_lt_mul_left (by linarith) hn.le
  rw [show m = 0 by omega, mul_zero]

variable (σ : Fin r ≃ Fin r') (hα : ∀ i, α' (σ i) = α i)
  (hβ : ∀ i, 0 < β i ∧ β i < α i) (hβ' : ∀ j, 0 < β' j ∧ β' j < α' j)

include hα hβ hβ'

/-- **The sign `1`.** -/
theorem eq_of_sign_pos (hmod : ∀ i, (α i : ℤ) ∣ β' (σ i) - β i)
    (he : (b' : ℚ) + ∑ j, (β' j : ℚ) / α' j = b + ∑ i, (β i : ℚ) / α i) :
    b' = b ∧ univ.val.map (fun j => (α' j, β' j)) = univ.val.map fun i => (α i, β i) := by
  have hb : ∀ i, β' (σ i) = β i := fun i => by
    have h1 := hβ i
    have h2 := hβ' (σ i)
    rw [hα] at h2
    have := eq_zero_of_dvd_of_lt (hmod i) (by omega) (by omega)
    omega
  constructor
  · rw [← σ.sum_comp, sum_congr rfl fun i _ => by rw [hb, hα]] at he
    exact_mod_cast (show (b' : ℚ) = b by linarith)
  · rw [← Multiset.map_univ_val_equiv σ, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => by simp [hα, hb]

end NormalSurfaces.SeifertClass
