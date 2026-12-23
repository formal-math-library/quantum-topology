/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group

/-!
# The cone points from the group

In an orbifold group every element of finite order is a conjugate of a power of one of the cone
generators, and powers of different cone generators are conjugate only when trivial. An
isomorphism of two such groups therefore pairs the cones, keeping the orders, and carries each
cone generator to a conjugate of a power of its partner.

## Main results

* `NormalSurfaces.SeifertClass.IsConeTorsion.exists_coneEquiv`: the pairing.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces.SeifertClass

variable {Q Q' : Type*} [Group Q] [Group Q'] {r r' : ℕ}

/-- The torsion of a group with cone generators `c i` of orders `α i`. -/
structure IsConeTorsion (c : Fin r → Q) (α : Fin r → ℕ) : Prop where
  /-- The orders are at least two. -/
  two_le : ∀ i, 2 ≤ α i
  /-- The cone generators have these orders. -/
  orderOf_eq : ∀ i, orderOf (c i) = α i
  /-- An element of finite order is a conjugate of a power of a cone generator. -/
  exists_conj : ∀ x, IsOfFinOrder x → x ≠ 1 → ∃ i g, ∃ k : ℤ, x = g * c i ^ k * g⁻¹
  /-- Powers of different cone generators are conjugate only when trivial. -/
  eq_of_conj : ∀ i j g (k l : ℤ), g * c i ^ k * g⁻¹ = c j ^ l → c j ^ l ≠ 1 → i = j

namespace IsConeTorsion

variable {c : Fin r → Q} {α : Fin r → ℕ} {c' : Fin r' → Q'} {α' : Fin r' → ℕ}

/-- A cone generator has finite order. -/
theorem isOfFinOrder (h : IsConeTorsion c α) (i : Fin r) : IsOfFinOrder (c i) :=
  orderOf_pos_iff.1 (by rw [h.orderOf_eq]; have := h.two_le i; omega)

/-- A cone generator is not trivial. -/
theorem ne_one (h : IsConeTorsion c α) (i : Fin r) : c i ≠ 1 := fun e => by
  have := h.two_le i
  rw [← h.orderOf_eq i, e, orderOf_one] at this
  omega

/-- **The pairing of the cones.** -/
theorem exists_coneEquiv (h : IsConeTorsion c α) (h' : IsConeTorsion c' α') (φ : Q ≃* Q') :
    ∃ (σ : Fin r ≃ Fin r') (g : Fin r → Q') (k : Fin r → ℤ) (g' : Fin r' → Q) (k' : Fin r' → ℤ),
      (∀ i, α' (σ i) = α i) ∧ (∀ i, φ (c i) = g i * c' (σ i) ^ k i * (g i)⁻¹) ∧
      ∀ j, φ.symm (c' j) = g' j * c (σ.symm j) ^ k' j * (g' j)⁻¹ := by
  have hf : ∀ i, ∃ j g, ∃ k : ℤ, φ (c i) = g * c' j ^ k * g⁻¹ := fun i =>
    h'.exists_conj _ (φ.toMonoidHom.isOfFinOrder (h.isOfFinOrder i))
      (by simpa using h.ne_one i)
  have hb : ∀ j, ∃ i g, ∃ k : ℤ, φ.symm (c' j) = g * c i ^ k * g⁻¹ := fun j =>
    h.exists_conj _ (φ.symm.toMonoidHom.isOfFinOrder (h'.isOfFinOrder j))
      (by simpa using h'.ne_one j)
  choose σ g k hσ using hf
  choose τ g' k' hτ using hb
  have left : ∀ i, τ (σ i) = i := fun i => by
    have e : φ.symm (g i) * (g' (σ i) * c (τ (σ i)) ^ k' (σ i) * (g' (σ i))⁻¹) ^ k i *
        (φ.symm (g i))⁻¹ = c i ^ (1 : ℤ) := by
      rw [← hτ, ← map_zpow, ← map_inv, ← map_mul, ← map_mul, ← hσ]
      simp
    rw [conj_zpow, ← zpow_mul] at e
    refine h.eq_of_conj _ _ (φ.symm (g i) * g' (σ i)) (k' (σ i) * k i) 1 ?_ (by
      simpa using h.ne_one i)
    rw [← e]
    group
  have right : ∀ j, σ (τ j) = j := fun j => by
    have e : φ (g' j) * (g (τ j) * c' (σ (τ j)) ^ k (τ j) * (g (τ j))⁻¹) ^ k' j *
        (φ (g' j))⁻¹ = c' j ^ (1 : ℤ) := by
      rw [← hσ, ← map_zpow, ← map_inv, ← map_mul, ← map_mul, ← hτ]
      simp
    rw [conj_zpow, ← zpow_mul] at e
    refine h'.eq_of_conj _ _ (φ (g' j) * g (τ j)) (k (τ j) * k' j) 1 ?_ (by
      simpa using h'.ne_one j)
    rw [← e]
    group
  have hdvd : ∀ i, α i ∣ α' (σ i) := fun i => by
    have e : orderOf (φ (c i)) = α i := by rw [φ.orderOf_eq, h.orderOf_eq]
    rw [← e, hσ, orderOf_dvd_iff_pow_eq_one, conj_pow]
    rw [← zpow_natCast, ← zpow_mul, mul_comm (k i), zpow_mul, zpow_natCast, ← h'.orderOf_eq,
      pow_orderOf_eq_one, one_zpow]
    group
  have hdvd' : ∀ i, α' (σ i) ∣ α i := fun i => by
    have e : orderOf (φ.symm (c' (σ i))) = α' (σ i) := by rw [φ.symm.orderOf_eq, h'.orderOf_eq]
    rw [← e, hτ, left, orderOf_dvd_iff_pow_eq_one, conj_pow]
    rw [← zpow_natCast, ← zpow_mul, mul_comm (k' (σ i)), zpow_mul, zpow_natCast, ← h.orderOf_eq,
      pow_orderOf_eq_one, one_zpow]
    group
  exact ⟨⟨σ, τ, left, right⟩, g, k, g', k', fun i => Nat.dvd_antisymm (hdvd' i) (hdvd i), hσ, hτ⟩

end IsConeTorsion

end NormalSurfaces.SeifertClass
