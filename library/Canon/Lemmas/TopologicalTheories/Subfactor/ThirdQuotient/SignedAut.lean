/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.Connection.Scaled
import Mathlib.Data.Int.Order.Units

/-!
# Connections of signed automorphisms

An automorphism of a graph together with a sign for each edge gives a connection with one
vertical edge at each vertex and the signs as cells. When the product of the signs around a
cycle is `-1` this connection is not gauge equivalent to that of the automorphism.

## Main definitions

* `FarTopology.Subfactor.signedAut`: the connection.
* `FarTopology.Subfactor.signedAutScaling`: its scaled presentation.
-/

open Subfactor
open scoped ComplexConjugate

namespace FarTopology.Subfactor

variable {K : StringGraph} (θ : K.V ≃ K.V) (hadj : ∀ a b, K.adj (θ a) (θ b) ↔ K.adj a b)
  (hstart : ∀ a, K.start (θ a) ↔ K.start a) (hμ : ∀ a, K.μ (θ a) = K.μ a) (ε : K.V → K.V → ℤˣ)
  (hε : ∀ a b, ε a b = ε b a)

/-- A sign as a complex number, squared. -/
theorem conj_sign_mul (u : ℤˣ) : conj ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
  rw [map_intCast, ← Int.cast_mul, ← Units.val_mul, _root_.Int.units_mul_self u, Units.val_one,
    Int.cast_one]

/-- The connection of the automorphism `θ` with the signs `ε`. -/
@[reducible] noncomputable def signedAut : Connection K K :=
  { Connection.ofAut θ hadj hstart hμ with
    W := fun a b => if K.adj a b then ((ε a b : ℤ) : ℂ) else 0
    W_eq_zero := fun a b h => if_neg fun hab => h ⟨hab, (hadj a b).mpr hab⟩
    unitary_left := fun e₁ e₂ d h h₁ h₂ => by
      refine (Finset.sum_congr rfl fun e' _ => ?_).trans
        ((Connection.ofAut θ hadj hstart hμ).unitary_left e₁ e₂ d h h₁ h₂)
      obtain rfl : e₁ = e₂ := h
      change (if θ e' = d then (if K.adj e₁ e' then ((ε e₁ e' : ℤ) : ℂ) else 0) *
          conj (if K.adj e₁ e' then ((ε e₁ e' : ℤ) : ℂ) else 0) else 0) =
        if θ e' = d then (if K.adj e₁ e' then (1 : ℂ) else 0) *
          conj (if K.adj e₁ e' then (1 : ℂ) else 0) else 0
      split_ifs
      · rw [mul_comm, conj_sign_mul, map_one, one_mul]
      · simp
      · rfl
    unitary_right := fun e₁ e₂ a h h₁ h₂ => by
      refine (Finset.sum_congr rfl fun e _ => ?_).trans
        ((Connection.ofAut θ hadj hstart hμ).unitary_right e₁ e₂ a h h₁ h₂)
      obtain rfl : e₁ = e₂ := θ.injective h
      change (if e = a then conj (if K.adj e e₁ then ((ε e e₁ : ℤ) : ℂ) else 0) *
          (if K.adj e e₁ then ((ε e e₁ : ℤ) : ℂ) else 0) else 0) =
        if e = a then conj (if K.adj e e₁ then (1 : ℂ) else 0) *
          (if K.adj e e₁ then (1 : ℂ) else 0) else 0
      split_ifs
      · rw [conj_sign_mul, map_one, one_mul]
      · simp
      · rfl
    flip := fun a b => by
      have h := (Connection.ofAut θ hadj hstart hμ).flip a b
      change (if K.adj b a then (1 : ℂ) else 0) =
        (Real.sqrt (K.μ a * K.μ (θ b) / (K.μ b * K.μ (θ a))) : ℂ) *
          conj (if K.adj a b then (1 : ℂ) else 0) at h
      change (if K.adj b a then ((ε b a : ℤ) : ℂ) else 0) =
        (Real.sqrt (K.μ a * K.μ (θ b) / (K.μ b * K.μ (θ a))) : ℂ) *
          conj (if K.adj a b then ((ε a b : ℤ) : ℂ) else 0)
      by_cases hab : K.adj a b
      · rw [if_pos hab, if_pos (K.adj_symm hab), map_one, mul_one] at h
        rw [if_pos hab, if_pos (K.adj_symm hab), ← h, one_mul, map_intCast, hε]
      · rw [if_neg hab, if_neg fun h' => hab (K.adj_symm h'), map_zero, mul_zero] }

variable {R : Type} [CommRing R] {φ : R →+* ℝ} {νK : K.V → ℝ}

/-- The scaled presentation of the connection of a signed automorphism. -/
noncomputable def signedAutScaling (hν : ∀ a, νK (θ a) = νK a) (hνK : ∀ a, 0 < νK a) :
    Connection.Scaling φ νK νK (signedAut θ hadj hstart hμ ε hε) where
  S a b := if K.adj a b then ((ε a b : ℤ) : R) else 0
  D _ := 1
  D_pos _ := by
    rw [map_one]
    exact one_pos
  κ := 1
  κ_pos := by
    rw [map_one]
    exact one_pos
  W_eq a b := by
    change (if K.adj a b then ((ε a b : ℤ) : ℂ) else 0) =
      ((φ (if K.adj a b then ((ε a b : ℤ) : R) else 0) * Real.sqrt (φ 1) * Real.sqrt (φ 1) *
        Real.sqrt (νK b / νK (θ b)) / φ 1 : ℝ) : ℂ)
    rw [hν, div_self (hνK b).ne', map_one, Real.sqrt_one, mul_one, mul_one, mul_one, div_one]
    split_ifs
    · rw [map_intCast, Complex.ofReal_intCast]
    · rw [map_zero, Complex.ofReal_zero]

end FarTopology.Subfactor
