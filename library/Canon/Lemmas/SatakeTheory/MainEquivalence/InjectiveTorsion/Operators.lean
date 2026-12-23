/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.RingTheory.Derivation.Lie

/-!
# Operators on tensor products

Let `φ : A → D` be a map from a commutative algebra to an algebra, let `ξ` be an element of `D`
whose commutators with `A` are given by a derivation `δ`, and let `ψ` be an additive operator on an
`A`-module `N` that satisfies the Leibniz rule for `δ`. Then `ψ ⊗ 1 + 1 ⊗ ξ` acts on `N ⊗ E` for
each `D`-module `E`.

## Main results

* `SatakeTheory.MainEquivalence.exists_tensorOperator`: this operator
* `SatakeTheory.MainEquivalence.operator_operator_eq_zero`: joint kernels of a triangular family
* `SatakeTheory.MainEquivalence.exists_eq_pow_smul`: antiderivatives with respect to a coordinate
-/

open scoped TensorProduct

universe u

namespace SatakeTheory.MainEquivalence

section Operators

variable {k A D N N' E E' : Type u} [Field k] [CommRing A] [Algebra k A] [Ring D] [Algebra k D]
  [AddCommGroup N] [Module A N] [AddCommGroup E] [Module D E] [Module A E] {φ : A →ₐ[k] D}

/-- The operator `ψ ⊗ 1 + 1 ⊗ ξ` on a tensor product. -/
theorem exists_tensorOperator (hE : ∀ a (e : E), φ a • e = a • e) {ξ : D} {δ : A → A}
    (hξ : ∀ a, ξ * φ a = φ a * ξ + φ (δ a)) {ψ : N →+ N}
    (hψ : ∀ a n, ψ (a • n) = a • ψ n + δ a • n) :
    ∃ T : N ⊗[A] E →+ N ⊗[A] E, ∀ n e, T (n ⊗ₜ e) = ψ n ⊗ₜ e + n ⊗ₜ (ξ • e) := by
  refine ⟨TensorProduct.liftAddHom (AddMonoidHom.mk' (fun n => AddMonoidHom.mk'
    (fun e => ψ n ⊗ₜ e + n ⊗ₜ (ξ • e)) fun e e' => ?_) fun n n' => ?_) fun a n e => ?_,
    fun n e => rfl⟩
  · simp only [TensorProduct.tmul_add, smul_add]
    abel
  · ext e
    simp only [map_add, TensorProduct.add_tmul, AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
    abel
  · have : ξ • a • e = a • ξ • e + δ a • e := by
      rw [← hE, ← mul_smul, hξ, add_smul, mul_smul, hE, hE]
    simp only [AddMonoidHom.mk'_apply, hψ, this, TensorProduct.add_tmul, TensorProduct.tmul_add,
      TensorProduct.smul_tmul]
    abel

/-- These operators commute with maps of both factors. -/
theorem map_operator [AddCommGroup N'] [Module A N'] [AddCommGroup E'] [Module D E'] [Module A E']
    {f : N →ₗ[A] N'} {g : E →ₗ[A] E'} {ξ : D} {ψ : N →+ N} {ψ' : N' →+ N'}
    (hf : ∀ n, f (ψ n) = ψ' (f n)) (hg : ∀ e, g (ξ • e) = ξ • g e) {T : N ⊗[A] E →+ N ⊗[A] E}
    (hT : ∀ n e, T (n ⊗ₜ e) = ψ n ⊗ₜ e + n ⊗ₜ (ξ • e)) {T' : N' ⊗[A] E' →+ N' ⊗[A] E'}
    (hT' : ∀ n e, T' (n ⊗ₜ e) = ψ' n ⊗ₜ e + n ⊗ₜ (ξ • e)) (x : N ⊗[A] E) :
    TensorProduct.map f g (T x) = T' (TensorProduct.map f g x) := by
  induction x with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul n e => simp only [hT, hT', map_add, TensorProduct.map_tmul, hf, hg]

variable {d : ℕ} {ξ : Fin d → D} {ψ : Fin d → N →+ N} {j : Fin d}

/-- Let the commutators of an operator with the earlier ones be combinations of earlier ones. Then
it preserves the joint kernel of the earlier ones. -/
theorem operator_operator_eq_zero (hE : ∀ a (e : E), φ a • e = a • e)
    (hlie : ∀ i < j, ∃ γ : Fin d → k, (∀ l, j ≤ l → γ l = 0) ∧
      ξ j * ξ i - ξ i * ξ j = ∑ l, γ l • ξ l ∧
      ∀ n, ψ j (ψ i n) - ψ i (ψ j n) = ∑ l, algebraMap k A (γ l) • ψ l n)
    {T : Fin d → N ⊗[A] E →+ N ⊗[A] E}
    (hT : ∀ j n e, T j (n ⊗ₜ e) = ψ j n ⊗ₜ e + n ⊗ₜ (ξ j • e)) {x : N ⊗[A] E}
    (hx : ∀ i < j, T i x = 0) : ∀ i < j, T i (T j x) = 0 := by
  intro i hi
  obtain ⟨γ, h0, h1, h2⟩ := hlie i hi
  have key (x : N ⊗[A] E) : T j (T i x) - T i (T j x) = ∑ l, algebraMap k A (γ l) • T l x := by
    induction x with
    | zero => simp
    | add x y hx hy => simp only [map_add, smul_add, Finset.sum_add_distrib, ← hx, ← hy]; abel
    | tmul n e =>
      have h3 (l) : (γ l • ξ l) • e = algebraMap k A (γ l) • ξ l • e := by
        rw [Algebra.smul_def, mul_smul, ← φ.commutes, hE]
      have h4 : ξ j • ξ i • e - ξ i • ξ j • e = ∑ l, algebraMap k A (γ l) • ξ l • e := by
        rw [← mul_smul, ← mul_smul, ← sub_smul, h1, Finset.sum_smul]
        exact Finset.sum_congr rfl fun l _ => h3 l
      have h5 : ∑ l, algebraMap k A (γ l) • (ψ l n ⊗ₜ[A] e + n ⊗ₜ (ξ l • e)) =
          (∑ l, algebraMap k A (γ l) • ψ l n) ⊗ₜ e + n ⊗ₜ ∑ l, algebraMap k A (γ l) • ξ l • e := by
        simp only [smul_add, Finset.sum_add_distrib, TensorProduct.sum_tmul,
          TensorProduct.tmul_sum, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      simp only [hT, map_add, h5, ← h2, ← h4, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      abel
  have := key x
  rw [hx i hi, map_zero, zero_sub, Finset.sum_eq_zero, neg_eq_zero] at this
  · exact this
  · intro l _
    by_cases h : l < j
    · rw [hx l h, smul_zero]
    · rw [h0 l (not_lt.mp h), map_zero, zero_smul]

end Operators

section Antiderivative

variable {k C M : Type u} [Field k] [CharZero k] [CommRing C] [Algebra k C] [AddCommGroup M]
  [Module C M] {d : ℕ} {Ξ : Fin d → Derivation k C C} {Θ : Fin d → M →+ M} {j : Fin d} {t : C}

/-- Let `t` be a coordinate for the operator `Θ j` that is constant for the earlier operators. Then
`t ^ p r` has an antiderivative if `r` is killed by the earlier operators and by a power of
`Θ j`. -/
theorem exists_eq_pow_smul (hΘ : ∀ i c m, Θ i (c • m) = Ξ i c • m + c • Θ i m)
    (ht : Ξ j t = 1) (ht' : ∀ i < j, Ξ i t = 0)
    (hs : ∀ m, (∀ i < j, Θ i m = 0) → ∀ i < j, Θ i (Θ j m) = 0) (n : ℕ) :
    ∀ (p : ℕ) (r : M), (∀ i < j, Θ i r = 0) → (Θ j)^[n] r = 0 →
      ∃ y, (∀ i < j, Θ i y = 0) ∧ Θ j y = t ^ p • r := by
  induction n with
  | zero => exact fun p r _ hr => ⟨0, by simp, by simp [show r = 0 from hr]⟩
  | succ n ih =>
    intro p r hr hn
    obtain ⟨y, hy, h⟩ := ih (p + 1) (Θ j r) (hs r hr) hn
    let s : C := algebraMap k C ((p + 1 : k)⁻¹)
    have h1 : s * (p + 1) = 1 := by
      rw [show (p + 1 : C) = algebraMap k C (p + 1) by simp, ← map_mul,
        inv_mul_cancel₀ p.cast_add_one_ne_zero, map_one]
    have h2 (i) (m : M) : Θ i (s • m) = s • Θ i m := by
      rw [hΘ, Derivation.map_algebraMap, zero_smul, zero_add]
    refine ⟨s • (t ^ (p + 1) • r - y), fun i hi => ?_, ?_⟩
    · rw [h2, map_sub, hΘ, hr i hi, hy i hi, Derivation.leibniz_pow, ht' i hi]
      simp
    · rw [h2, map_sub, hΘ, h, add_sub_cancel_right, Derivation.leibniz_pow, ht]
      simp only [Nat.add_sub_cancel, smul_eq_mul, mul_one, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        smul_smul, ← mul_assoc, h1, one_mul]

end Antiderivative

end SatakeTheory.MainEquivalence
