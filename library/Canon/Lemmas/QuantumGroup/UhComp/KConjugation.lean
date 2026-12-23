/-
Conjugation by the elements `K_i` in the h-adic quantum group with a parameter for each
component, and its values in type A₁ × A₁.
-/
import Canon.Lemmas.QuantumGroup.UhComp.Relations
import Canon.Lemmas.QuantumGroup.UhComp.Example

/-!
# Conjugation by `K_i` in the quantum group `UhComp.ofSeries`

In `QuantumGroup.UhComp.ofSeries k C t` the element `K_i` is the exponential `e^{d_i t_i h H_i}`,
with `t_i` the parameter of the component of `i`.  Conjugation by `K_i` multiplies `E_i` and `F_i`
by powers of `q_i = e^{d_i t_i h}`, so it sees the parameter of the component of `i` and no other.

## Main statements

* `QuantumGroup.UhComp.ofSeries.K_eq_one_of_eq_zero`: `K_i = 1` when the parameter of the component
  of `i` is `0`.
* `QuantumGroup.UhComp.ofSeries.K_inv_mul_E_mul_K`,
  `QuantumGroup.UhComp.ofSeries.K_inv_mul_F_mul_K`: `K_i⁻¹ E_i K_i = q_i⁻² E_i` and
  `K_i⁻¹ F_i K_i = q_i² F_i`.
* `QuantumGroup.UhComp.ofSeries.zpow_smul_E_ne`,
  `QuantumGroup.UhComp.ofSeries.K_inv_mul_E_mul_K_ne`: in type `A₁ × A₁` a power `q_i^m` with
  `m t_i(0) ≠ 0` moves `E_i`, so `K_i⁻¹ E_i K_i ≠ E_i` when `2 t_i(0) ≠ 0`.
* `QuantumGroup.UhComp.ofSeries.K_zero_mul_K_one_mul_E`,
  `QuantumGroup.UhComp.ofSeries.K_zero_mul_K_one_mul_F`,
  `QuantumGroup.UhComp.ofSeries.K_zero_mul_K_one_mul_H`: in type `A₁ × A₁` the product `K_0 K_1`
  commutes with `E_i`, `F_i` up to `q_i^{±2}`, and commutes with `H_i`.
-/

namespace QuantumGroup

open PowerSeries Kronecker

namespace UhComp.ofSeries

open UhB CartanDatum

section General

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I)
  (t : C.Component → k⟦X⟧)

/-- `K_i = 1` when the parameter of the component of `i` is `0`. -/
theorem K_eq_one_of_eq_zero {i : I} (h : t (C.component i) = 0) :
    (K k C t i : ofSeries k C t) = 1 := by
  rw [K_eq_cartanEval, h, smul_zero, cartanArg_zero, exp_subst_zero, map_one]

/-- `K_i⁻¹ E_i K_i = q_i⁻² E_i`, with `q_i = e^{d_i t_i h}` at the parameter of the component
of `i`. -/
theorem K_inv_mul_E_mul_K (i : I) :
    (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) * E k C t i *
      (K k C t i : ofSeries k C t) =
      (((q k (t (C.component i)) ^ C.d i) ^ (-2 : ℤ) : (k⟦X⟧)ˣ) : k⟦X⟧) • E k C t i := by
  rw [K_inv_mul_E, C.cartan_diag, smul_mul_assoc, mul_assoc, Units.inv_mul, mul_one]

/-- `K_i⁻¹ F_i K_i = q_i² F_i`, with `q_i = e^{d_i t_i h}` at the parameter of the component of
`i`. -/
theorem K_inv_mul_F_mul_K (i : I) :
    (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) * F k C t i *
      (K k C t i : ofSeries k C t) =
      (((q k (t (C.component i)) ^ C.d i) ^ (2 : ℤ) : (k⟦X⟧)ˣ) : k⟦X⟧) • F k C t i := by
  rw [K_inv_mul_F, C.cartan_diag, smul_mul_assoc, mul_assoc, Units.inv_mul, mul_one]

end General

section TypeA1A1

variable (k : Type*) [CommRing k] [Algebra ℚ k] (t : typeA1A1.Component → k⟦X⟧)

/-- In type `A₁ × A₁` the multiple of `E_i` by a power series `c` is `E_i` only if `c - 1` is
zero. -/
theorem eq_one_of_smul_E_eq (i : Fin 2) {c : k⟦X⟧}
    (h : c • E k typeA1A1 t i = E k typeA1A1 t i) : c = 1 := by
  have h1 := congrArg (pairRep k t) h
  rw [map_smul, pairRep_E] at h1
  fin_cases i
  · have h2 := congrFun (congrFun h1 (0, 0)) (1, 0)
    simpa [pairE] using h2
  · have h2 := congrFun (congrFun h1 (0, 0)) (0, 1)
    simpa [pairE] using h2

/-- In type `A₁ × A₁` the power `q_i^m` of `q_i = e^{t_i h}` moves `E_i` when `m` times the
constant term of the parameter `t_i` of the component of `i` is not zero. -/
theorem zpow_smul_E_ne (i : Fin 2) (m : ℤ)
    (h : (m : k) * constantCoeff (t (typeA1A1.component i)) ≠ 0) :
    ((q k (t (typeA1A1.component i)) ^ m : (k⟦X⟧)ˣ) : k⟦X⟧) • E k typeA1A1 t i ≠
      E k typeA1A1 t i := by
  intro h0
  have h1 := congrArg (coeff 1) (eq_one_of_smul_E_eq k t i h0)
  rw [coeff_one_q_zpow, coeff_one, if_neg one_ne_zero] at h1
  exact h h1

/-- In type `A₁ × A₁` conjugation by `K_i` moves `E_i` when twice the constant term of the
parameter of the component of `i` is not zero. -/
theorem K_inv_mul_E_mul_K_ne (i : Fin 2)
    (h : (2 : k) * constantCoeff (t (typeA1A1.component i)) ≠ 0) :
    (((K k typeA1A1 t i)⁻¹ : (ofSeries k typeA1A1 t)ˣ) : ofSeries k typeA1A1 t) * E k typeA1A1 t i *
        (K k typeA1A1 t i : ofSeries k typeA1A1 t) ≠ E k typeA1A1 t i := by
  rw [K_inv_mul_E_mul_K, typeA1A1_d, pow_one]
  refine zpow_smul_E_ne k t i (-2) ?_
  rwa [Int.cast_neg, Int.cast_ofNat, neg_mul, neg_ne_zero]

/-- In type `A₁ × A₁` the element `K_j` commutes with `E_i` for `j ≠ i`. -/
theorem K_mul_E_of_ne {i j : Fin 2} (h : j ≠ i) :
    (K k typeA1A1 t j : ofSeries k typeA1A1 t) * E k typeA1A1 t i =
      E k typeA1A1 t i * (K k typeA1A1 t j : ofSeries k typeA1A1 t) := by
  rw [K_mul_E, typeA1A1_cartan_of_ne h, zpow_zero, Units.val_one, one_smul]

/-- In type `A₁ × A₁` the element `K_j` commutes with `F_i` for `j ≠ i`. -/
theorem K_mul_F_of_ne {i j : Fin 2} (h : j ≠ i) :
    (K k typeA1A1 t j : ofSeries k typeA1A1 t) * F k typeA1A1 t i =
      F k typeA1A1 t i * (K k typeA1A1 t j : ofSeries k typeA1A1 t) := by
  rw [K_mul_F, typeA1A1_cartan_of_ne h, neg_zero, zpow_zero, Units.val_one, one_smul]

/-- In type `A₁ × A₁`, `K_0 K_1 E_i = q_i² E_i K_0 K_1`, with `q_i = e^{t_i h}` at the parameter
of the component of `i`. -/
theorem K_zero_mul_K_one_mul_E (i : Fin 2) :
    ((K k typeA1A1 t 0 * K k typeA1A1 t 1 : (ofSeries k typeA1A1 t)ˣ) : ofSeries k typeA1A1 t) *
        E k typeA1A1 t i =
      (((q k (t (typeA1A1.component i)) ^ typeA1A1.d i) ^ (2 : ℤ) : (k⟦X⟧)ˣ) : k⟦X⟧) •
        (E k typeA1A1 t i *
          ((K k typeA1A1 t 0 * K k typeA1A1 t 1 : (ofSeries k typeA1A1 t)ˣ) :
            ofSeries k typeA1A1 t)) := by
  rw [Units.val_mul]
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl | rfl
  · rw [mul_assoc, K_mul_E_of_ne k t (by decide), ← mul_assoc, K_mul_E, typeA1A1_cartan_self,
      smul_mul_assoc, mul_assoc]
  · rw [mul_assoc, K_mul_E, typeA1A1_cartan_self, mul_smul_comm, ← mul_assoc,
      K_mul_E_of_ne k t (by decide), mul_assoc]

/-- In type `A₁ × A₁`, `K_0 K_1 F_i = q_i⁻² F_i K_0 K_1`, with `q_i = e^{t_i h}` at the
parameter of the component of `i`. -/
theorem K_zero_mul_K_one_mul_F (i : Fin 2) :
    ((K k typeA1A1 t 0 * K k typeA1A1 t 1 : (ofSeries k typeA1A1 t)ˣ) : ofSeries k typeA1A1 t) *
        F k typeA1A1 t i =
      (((q k (t (typeA1A1.component i)) ^ typeA1A1.d i) ^ (-2 : ℤ) : (k⟦X⟧)ˣ) : k⟦X⟧) •
        (F k typeA1A1 t i *
          ((K k typeA1A1 t 0 * K k typeA1A1 t 1 : (ofSeries k typeA1A1 t)ˣ) :
            ofSeries k typeA1A1 t)) := by
  rw [Units.val_mul]
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl | rfl
  · rw [mul_assoc, K_mul_F_of_ne k t (by decide), ← mul_assoc, K_mul_F, typeA1A1_cartan_self,
      smul_mul_assoc, mul_assoc]
  · rw [mul_assoc, K_mul_F, typeA1A1_cartan_self, mul_smul_comm, ← mul_assoc,
      K_mul_F_of_ne k t (by decide), mul_assoc]

/-- In type `A₁ × A₁` the product `K_0 K_1` commutes with `H_i`. -/
theorem K_zero_mul_K_one_mul_H (i : Fin 2) :
    ((K k typeA1A1 t 0 * K k typeA1A1 t 1 : (ofSeries k typeA1A1 t)ˣ) : ofSeries k typeA1A1 t) *
        H k typeA1A1 t i =
      H k typeA1A1 t i *
        ((K k typeA1A1 t 0 * K k typeA1A1 t 1 : (ofSeries k typeA1A1 t)ˣ) :
          ofSeries k typeA1A1 t) := by
  rw [Units.val_mul]
  exact ((K_commute_H k typeA1A1 t 0 i).mul_left (K_commute_H k typeA1A1 t 1 i)).eq

end TypeA1A1

end UhComp.ofSeries

end QuantumGroup
