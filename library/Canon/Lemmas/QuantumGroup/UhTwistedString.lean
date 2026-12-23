/-
Strings of twisted divided powers in modules over the h-adic quantum group.
-/
import Canon.Lemmas.QuantumGroup.TwistedDividedPower
import Canon.Lemmas.QuantumGroup.UhWeightVector
import Canon.Lemmas.QuantumGroup.HadicPBW.Family

/-!
# The string of a highest weight vector under the twisted divided powers

Let `ρ` be a representation of the `h`-adic quantum group `QuantumGroup.UhB k C t` on a module
`V` over `k⟦X⟧`, let `i` be an index, `v = q_i = e^{d_i t h}`, and write
`F̃^(j) = v^(-j(j-1)/2) F_i^(j) K_i^j` for the twisted divided powers of `F_i` and
`e = (v - v⁻¹) E_i`.  In the algebra, `K_i F_i = v⁻² F_i K_i` and `e F_i - F_i e = K_i - K_i⁻¹`.
For a vector `x` with `E_i x = 0` and `K_i x = v^n x` (in a separated module, this follows from
`H_i x = n x`), the vectors `b_j = F̃^(j) x` satisfy

* `K_i^(±1) b_j = v^(±(n-2j)) b_j`;
* `e^m b_(j+m) = (v^(2(n-j)) - 1) ⋯ (v^(2(n-j-m+1)) - 1) b_j`, and `e^m b_j = 0` for `m > j`;
* `F̃^(m) b_j = v^(-mj) [m+j choose m]_v b_(m+j)`; and `b_j = 0` for `j ≥ N` if `F_i^N x = 0`.
-/

namespace QuantumGroup

namespace UhB

open PowerSeries

section Algebra

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I) (t : k⟦X⟧)

/-- `K_i F_i = q_i⁻² F_i K_i`. -/
theorem K_mul_F_self (i : I) : (K k C t i : UhB k C t) * F k C t i =
    (((q k t ^ C.d i) ^ (-2 : ℤ) : (k⟦X⟧)ˣ) : k⟦X⟧) • (F k C t i * K k C t i) := by
  rw [K_mul_F, C.cartan_diag]

/-- With `e = (q_i - q_i⁻¹) E_i`, the relation between `E_i` and `F_i` reads
`e F_i - F_i e = K_i - K_i⁻¹`. -/
theorem smul_E_mul_F_sub_self (i : I) :
    ((((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) •
          E k C t i) * F k C t i -
        F k C t i * ((((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) -
          (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) • E k C t i) =
      (K k C t i : UhB k C t) - (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_E_mul_F_sub]

end Algebra

section Module

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I) (t : k⟦X⟧)
  {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] (ρ : UhB k C t →ₐ[k⟦X⟧] Module.End k⟦X⟧ V)
  (i : I)

/-- In a representation, `K_i F_i = q_i⁻² F_i K_i`. -/
theorem map_K_mul_map_F :
    ρ (K k C t i : UhB k C t) * ρ (F k C t i) =
      (((q k t ^ C.d i) ^ (-2 : ℤ) : (k⟦X⟧)ˣ) : k⟦X⟧) •
        (ρ (F k C t i) * ρ (K k C t i : UhB k C t)) := by
  rw [← map_mul, K_mul_F_self, map_smul, map_mul]

/-- In a representation, `K_i⁻¹ K_i = 1`. -/
theorem map_K_inv_mul_map_K :
    ρ (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * ρ (K k C t i : UhB k C t) = 1 := by
  rw [← map_mul, Units.inv_mul, map_one]

/-- In a representation, `e F_i - F_i e = K_i - K_i⁻¹` for `e = (q_i - q_i⁻¹) E_i`. -/
theorem map_smul_E_mul_map_F_sub :
    ρ ((((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) •
          E k C t i) * ρ (F k C t i) -
        ρ (F k C t i) * ρ ((((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) -
          (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) • E k C t i) =
      ρ (K k C t i : UhB k C t) - ρ (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  rw [← map_mul, ← map_mul, ← map_sub, smul_E_mul_F_sub_self, map_sub]

variable {C t ρ i}

/-- **The action of `K^(±1)` on the string.**  If `K_i x = q_i^n x` then
`K_i^(±1) (F̃^(j) x) = q_i^(±(n-2j)) F̃^(j) x`. -/
theorem map_K_apply_twistedDividedPower {n : ℤ} {x : V}
    (hK : ρ (K k C t i : UhB k C t) x = (((q k t ^ C.d i) ^ n : (k⟦X⟧)ˣ) : k⟦X⟧) • x) (j : ℕ) :
    ρ (K k C t i : UhB k C t)
          (ρ (twistedDividedPower (q k t ^ C.d i) (F k C t i) (K k C t i : UhB k C t) j) x) =
        (((q k t ^ C.d i) ^ (n - 2 * j) : (k⟦X⟧)ˣ) : k⟦X⟧) •
          ρ (twistedDividedPower (q k t ^ C.d i) (F k C t i) (K k C t i : UhB k C t) j) x ∧
      ρ (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)
          (ρ (twistedDividedPower (q k t ^ C.d i) (F k C t i) (K k C t i : UhB k C t) j) x) =
        (((q k t ^ C.d i) ^ (-(n - 2 * j)) : (k⟦X⟧)ˣ) : k⟦X⟧) •
          ρ (twistedDividedPower (q k t ^ C.d i) (F k C t i) (K k C t i : UhB k C t) j) x := by
  rw [map_twistedDividedPower]
  have h := weight_twistedDividedPower_apply (map_K_mul_map_F C t ρ i) hK j
  exact ⟨h, inv_weight_apply (map_K_inv_mul_map_K C t ρ i) h⟩

/-- **The action of `e = (q_i - q_i⁻¹) E_i` on the string.**  If `E_i x = 0` and
`K_i x = q_i^n x` then `e^m (F̃^(j+m) x) = (q_i^(2(n-j)) - 1) ⋯ (q_i^(2(n-j-m+1)) - 1) F̃^(j) x`. -/
theorem map_smul_E_pow_apply_twistedDividedPower {n : ℤ} {x : V} (hE : ρ (E k C t i) x = 0)
    (hK : ρ (K k C t i : UhB k C t) x = (((q k t ^ C.d i) ^ n : (k⟦X⟧)ˣ) : k⟦X⟧) • x)
    (j m : ℕ) :
    ρ (((((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) •
          E k C t i) ^ m)
        (ρ (twistedDividedPower (q k t ^ C.d i) (F k C t i) (K k C t i : UhB k C t) (j + m))
          x) =
      (∏ l ∈ Finset.range m,
          (((((q k t ^ C.d i) ^ 2) ^ (n - j - l) : (k⟦X⟧)ˣ) : k⟦X⟧) - 1)) •
        ρ (twistedDividedPower (q k t ^ C.d i) (F k C t i) (K k C t i : UhB k C t) j) x := by
  rw [map_twistedDividedPower, map_twistedDividedPower, map_pow]
  refine raise_pow_twistedDividedPower_add_apply (fun l => isUnit_qFactorial_q_pow k t _ l)
    (map_K_mul_map_F C t ρ i) (map_K_inv_mul_map_K C t ρ i) (map_smul_E_mul_map_F_sub C t ρ i)
    ?_ hK j m
  rw [map_smul, LinearMap.smul_apply, hE, smul_zero]

/-- If `E_i x = 0` and `K_i x = q_i^n x` then `e^m (F̃^(j) x) = 0` for `m > j`. -/
theorem map_smul_E_pow_apply_twistedDividedPower_of_lt {n : ℤ} {x : V}
    (hE : ρ (E k C t i) x = 0)
    (hK : ρ (K k C t i : UhB k C t) x = (((q k t ^ C.d i) ^ n : (k⟦X⟧)ˣ) : k⟦X⟧) • x)
    {j m : ℕ} (h : j < m) :
    ρ (((((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) •
          E k C t i) ^ m)
        (ρ (twistedDividedPower (q k t ^ C.d i) (F k C t i) (K k C t i : UhB k C t) j) x) =
      0 := by
  rw [map_twistedDividedPower, map_pow]
  refine raise_pow_twistedDividedPower_apply_of_lt (fun l => isUnit_qFactorial_q_pow k t _ l)
    (map_K_mul_map_F C t ρ i) (map_K_inv_mul_map_K C t ρ i) (map_smul_E_mul_map_F_sub C t ρ i)
    ?_ hK h
  rw [map_smul, LinearMap.smul_apply, hE, smul_zero]

/-- **The action of `F̃^(m)` on the string.**
`F̃^(m) (F̃^(j) y) = q_i^(-mj) [m+j choose m] F̃^(m+j) y`. -/
theorem map_twistedDividedPower_apply_twistedDividedPower (m j : ℕ) (y : V) :
    ρ (twistedDividedPower (q k t ^ C.d i) (F k C t i) (K k C t i : UhB k C t) m)
        (ρ (twistedDividedPower (q k t ^ C.d i) (F k C t i) (K k C t i : UhB k C t) j) y) =
      ((((q k t ^ C.d i) ^ (-((m : ℤ) * j)) : (k⟦X⟧)ˣ) : k⟦X⟧) *
          qBinomial (q k t ^ C.d i) (m + j) m) •
        ρ (twistedDividedPower (q k t ^ C.d i) (F k C t i) (K k C t i : UhB k C t) (m + j))
          y := by
  rw [map_twistedDividedPower, map_twistedDividedPower, map_twistedDividedPower]
  exact twistedDividedPower_apply_twistedDividedPower_apply
    (fun l => isUnit_qFactorial_q_pow k t _ l) (map_K_mul_map_F C t ρ i) m j y

/-- If `K_i x = q_i^n x` and `F_i^N x = 0` then `F̃^(j) x = 0` for `j ≥ N`. -/
theorem map_twistedDividedPower_apply_eq_zero {n : ℤ} {x : V}
    (hK : ρ (K k C t i : UhB k C t) x = (((q k t ^ C.d i) ^ n : (k⟦X⟧)ˣ) : k⟦X⟧) • x)
    {N j : ℕ} (hN : ρ (F k C t i ^ N) x = 0) (hj : N ≤ j) :
    ρ (twistedDividedPower (q k t ^ C.d i) (F k C t i) (K k C t i : UhB k C t) j) x = 0 := by
  rw [map_twistedDividedPower]
  refine twistedDividedPower_apply_eq_zero hK ?_ hj
  rw [← map_pow]
  exact hN

end Module

section Weight

variable {k : Type*} [Field k] [CharZero k] {I : Type*} {C : CartanDatum I} {t : k⟦X⟧}
  {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) V]
  {ρ : UhB k C t →ₐ[k⟦X⟧] Module.End k⟦X⟧ V} {i : I}

/-- In a separated module, a vector with `H_i x = n x` for a natural number `n` satisfies
`K_i x = q_i^n x`. -/
theorem map_K_apply_of_map_H_apply_natCast {n : ℕ} {x : V}
    (h : ρ (H k C t i) x = (n : k⟦X⟧) • x) :
    ρ (K k C t i : UhB k C t) x = (((q k t ^ C.d i) ^ (n : ℤ) : (k⟦X⟧)ˣ) : k⟦X⟧) • x := by
  have h1 := (map_K_apply_of_map_H_apply C t (AlgHom.id k⟦X⟧ (UhB k C t)) ρ i h).1
  have h2 := cartanEval_algebraMap_exp (B := k⟦X⟧) (C.d i • t) (n : k)
  rw [Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply, map_natCast] at h2
  rw [AlgHom.id_apply, h2] at h1
  rw [h1, q_pow_zpow_val, Int.cast_natCast, map_natCast]

end Weight

end UhB

end QuantumGroup
