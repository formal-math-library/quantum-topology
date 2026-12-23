/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Hadic.Quasitriangular
import Canon.Lemmas.QuantumGroup.RootVectorValues
import Canon.Lemmas.QuantumGroup.UhTensorRep
import Canon.QuantumGroup.UhRMatrix

/-!
# The Cartan factor printed in Lyubashenko's theorem

Lyubashenko prints the Cartan factor of the universal R-matrix of `U_h(𝔤)` as
`exp ((h/2) ∑ c_ij H_i ⊗ H_j)`, where `(c_ij)` is the inverse of the matrix `(d_i a_ij)`.  In rank
one the product with this factor is not a universal R-matrix.

## Main results

* `QuantumGroup.UhB.not_isUniversalRMatrix_literal`: the printed product is no R-matrix.
-/

open PowerSeries
open scoped Kronecker

namespace QuantumGroup.UhB

variable {I : Type*} [Fintype I] [DecidableEq I] [Unique I] (k : Type*) [Field k] [CharZero k]
  (C : CartanDatum I)

/-- In rank one, a product `R̃ exp (s h ∑ c_ij H_i ⊗ H_j)` that is a universal R-matrix at
`q = e^{t h}` has `s(0) = -d² t(0)`. -/
theorem constantCoeff_eq_of_isUniversalRMatrix (t s : k⟦X⟧)
    (h : Hadic.IsUniversalRMatrix k (comul k C t) (rMatrix.quasi k C t [default] *
      Hadic.exp k ((X * s : k⟦X⟧) • ∑ i, ∑ j,
        (PowerSeries.C (algebraMap ℚ k (rMatrix.invPairing C i j)) : k⟦X⟧) •
          Hadic.tmul k (H k C t i) (H k C t j)))) :
    constantCoeff s = -(C.d default ^ 2 * constantCoeff t) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = rankOneRep k C t := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧, ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b :=
    ⟨_, Hadic.tensorRep_tmul k ρ ρ⟩
  have hE := rankOneRep_E k C t default
  have hF := rankOneRep_F k C t default
  have hH := rankOneRep_H k C t default
  rw [← hρ] at hE hF hH
  have hK := map_K_of_map_H k C t ρ default hH
  have hp : posRootVectorInv k C t [default] ⟨0, Nat.succ_pos _⟩ = E k C t default :=
    rootVectorE_cons_zero ..
  have hn : negRootVectorInv k C t [default] ⟨0, Nat.succ_pos _⟩ = F k C t default :=
    rootVectorF_cons_zero ..
  have hq : rMatrix.quasi k C t [default] =
      Hadic.qExp k (((q k (-t) ^ C.d default) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
        ((((q k (-t) ^ C.d default : k⟦X⟧ˣ) : k⟦X⟧) -
          (((q k (-t) ^ C.d default)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          Hadic.tmul k (posRootVectorInv k C t [default] ⟨0, Nat.succ_pos _⟩)
            (negRootVectorInv k C t [default] ⟨0, Nat.succ_pos _⟩)) * 1 := rfl
  rw [hp, hn, mul_one] at hq
  have h1 := congrArg Φ (h.mul_comul (E k C t default))
  rw [map_mul Φ, map_mul Φ (Hadic.completedTensorComm _ _ _ _), map_mul Φ (rMatrix.quasi ..), hq,
    map_qExp_smul_tmul_E_F ρ Φ hΦ default hE hF _ (exists_q_pow_sub_inv_eq k _ _),
    Fintype.sum_subsingleton _ default, Fintype.sum_subsingleton _ default,
    map_exp_smul_tmul_H_H ρ Φ hΦ default hH, comul_E, map_add, map_add,
    Hadic.completedTensorComm_tmul, Hadic.completedTensorComm_tmul, map_add, hΦ, hΦ, hΦ, hΦ,
    map_one, hE, hK] at h1
  have h2 : ((q k (s * PowerSeries.C (rMatrix.invPairing C default default : k)) : k⟦X⟧ˣ) : k⟦X⟧) *
      ((q k t : k⟦X⟧ˣ) : k⟦X⟧) ^ C.d default =
        ((q k (-(s * PowerSeries.C (rMatrix.invPairing C default default : k))) : k⟦X⟧ˣ) :
          k⟦X⟧) := by
    simpa [Matrix.mul_apply, Fintype.sum_prod_type] using congrFun (congrFun h1 (0, 0)) (0, 1)
  replace h2 := congrArg (coeff 1) h2
  have c0 (a : k⟦X⟧) : constantCoeff ((q k a : k⟦X⟧ˣ) : k⟦X⟧) = 1 := by
    simpa using constantCoeff_q_zpow k a 1
  have c1 (a : k⟦X⟧) : coeff 1 ((q k a : k⟦X⟧ˣ) : k⟦X⟧) = constantCoeff a := by
    simpa using coeff_one_q_zpow a 1
  have c2 : coeff 1 (((q k t : k⟦X⟧ˣ) : k⟦X⟧) ^ C.d default) = C.d default * constantCoeff t := by
    simpa using coeff_one_q_zpow t (C.d default)
  have hd : (C.d default : k) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos default).ne'
  have hc : ((rMatrix.invPairing C default default : ℚ) : k) = (2 * C.d default : k)⁻¹ := by
    rw [rMatrix.invPairing, Matrix.inv_subsingleton, Matrix.diagonal_apply_eq,
      Ring.inverse_eq_inv', Matrix.of_apply, CartanDatum.pairing, C.cartan_diag]
    push_cast
    ring
  rw [coeff_one_mul, c0, c1, c1, c2, map_neg, map_mul, map_pow, c0, constantCoeff_C, hc] at h2
  field_simp at h2
  rw [one_pow] at h2
  linear_combination h2 / 2

/-- **With `H_i ⊗ H_j` in the Cartan factor, the product is not an R-matrix** of `U_h(𝔰𝔩₂)`: in rank one, at
`t = -1`, and for the reduced word of the longest element, which has one letter, the product
`R̃ exp ((h/2) ∑ c_ij H_i ⊗ H_j)` is not a universal R-matrix. -/
theorem not_isUniversalRMatrix_literal : ¬ Hadic.IsUniversalRMatrix k (comul k C (-1))
    (rMatrix.quasi k C (-1) [default] * Hadic.exp k ((X * PowerSeries.C (algebraMap ℚ k (1 / 2)) :
      k⟦X⟧) • ∑ i, ∑ j, (PowerSeries.C (algebraMap ℚ k (rMatrix.invPairing C i j)) : k⟦X⟧) •
        Hadic.tmul k (H k C (-1) i) (H k C (-1) j))) := fun h => by
  have h1 := constantCoeff_eq_of_isUniversalRMatrix k C _ _ h
  rw [constantCoeff_C, map_neg, map_one, ← map_natCast (algebraMap ℚ k), ← map_pow, mul_neg_one,
    neg_neg] at h1
  have h2 : 2 * C.d default ^ 2 = 1 := by
    exact_mod_cast (by rw [← (algebraMap ℚ k).injective h1]; norm_num :
      (2 * (C.d default : ℚ) ^ 2) = 1)
  omega

end QuantumGroup.UhB
