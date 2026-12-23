/-
The quasi-R-matrix, the root part and the Cartan part of the h-adic quantum group of rank one in
the tensor square of the vector representation: matrices and linear coefficients.
-/
import Canon.Lemmas.QuantumGroup.UhComp.RMatrixRankOne
import Canon.Lemmas.QuantumGroup.RMatrix.OppositeFormBaseChange
import Canon.Lemmas.QuantumGroup.UhCartanFactor
import Canon.Lemmas.QuantumGroup.RMatrix.QuasiCartan
import Canon.Lemmas.QuantumGroup.RMatrix.QuasiHexagon

/-!
# The factors of the R-matrices in the vector representation

Let `ρ` be a representation of `QuantumGroup.UhB k C t` on `k⟦X⟧²` in which `E_i`, `F_i` act by
the standard matrices of `𝔰𝔩₂`, and `Φ` an algebra map on the completed tensor square with
`Φ (a ⊗̂ b) = ρ a ⊗ₖ ρ b`.  This file computes the images under `Φ` of the quasi-R-matrix `Θ`
of the one-letter word `[i]`, of its inverse and of the root part `R̃`, in rank one those of the
Cartan part, and the entries and linear coefficients that tell the element `D Θ⁻¹` from its
variants.  It also records that `D Θ⁻¹` along a reduced word of the longest element is a
universal R-matrix over every commutative `ℚ`-algebra, at every constant invertible parameter.

## Main results

* `QuantumGroup.UhB.map_inverse_quasiRMatrixOp_singleton`,
  `QuantumGroup.UhB.map_quasiRMatrixOp_singleton`, `QuantumGroup.UhB.map_quasi_singleton`: the
  images `1 + (v - v⁻¹) • F ⊗ E` of `Θ⁻¹`, `1 - (v - v⁻¹) • F ⊗ E` of `Θ` and
  `1 + (p - p⁻¹) • E ⊗ F` of `R̃`.
* `QuantumGroup.UhB.map_cartan_rankOne`: the diagonal image of the Cartan part in rank one.
* `QuantumGroup.UhB.isUniversalRMatrix_rMatrixOp_C`: the universal R-matrix over a commutative
  `ℚ`-algebra.
-/

namespace QuantumGroup

namespace UhB

open PowerSeries Kronecker

section Entries

variable {R : Type*} [CommRing R]

/-- The entry of `1 + c • F ⊗ E` that carries `F ⊗ E` is `c`. -/
theorem one_add_smul_kronecker_F_E_apply (c : R) :
    (1 + c • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R))) (1, 0) (0, 1) = c := by
  simp [Matrix.add_apply, Matrix.smul_apply]

/-- The entry of `1 + c • F ⊗ E` that would carry `E ⊗ F` is `0`. -/
theorem one_add_smul_kronecker_F_E_apply_swap (c : R) :
    (1 + c • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R))) (0, 1) (1, 0) = 0 := by
  simp [Matrix.add_apply, Matrix.smul_apply]

/-- The entry of `1 + c • E ⊗ F` that would carry `F ⊗ E` is `0`. -/
theorem one_add_smul_kronecker_E_F_apply_swap (c : R) :
    (1 + c • ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
      (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R))) (1, 0) (0, 1) = 0 := by
  simp [Matrix.add_apply, Matrix.smul_apply]

/-- The matrices `1 + c • F ⊗ E` and `1 - c • F ⊗ E` are inverse to each other. -/
theorem one_sub_mul_one_add_smul_kronecker_F_E (c : R) :
    (1 - c • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
        (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R))) *
      (1 + c • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
        (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R))) = 1 := by
  have hN : ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R)) *
      ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
        (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R)) = 0 := by
    rw [← Matrix.mul_kronecker_mul]
    have h0 : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) * !![0, 0; 1, 0] = 0 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp
    rw [h0, Matrix.zero_kronecker]
  rw [sub_mul, mul_add, mul_add, one_mul, mul_one, one_mul, smul_mul_smul_comm, hN, smul_zero,
    add_zero]
  abel

end Entries

section Singleton

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)
  (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
  (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)

/-- Along a one-letter word the root part `R̃` is the single `q`-exponential
`exp_{p⁻²} ((p - p⁻¹) • E_i ⊗̂ F_i)`, `p = e^{-t h d_i}`. -/
theorem rMatrix.quasi_singleton (i : I) :
    rMatrix.quasi k C t [i] =
      Hadic.qExp k (((q k (-t) ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
        ((((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          Hadic.tmul k (E k C t i) (F k C t i)) := by
  have h : rMatrix.quasi k C t [i] =
      Hadic.qExp k (((q k (-t) ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
        ((((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          Hadic.tmul k
            (rootVectorE (q k (-t)) C (E k C t) (F k C t)
              (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
              (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t)) [i] ⟨0, Nat.succ_pos _⟩)
            (rootVectorF (q k (-t)) C (E k C t) (F k C t)
              (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
              (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t)) [i] ⟨0, Nat.succ_pos _⟩)) * 1 :=
    rfl
  rw [h, mul_one, rootVectorE_cons_zero, rootVectorF_cons_zero]

variable {k C t}

/-- In the tensor square of the vector representation the root part `R̃` of the one-letter word
is `1 + (p - p⁻¹) • E ⊗ F`, `p = e^{-t h d_i}`. -/
theorem map_quasi_singleton (i : I) (hE : ρ (E k C t i) = !![0, 1; 0, 0])
    (hF : ρ (F k C t i) = !![0, 0; 1, 0]) (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b) :
    Φ (rMatrix.quasi k C t [i]) =
      1 + (((q k (-t) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k (-t) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
        ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
          (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) := by
  rw [rMatrix.quasi_singleton,
    map_qExp_smul_tmul_E_F ρ Φ hΦ i hE hF _ (exists_q_pow_sub_inv_eq k (-t) (C.d i))]

/-- In the tensor square of the vector representation the inverse `Θ⁻¹` of the quasi-R-matrix
of the one-letter word is `1 + (v - v⁻¹) • F ⊗ E`, `v = e^{t h d_i}`. -/
theorem map_inverse_quasiRMatrixOp_singleton (i : I) (hE : ρ (E k C t i) = !![0, 1; 0, 0])
    (hF : ρ (F k C t i) = !![0, 0; 1, 0]) (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b) :
    Φ (Ring.inverse (quasiRMatrixOp k C t [i])) =
      1 + (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
        ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) := by
  have h : (List.ofFn fun r : Fin [i].length =>
        Hadic.qExp k (((q k t ^ C.d ([i].get r)) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
          ((((q k t ^ C.d ([i].get r) : k⟦X⟧ˣ) : k⟦X⟧) -
              (((q k t ^ C.d ([i].get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
            Hadic.tmul k (negRootVector k C t [i] r) (posRootVector k C t [i] r))).prod =
      Hadic.qExp k (((q k t ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
        ((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          Hadic.tmul k
            (rootVectorF (q k t) C (E k C t) (F k C t)
              (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t))
              (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) [i] ⟨0, Nat.succ_pos _⟩)
            (rootVectorE (q k t) C (E k C t) (F k C t)
              (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t))
              (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) [i] ⟨0, Nat.succ_pos _⟩)) *
        1 :=
    rfl
  have hsq : ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) ^ 2 = 0 := kronecker_F_E_sq k
  obtain ⟨c', hc'⟩ := exists_q_pow_sub_inv_eq k t (C.d i)
  rw [inverse_quasiRMatrixOp, completedTensorComm_map_quasi, h, mul_one, rootVectorE_cons_zero,
    rootVectorF_cons_zero, hc',
    Hadic.map_qExp_of_sq_eq_zero k _ _
      ⟨c' • Hadic.tmul k (F k C t i) (E k C t i), by rw [mul_smul]⟩
      (by rw [map_smul, hΦ, hE, hF, smul_pow, hsq, smul_zero]),
    map_smul, hΦ, hE, hF]

/-- In the tensor square of the vector representation the quasi-R-matrix `Θ` of the one-letter
word is `1 - (v - v⁻¹) • F ⊗ E`, `v = e^{t h d_i}`. -/
theorem map_quasiRMatrixOp_singleton (i : I) (hE : ρ (E k C t i) = !![0, 1; 0, 0])
    (hF : ρ (F k C t i) = !![0, 0; 1, 0]) (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b) :
    Φ (quasiRMatrixOp k C t [i]) =
      1 - (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
        ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) := by
  have h1 : Ring.inverse (quasiRMatrixOp k C t [i]) * quasiRMatrixOp k C t [i] = 1 := by
    rw [inverse_quasiRMatrixOp]
    exact completedTensorComm_map_quasi_mul_quasiRMatrixOp k C t [i]
  have h2 := congrArg Φ h1
  rw [map_mul, map_one, map_inverse_quasiRMatrixOp_singleton ρ Φ i hE hF hΦ] at h2
  have h3 := congrArg ((1 - (((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) -
      (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
        (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧))) * ·) h2
  beta_reduce at h3
  rw [← mul_assoc, one_sub_mul_one_add_smul_kronecker_F_E, one_mul, mul_one] at h3
  exact h3

end Singleton

section Coefficients

variable {I : Type*} [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  {C : CartanDatum I} {t : k⟦X⟧}
  (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
  (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)

/-- The entry of the image of `Θ⁻¹` along a one-letter word that carries `F ⊗ E` is
`v - v⁻¹`, with linear coefficient `2 d_i` times the constant coefficient of `t`. -/
theorem coeff_one_map_inverse_quasiRMatrixOp_singleton (i : I)
    (hE : ρ (E k C t i) = !![0, 1; 0, 0]) (hF : ρ (F k C t i) = !![0, 0; 1, 0])
    (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b) :
    coeff 1 (Φ (Ring.inverse (quasiRMatrixOp k C t [i])) (1, 0) (0, 1)) =
      2 * C.d i * constantCoeff t := by
  rw [map_inverse_quasiRMatrixOp_singleton ρ Φ i hE hF hΦ, one_add_smul_kronecker_F_E_apply,
    coeff_one_q_pow_sub_inv]

/-- The entry of the image of `Θ` along a one-letter word that carries `F ⊗ E` is
`-(v - v⁻¹)`, with linear coefficient `-2 d_i` times the constant coefficient of `t`. -/
theorem coeff_one_map_quasiRMatrixOp_singleton (i : I)
    (hE : ρ (E k C t i) = !![0, 1; 0, 0]) (hF : ρ (F k C t i) = !![0, 0; 1, 0])
    (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b) :
    coeff 1 (Φ (quasiRMatrixOp k C t [i]) (1, 0) (0, 1)) = -(2 * C.d i * constantCoeff t) := by
  rw [map_quasiRMatrixOp_singleton ρ Φ i hE hF hΦ, sub_eq_add_neg, ← neg_smul,
    one_add_smul_kronecker_F_E_apply, map_neg, coeff_one_q_pow_sub_inv]

/-- The image of `Θ` along a one-letter word has no entry at the place of `E ⊗ F`. -/
theorem map_quasiRMatrixOp_singleton_apply_swap (i : I)
    (hE : ρ (E k C t i) = !![0, 1; 0, 0]) (hF : ρ (F k C t i) = !![0, 0; 1, 0])
    (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b) :
    Φ (quasiRMatrixOp k C t [i]) (0, 1) (1, 0) = 0 := by
  rw [map_quasiRMatrixOp_singleton ρ Φ i hE hF hΦ, sub_eq_add_neg, ← neg_smul,
    one_add_smul_kronecker_F_E_apply_swap]

/-- The image of `Θ⁻¹` along a one-letter word has no entry at the place of `E ⊗ F`. -/
theorem map_inverse_quasiRMatrixOp_singleton_apply_swap (i : I)
    (hE : ρ (E k C t i) = !![0, 1; 0, 0]) (hF : ρ (F k C t i) = !![0, 0; 1, 0])
    (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b) :
    Φ (Ring.inverse (quasiRMatrixOp k C t [i])) (0, 1) (1, 0) = 0 := by
  rw [map_inverse_quasiRMatrixOp_singleton ρ Φ i hE hF hΦ,
    one_add_smul_kronecker_F_E_apply_swap]

/-- The image of the root part `R̃` along a one-letter word has no entry at the place of
`F ⊗ E`. -/
theorem map_quasi_singleton_apply (i : I)
    (hE : ρ (E k C t i) = !![0, 1; 0, 0]) (hF : ρ (F k C t i) = !![0, 0; 1, 0])
    (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b) :
    Φ (rMatrix.quasi k C t [i]) (1, 0) (0, 1) = 0 := by
  rw [map_quasi_singleton ρ Φ i hE hF hΦ, one_add_smul_kronecker_E_F_apply_swap]

variable (k C t) in
/-- Along the empty word the inverse of the quasi-R-matrix is `1`. -/
theorem inverse_quasiRMatrixOp_nil : Ring.inverse (quasiRMatrixOp k C t []) = 1 := by
  rw [inverse_quasiRMatrixOp]
  exact (congrArg _ (map_one _)).trans (map_one _)

end Coefficients

section RankOne

variable {I : Type*} [Fintype I] [DecidableEq I] [Subsingleton I] {k : Type*} [CommRing k]
  [Algebra ℚ k] {C : CartanDatum I} {t : k⟦X⟧}
  (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
  (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧]
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)

/-- In rank one the Cartan part `exp (s h (d / 2) • H ⊗̂ H)` is sent to the diagonal matrix with
the entries `e^{± s h d / 2}` by every `Φ` with `Φ (a ⊗̂ b) = ρ a ⊗ₖ ρ b`, for a representation
`ρ` in which `H` acts by `diag (1, -1)`. -/
theorem map_cartan_rankOne (i : I) (hH : ρ (H k C t i) = !![1, 0; 0, -1])
    (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b) (s : k⟦X⟧) :
    Φ (rMatrix.cartan k C t s) =
      Matrix.diagonal fun ab : Fin 2 × Fin 2 =>
        ((q k (s * PowerSeries.C (algebraMap ℚ k (C.d i / 2)) *
          (![1, -1] ab.1 * ![1, -1] ab.2)) : k⟦X⟧ˣ) : k⟦X⟧) := by
  have hd : (C.d i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
  have h : (C.d i : ℚ) * rMatrix.invPairing C i i * C.d i = C.d i / 2 := by
    rw [rMatrix.invPairing, Matrix.inv_subsingleton, Matrix.diagonal_apply_eq,
      Ring.inverse_eq_inv', Matrix.of_apply, CartanDatum.pairing, C.cartan_diag]
    push_cast
    field_simp
  unfold rMatrix.cartan
  rw [Fintype.sum_subsingleton _ i, Fintype.sum_subsingleton _ i, h,
    map_exp_smul_tmul_H_H ρ Φ hΦ i hH]

/-- In rank one, the image of the Cartan part times `x` has at an off-diagonal place the entry
of the image of `x` times a power series with constant coefficient `1`: the linear coefficients
agree when the entry of `x` has no constant coefficient. -/
theorem coeff_one_map_cartan_mul (i : I) (hH : ρ (H k C t i) = !![1, 0; 0, -1])
    (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b) (s : k⟦X⟧)
    (x : Hadic.completedTensor k (UhB k C t) (UhB k C t)) (a b : Fin 2 × Fin 2)
    (hx : constantCoeff (Φ x a b) = 0) :
    coeff 1 (Φ (rMatrix.cartan k C t s * x) a b) = coeff 1 (Φ x a b) := by
  rw [map_mul, map_cartan_rankOne ρ Φ i hH hΦ, Matrix.diagonal_mul, coeff_one_mul, hx,
    constantCoeff_q, mul_zero, zero_add, mul_one]

/-- In rank one, the image of the Cartan part times `x` vanishes at every place where the image
of `x` does. -/
theorem map_cartan_mul_apply_eq_zero (i : I) (hH : ρ (H k C t i) = !![1, 0; 0, -1])
    (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b) (s : k⟦X⟧)
    (x : Hadic.completedTensor k (UhB k C t) (UhB k C t)) (a b : Fin 2 × Fin 2)
    (hx : Φ x a b = 0) : Φ (rMatrix.cartan k C t s * x) a b = 0 := by
  rw [map_mul, map_cartan_rankOne ρ Φ i hH hΦ, Matrix.diagonal_mul, hx, mul_zero]

/-- In rank one, the entry of the image of `D Θ⁻¹` along the one-letter word that carries
`F ⊗ E` has the linear coefficient `2 d` times the constant coefficient of `t`. -/
theorem coeff_one_map_rMatrixOp_singleton (hC : C.IsFiniteType) (i : I)
    (hE : ρ (E k C t i) = !![0, 1; 0, 0]) (hF : ρ (F k C t i) = !![0, 0; 1, 0])
    (hH : ρ (H k C t i) = !![1, 0; 0, -1]) (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b) :
    coeff 1 (Φ (rMatrixOp k C t hC [i]) (1, 0) (0, 1)) = 2 * C.d i * constantCoeff t := by
  have h : rMatrixOp k C t hC [i] =
      rMatrix.cartan k C t t * Ring.inverse (quasiRMatrixOp k C t [i]) := rfl
  rw [h, coeff_one_map_cartan_mul ρ Φ i hH hΦ,
    coeff_one_map_inverse_quasiRMatrixOp_singleton ρ Φ i hE hF hΦ]
  rw [map_inverse_quasiRMatrixOp_singleton ρ Φ i hE hF hΦ, one_add_smul_kronecker_F_E_apply,
    constantCoeff_q_pow_sub_inv]

/-- In rank one, the image of `D Θ⁻¹` along the one-letter word has no entry at the place of
`E ⊗ F`. -/
theorem map_rMatrixOp_singleton_apply_swap (hC : C.IsFiniteType) (i : I)
    (hE : ρ (E k C t i) = !![0, 1; 0, 0]) (hF : ρ (F k C t i) = !![0, 0; 1, 0])
    (hH : ρ (H k C t i) = !![1, 0; 0, -1]) (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b) :
    Φ (rMatrixOp k C t hC [i]) (0, 1) (1, 0) = 0 :=
  map_cartan_mul_apply_eq_zero ρ Φ i hH hΦ t _ _ _
    (map_inverse_quasiRMatrixOp_singleton_apply_swap ρ Φ i hE hF hΦ)

/-- In rank one, the entry of the image of `D Θ` along the one-letter word that carries `F ⊗ E`
has the linear coefficient `-2 d` times the constant coefficient of `t`. -/
theorem coeff_one_map_cartan_mul_quasiRMatrixOp_singleton (i : I)
    (hE : ρ (E k C t i) = !![0, 1; 0, 0]) (hF : ρ (F k C t i) = !![0, 0; 1, 0])
    (hH : ρ (H k C t i) = !![1, 0; 0, -1]) (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b)
    (s : k⟦X⟧) :
    coeff 1 (Φ (rMatrix.cartan k C t s * quasiRMatrixOp k C t [i]) (1, 0) (0, 1)) =
      -(2 * C.d i * constantCoeff t) := by
  rw [coeff_one_map_cartan_mul ρ Φ i hH hΦ,
    coeff_one_map_quasiRMatrixOp_singleton ρ Φ i hE hF hΦ]
  rw [map_quasiRMatrixOp_singleton ρ Φ i hE hF hΦ, sub_eq_add_neg, ← neg_smul,
    one_add_smul_kronecker_F_E_apply, map_neg, constantCoeff_q_pow_sub_inv, neg_zero]

end RankOne

section Universal

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **The element `D Θ⁻¹` over a commutative `ℚ`-algebra.**  For a Cartan datum of finite type
and a reduced word `w` of the longest element of the Weyl group, the element `D Θ⁻¹` along `w`
is a universal R-matrix for the coproduct of `UhB k C t` over every commutative `ℚ`-algebra
`k`, at every constant parameter `t = c` with `c` a unit of `k`. -/
theorem isUniversalRMatrix_rMatrixOp_C (k : Type*) [CommRing k] [Algebra ℚ k]
    (C : CartanDatum I) (hC : C.IsFiniteType) {c : k} (hc : IsUnit c) {w : List I}
    (hw : C.IsLongestWord w) :
    Hadic.IsUniversalRMatrix k (comul k C (PowerSeries.C c))
      (rMatrixOp k C (PowerSeries.C c) hC w) := by
  have ht : constantCoeff (-1 : ℚ⟦X⟧) ≠ 0 := by
    rw [map_neg, map_one]
    exact neg_ne_zero.mpr one_ne_zero
  have h₀ := isUniversalRMatrix_mul_cartan ℚ (-1 : ℚ⟦X⟧) hC.isUnit_det_pairing
    (rMatrix.isUnit_quasi ℚ C (-1) w) (rMatrix.quasi_mul_H ℚ C (-1) w)
    (rMatrix.quasi_mul_E ℚ C (-1) ht hw) (rMatrix.quasi_mul_F ℚ C (-1) ht hw)
    (rMatrix.isTwistedBicharacter_quasi ℚ C (-1) ht hw)
  have e : rMatrix.cartan ℚ C (-1) (-(-1)) = rMatrix.cartan ℚ C (-1) 1 :=
    congrArg (rMatrix.cartan ℚ C (-1)) (neg_neg 1)
  rw [e] at h₀
  exact isUniversalRMatrix_rMatrixOp_of_rat k C hC hc w h₀

end Universal

end UhB

end QuantumGroup
