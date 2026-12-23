/-
The clasp element of the h-adic quantum group of rank one in the tensor product of the dual of
a standard representation with a standard representation, and the values of the Hopf link
pairing.
-/
import Canon.Lemmas.QuantumGroup.UhDualStandardRep
import Canon.Lemmas.Hadic.DrinfeldCoproduct
import Canon.Lemmas.QuantumGroup.RMatrix.VectorValues
import Canon.Lemmas.RootSystem.RankOneWord
import Canon.Lemmas.Matrix.TraceSnd
import Canon.Hadic.Core

/-!
# The values `[(m + 1)(n + 1)]` of the Hopf link pairing

Let `R = D Θ⁻¹` be the universal R-matrix of the `h`-adic quantum group of rank one along the
one-letter word, `V_n` its representation of rank `n + 1` and `V_m^*` the dual of `V_m`.  The
element `R₂₁ R` commutes with the coproducts, so that the partial trace over `V_n` of
`(1 ⊗ K⁻¹) R₂₁ R` commutes with `H` and `F` on `V_m^*` and is a scalar; on the lowest vector of
`V_m^*` the quasi-R-matrix acts trivially and the scalar is read off the Cartan part.

## Main results

* `Matrix.pow_eq_zero_of_weight`: a matrix that raises a bounded weight is nilpotent.
* `Hadic.qExp_apply_of_col_eq_zero`, `Hadic.qExp_apply_of_row_eq_zero`: a column, a row of the
  `q`-exponential of a nilpotent matrix.
* `QuantumGroup.UhB.tensorRep_cartan`: the Cartan part in a tensor product of two
  representations with diagonal `H`.
* `QuantumGroup.UhB.inverse_quasiRMatrixOp_singleton`: `Θ⁻¹` is a `q`-exponential.
* `QuantumGroup.qInt_zpow_mul_qInt`: `[a] [b]_{v^a} = [a b]`.
* `QuantumGroup.UhB.trace_kronecker_mul_tensorRep_clasp`: the trace of `(K ⊗ K⁻¹) R₂₁ R` over
  `V_m^* ⊗ V_n` is `[(m + 1)(n + 1)]`.
* `QuantumGroup.UhB.completedTensorForm_trace_claspElement`: the tensor product of the quantum
  traces in `V_m` and `V_n` takes the value `[(m + 1)(n + 1)]` on `(S ⊗̂ id)(R₂₁ R)`.
* `QuantumGroup.UhB.trace_kronecker_mul_tensorRep_clasp_nil`: the same trace for the Cartan part
  alone.
-/

namespace Matrix

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A square matrix that raises a weight with values in `0, …, d` by one is nilpotent: its
power `d + 1` vanishes. -/
theorem pow_eq_zero_of_weight (M : Matrix ι ι R) (w : ι → ℕ) (d : ℕ) (hw : ∀ a, w a ≤ d)
    (hM : ∀ a b, w b ≠ w a + 1 → M a b = 0) : M ^ (d + 1) = 0 := by
  have key : ∀ (j : ℕ) (a b : ι), w b ≠ w a + j → (M ^ j) a b = 0 := by
    intro j
    induction j with
    | zero =>
      intro a b hab
      rw [pow_zero, Matrix.one_apply_ne]
      rintro rfl
      exact hab rfl
    | succ j ih =>
      intro a b hab
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : w c = w a + j
      · rw [hM c b (by omega), mul_zero]
      · rw [ih a c hc, zero_mul]
  ext a b
  rw [key (d + 1) a b (by have := hw b; omega), Matrix.zero_apply]

end Matrix

namespace Hadic

open PowerSeries

variable (k : Type*) [CommRing k] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `q`-exponential of a nilpotent matrix with a column of zeros has the column of the
identity matrix at that place. -/
theorem qExp_apply_of_col_eq_zero (p : k⟦X⟧)
    (hp : ∀ m : ℕ, IsUnit (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), p ^ l))
    (N : Matrix ι ι k⟦X⟧) (L : ℕ) (hN : N ^ (L + 1) = 0) (y : ι) (hy : ∀ x, N x y = 0) (x : ι) :
    qExp k p N x y = (1 : Matrix ι ι k⟦X⟧) x y := by
  rw [qExp_eq_sum_range k p (L + 1) fun m hm => qExpTerm_eq_zero_of_pow_eq_zero k p hN hm,
    Finset.sum_range_succ', Matrix.add_apply, Matrix.sum_apply, qExpTerm_eq_smul k p (hp 0),
    Finset.sum_eq_zero, zero_add]
  · simp
  · intro i _
    rw [qExpTerm_eq_smul k p (hp (i + 1)), Matrix.smul_apply, pow_succ, Matrix.mul_apply,
      Finset.sum_eq_zero fun z _ => by rw [hy z, mul_zero], smul_zero]

/-- The `q`-exponential of a nilpotent matrix with a row of zeros has the row of the identity
matrix at that place. -/
theorem qExp_apply_of_row_eq_zero (p : k⟦X⟧)
    (hp : ∀ m : ℕ, IsUnit (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), p ^ l))
    (N : Matrix ι ι k⟦X⟧) (L : ℕ) (hN : N ^ (L + 1) = 0) (x : ι) (hx : ∀ y, N x y = 0) (y : ι) :
    qExp k p N x y = (1 : Matrix ι ι k⟦X⟧) x y := by
  rw [qExp_eq_sum_range k p (L + 1) fun m hm => qExpTerm_eq_zero_of_pow_eq_zero k p hN hm,
    Finset.sum_range_succ', Matrix.add_apply, Matrix.sum_apply, qExpTerm_eq_smul k p (hp 0),
    Finset.sum_eq_zero, zero_add]
  · simp
  · intro i _
    rw [qExpTerm_eq_smul k p (hp (i + 1)), Matrix.smul_apply, pow_succ', Matrix.mul_apply,
      Finset.sum_eq_zero fun z _ => by rw [hx z, zero_mul], smul_zero]

end Hadic

namespace QuantumGroup

namespace UhB

open PowerSeries Kronecker

section General

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  {C : CartanDatum I} {t : k⟦X⟧} {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b]
  [DecidableEq b] (ρ₁ : UhB k C t →ₐ[k⟦X⟧] Matrix a a k⟦X⟧)
  (ρ₂ : UhB k C t →ₐ[k⟦X⟧] Matrix b b k⟦X⟧)

omit [Fintype I] [DecidableEq I] in
/-- In the tensor product of two representations in which `H_i` acts by diagonal matrices, the
exponential of `h s c • H_i ⊗̂ H_i` is the diagonal matrix with the entries `e^{h s c l₁ l₂}` at
the products of the diagonal entries. -/
theorem tensorRep_exp_smul_tmul_H_H (i : I) {l₁ : a → k⟦X⟧} {l₂ : b → k⟦X⟧}
    (h₁ : ρ₁ (H k C t i) = Matrix.diagonal l₁) (h₂ : ρ₂ (H k C t i) = Matrix.diagonal l₂)
    (s c : k⟦X⟧) :
    Hadic.tensorRep k ρ₁ ρ₂
        (Hadic.exp k ((X * s : k⟦X⟧) • (c • Hadic.tmul k (H k C t i) (H k C t i)))) =
      Matrix.diagonal fun x : a × b => ((q k (s * c * (l₁ x.1 * l₂ x.2)) : k⟦X⟧ˣ) : k⟦X⟧) := by
  rw [Hadic.map_exp k _ ⟨s • (c • Hadic.tmul k (H k C t i) (H k C t i)), by rw [mul_smul]⟩,
    map_smul, map_smul, Hadic.tensorRep_tmul, h₁, h₂, Matrix.diagonal_kronecker_diagonal]
  have hd : ((X * s : k⟦X⟧) • c • Matrix.diagonal fun x : a × b => l₁ x.1 * l₂ x.2) =
      Matrix.diagonal fun x : a × b => X * (s * c * (l₁ x.1 * l₂ x.2)) := by
    rw [← Matrix.diagonal_smul, ← Matrix.diagonal_smul]
    congr 1
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hd, Hadic.exp_diagonal k fun x => by simp]
  rfl

/-- In rank one, in the tensor product of two representations in which `H` acts by diagonal
matrices, the Cartan part `exp (s h (d / 2) • H ⊗̂ H)` is the diagonal matrix with the entries
`e^{s h (d / 2) l₁ l₂}`. -/
theorem tensorRep_cartan [Subsingleton I] (i : I) {l₁ : a → k⟦X⟧} {l₂ : b → k⟦X⟧}
    (h₁ : ρ₁ (H k C t i) = Matrix.diagonal l₁) (h₂ : ρ₂ (H k C t i) = Matrix.diagonal l₂)
    (s : k⟦X⟧) :
    Hadic.tensorRep k ρ₁ ρ₂ (rMatrix.cartan k C t s) =
      Matrix.diagonal fun x : a × b =>
        ((q k (s * PowerSeries.C (algebraMap ℚ k (C.d i / 2)) * (l₁ x.1 * l₂ x.2)) : k⟦X⟧ˣ) :
          k⟦X⟧) := by
  have hd : (C.d i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
  have h : (C.d i : ℚ) * rMatrix.invPairing C i i * C.d i = C.d i / 2 := by
    rw [rMatrix.invPairing, Matrix.inv_subsingleton, Matrix.diagonal_apply_eq,
      Ring.inverse_eq_inv', Matrix.of_apply, CartanDatum.pairing, C.cartan_diag]
    push_cast
    field_simp
  unfold rMatrix.cartan
  rw [Fintype.sum_subsingleton _ i, Fintype.sum_subsingleton _ i, h,
    tensorRep_exp_smul_tmul_H_H ρ₁ ρ₂ i h₁ h₂]

omit [Fintype I] in
/-- Along a one-letter word the inverse `Θ⁻¹` of the quasi-R-matrix is the single
`q`-exponential `exp_{v⁻²} ((v - v⁻¹) • F_i ⊗̂ E_i)`, `v = e^{t h d_i}`. -/
theorem inverse_quasiRMatrixOp_singleton (i : I) :
    Ring.inverse (quasiRMatrixOp k C t [i]) =
      Hadic.qExp k (((q k t ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
        ((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          Hadic.tmul k (F k C t i) (E k C t i)) := by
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
  rw [inverse_quasiRMatrixOp, completedTensorComm_map_quasi, h, mul_one, rootVectorE_cons_zero,
    rootVectorF_cons_zero]

omit [Fintype I] [DecidableEq I] in
/-- The numbers `(m)_p!` at the base `p = v⁻²`, `v = e^{t h d_i}`, are units of `k⟦X⟧`. -/
theorem isUnit_prod_sum_range_q_pow_zpow (i : I) (m : ℕ) :
    IsUnit (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1),
      (((q k t ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧) ^ l) :=
  Hadic.isUnit_prod_sum_range_pow
    (by rw [← zpow_natCast, ← zpow_mul]; exact constantCoeff_q_zpow k t _) m

omit [Fintype I] in
/-- In the tensor product of two representations, the inverse `Θ⁻¹` of the quasi-R-matrix of
the one-letter word is the `q`-exponential `exp_{v⁻²} ((v - v⁻¹) • F ⊗ E)` of matrices. -/
theorem tensorRep_inverse_quasiRMatrixOp_singleton (i : I) :
    Hadic.tensorRep k ρ₁ ρ₂ (Ring.inverse (quasiRMatrixOp k C t [i])) =
      Hadic.qExp k (((q k t ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
        ((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
          (ρ₁ (F k C t i) ⊗ₖ ρ₂ (E k C t i))) := by
  obtain ⟨c', hc'⟩ := exists_q_pow_sub_inv_eq k t (C.d i)
  rw [inverse_quasiRMatrixOp_singleton, hc',
    Hadic.map_qExp k _ _ (isUnit_prod_sum_range_q_pow_zpow i)
      ⟨c' • Hadic.tmul k (F k C t i) (E k C t i), by rw [mul_smul]⟩,
    map_smul, Hadic.tensorRep_tmul]

/-- In rank one, a column of the image of `R = D Θ⁻¹` along the one-letter word at a place
killed by `F` in the first factor is the column of the Cartan part. -/
theorem tensorRep_rMatrixOp_apply_of_col [Subsingleton I] (hC : C.IsFiniteType) (i : I)
    {l₁ : a → k⟦X⟧} {l₂ : b → k⟦X⟧} (h₁ : ρ₁ (H k C t i) = Matrix.diagonal l₁)
    (h₂ : ρ₂ (H k C t i) = Matrix.diagonal l₂) (L : ℕ)
    (hN : (ρ₁ (F k C t i) ⊗ₖ ρ₂ (E k C t i)) ^ (L + 1) = 0) (y : a × b)
    (hy : ∀ x : a, ρ₁ (F k C t i) x y.1 = 0) (x : a × b) :
    Hadic.tensorRep k ρ₁ ρ₂ (rMatrixOp k C t hC [i]) x y =
      if x = y then
        ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2)) * (l₁ y.1 * l₂ y.2)) : k⟦X⟧ˣ) :
          k⟦X⟧)
      else 0 := by
  have h : rMatrixOp k C t hC [i] =
      rMatrix.cartan k C t t * Ring.inverse (quasiRMatrixOp k C t [i]) := rfl
  rw [h, map_mul, tensorRep_cartan ρ₁ ρ₂ i h₁ h₂, tensorRep_inverse_quasiRMatrixOp_singleton,
    Matrix.diagonal_mul,
    Hadic.qExp_apply_of_col_eq_zero k _ (isUnit_prod_sum_range_q_pow_zpow i) _ L
      (by rw [smul_pow, hN, smul_zero]) y
      (fun z => by rw [Matrix.smul_apply, Matrix.kroneckerMap_apply, hy, zero_mul, smul_zero]) x,
    Matrix.one_apply]
  split_ifs with hxy
  · rw [hxy, mul_one]
  · rw [mul_zero]

/-- In rank one, a row of the image of `R = D Θ⁻¹` along the one-letter word at a place whose
row of `E` in the second factor vanishes is the row of the Cartan part. -/
theorem tensorRep_rMatrixOp_apply_of_row [Subsingleton I] (hC : C.IsFiniteType) (i : I)
    {l₁ : a → k⟦X⟧} {l₂ : b → k⟦X⟧} (h₁ : ρ₁ (H k C t i) = Matrix.diagonal l₁)
    (h₂ : ρ₂ (H k C t i) = Matrix.diagonal l₂) (L : ℕ)
    (hN : (ρ₁ (F k C t i) ⊗ₖ ρ₂ (E k C t i)) ^ (L + 1) = 0) (x : a × b)
    (hx : ∀ y : b, ρ₂ (E k C t i) x.2 y = 0) (y : a × b) :
    Hadic.tensorRep k ρ₁ ρ₂ (rMatrixOp k C t hC [i]) x y =
      if x = y then
        ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2)) * (l₁ x.1 * l₂ x.2)) : k⟦X⟧ˣ) :
          k⟦X⟧)
      else 0 := by
  have h : rMatrixOp k C t hC [i] =
      rMatrix.cartan k C t t * Ring.inverse (quasiRMatrixOp k C t [i]) := rfl
  rw [h, map_mul, tensorRep_cartan ρ₁ ρ₂ i h₁ h₂, tensorRep_inverse_quasiRMatrixOp_singleton,
    Matrix.diagonal_mul,
    Hadic.qExp_apply_of_row_eq_zero k _ (isUnit_prod_sum_range_q_pow_zpow i) _ L
      (by rw [smul_pow, hN, smul_zero]) x
      (fun z => by rw [Matrix.smul_apply, Matrix.kroneckerMap_apply, hx, mul_zero, smul_zero]) y,
    Matrix.one_apply]
  split_ifs with hxy
  · rw [mul_one]
  · rw [mul_zero]

end General

end UhB

end QuantumGroup

namespace QuantumGroup

open PowerSeries Kronecker

section QInt

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- The sum of the powers `v^(-(m - 2 a))`, `a = 0, …, m`, is the quantum integer `[m + 1]`. -/
theorem sum_zpow_neg_eq_qInt (m : ℕ) :
    ∑ a : Fin (m + 1), ((v ^ (-((m : ℤ) - 2 * (a : ℕ))) : Rˣ) : R) = qInt v ((m + 1 : ℕ) : ℤ) := by
  rw [← qInt_inv, qInt_natCast,
    Fin.sum_univ_eq_sum_range (fun a => ((v ^ (-((m : ℤ) - 2 * (a : ℕ))) : Rˣ) : R)) (m + 1)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inv_zpow, ← zpow_neg]
  exact val_zpow_congr v (by push_cast; ring)

/-- `[a] [b]_{v^a} = [a b]` when `v - v⁻¹` is not a zero divisor. -/
theorem qInt_zpow_mul_qInt [IsDomain R] (hv : (v : R) - ((v⁻¹ : Rˣ) : R) ≠ 0) (a b : ℤ) :
    qInt (v ^ a) b * qInt v a = qInt v (a * b) := by
  have h1 := sub_inv_mul_qInt v a
  have h2 := sub_inv_mul_qInt (v ^ a) b
  have h3 := sub_inv_mul_qInt v (a * b)
  rw [← zpow_neg, ← zpow_mul, ← zpow_mul, mul_neg] at h2
  refine mul_left_cancel₀ hv ?_
  rw [h3, ← h2, ← h1]
  ring

end QInt

namespace UhB

section Exponent

variable (k : Type*) [CommRing k] [Algebra ℚ k] (t : k⟦X⟧)

/-- `e^{(s z) h} = (e^{s h})^z` for an integer `z`. -/
theorem q_mul_C_intCast (s : k⟦X⟧) (z : ℤ) : q k (s * PowerSeries.C (z : k)) = q k s ^ z := by
  ext1
  rw [q_zpow_val, q_val]
  congr 1
  ring

/-- The two entries `e^{t h (d / 2) z₁ z₂}` of the Cartan parts multiply to `(q^d)^(z₁ z₂)`. -/
theorem q_mul_q_eq_zpow (d : ℕ) (z₁ z₂ : ℤ) :
    ((q k (t * PowerSeries.C (algebraMap ℚ k (d / 2)) *
        (PowerSeries.C (z₂ : k) * PowerSeries.C (z₁ : k))) : k⟦X⟧ˣ) : k⟦X⟧) *
      ((q k (t * PowerSeries.C (algebraMap ℚ k (d / 2)) *
        (PowerSeries.C (z₁ : k) * PowerSeries.C (z₂ : k))) : k⟦X⟧ˣ) : k⟦X⟧) =
      (((q k t ^ d) ^ (z₁ * z₂) : k⟦X⟧ˣ) : k⟦X⟧) := by
  have hc : (2 : k⟦X⟧) * PowerSeries.C (algebraMap ℚ k ((d : ℚ) / 2)) = PowerSeries.C (d : k) := by
    rw [← map_ofNat (PowerSeries.C : k →+* k⟦X⟧) 2, ← map_mul, ← map_ofNat (algebraMap ℚ k) 2,
      ← map_mul, mul_div_cancel₀ _ (two_ne_zero' ℚ), map_natCast]
  have hs : (2 : ℕ) • (t * PowerSeries.C (algebraMap ℚ k (d / 2)) *
      (PowerSeries.C (z₁ : k) * PowerSeries.C (z₂ : k))) =
      (d • t) * PowerSeries.C ((z₁ * z₂ : ℤ) : k) := by
    rw [nsmul_eq_mul, nsmul_eq_mul, Int.cast_mul, map_mul, ← map_natCast (PowerSeries.C : k →+* k⟦X⟧) d,
      ← hc]
    push_cast
    ring
  rw [mul_comm (PowerSeries.C (z₂ : k)) (PowerSeries.C (z₁ : k)), ← Units.val_mul, ← pow_two,
    ← q_nsmul_eq, hs, q_mul_C_intCast, q_nsmul_eq]

end Exponent

end UhB

end QuantumGroup

namespace QuantumGroup

namespace UhB

open PowerSeries Kronecker

section Value

variable {I : Type*} [Fintype I] [DecidableEq I] [Subsingleton I] {k : Type*} [Field k]
  [CharZero k] (C : CartanDatum I) {t : k⟦X⟧} (ht : constantCoeff t ≠ 0) (hC : C.IsFiniteType)
  (i : I) (m n : ℕ)

omit [Fintype I] [DecidableEq I] in
/-- In `V_n` the element `H` is diagonal with entries `n - 2 b`. -/
theorem stdRep_H_eq_diagonal :
    stdRep k C t n ht (H k C t i) = Matrix.diagonal fun b : Fin (n + 1) =>
      (PowerSeries.C ((((n : ℤ) - 2 * (b : ℕ) : ℤ) : k)) : k⟦X⟧) :=
  stdRep_H C ht i

omit [Fintype I] [DecidableEq I] in
/-- In the dual of `V_m` the element `H` is diagonal with entries `-(m - 2 a)`. -/
theorem dualStdRep_H_eq_diagonal :
    dualStdRep k C t m ht (H k C t i) = Matrix.diagonal fun a : Fin (m + 1) =>
      (PowerSeries.C (((-((m : ℤ) - 2 * (a : ℕ)) : ℤ) : k)) : k⟦X⟧) := by
  have e : (fun a : Fin (m + 1) =>
      (PowerSeries.C (((-((m : ℤ) - 2 * (a : ℕ)) : ℤ) : k)) : k⟦X⟧)) =
      fun a : Fin (m + 1) => -(PowerSeries.C ((((m : ℤ) - 2 * (a : ℕ) : ℤ) : k)) : k⟦X⟧) := by
    funext a
    rw [Int.cast_neg, map_neg]
  rw [dualStdRep_H, stdH, e, Matrix.diagonal_neg]

omit [Fintype I] [DecidableEq I] in
/-- The matrix of `F ⊗ E` on the tensor product of the dual of `V_m` with `V_n` is nilpotent. -/
theorem dualStdRep_F_kronecker_stdRep_E_pow :
    (dualStdRep k C t m ht (F k C t i) ⊗ₖ stdRep k C t n ht (E k C t i)) ^ (m + 1) = 0 :=
  Matrix.pow_eq_zero_of_weight _ (fun x => (x.1 : ℕ)) m (fun x => Nat.le_of_lt_succ x.1.2)
    fun x y hxy => by
      rw [Matrix.kroneckerMap_apply, dualStdRep_F_apply, if_neg hxy, zero_mul]

omit [Fintype I] [DecidableEq I] in
/-- The matrix of `F ⊗ E` on the tensor product of `V_n` with the dual of `V_m` is nilpotent. -/
theorem stdRep_F_kronecker_dualStdRep_E_pow :
    (stdRep k C t n ht (F k C t i) ⊗ₖ dualStdRep k C t m ht (E k C t i)) ^ (n + 1) = 0 :=
  Matrix.pow_eq_zero_of_weight _ (fun x => n - (x.1 : ℕ)) n (fun x => Nat.sub_le _ _)
    fun x y hxy => by
      rw [Matrix.kroneckerMap_apply, stdRep_F, stdF_apply,
        if_neg (by have := x.1.2; omega), zero_mul]

/-- The diagonal entries of `R₂₁ R` at the lowest vector `e_0` of the dual of `V_m`, tensored
with a basis vector `e_j` of `V_n`: the entry is `v^(-m (n - 2 j))`. -/
theorem tensorRep_clasp_apply_zero (j : Fin (n + 1)) :
    Hadic.tensorRep k (dualStdRep k C t m ht) (stdRep k C t n ht)
        (Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (rMatrixOp k C t hC [i]) *
          rMatrixOp k C t hC [i]) (0, j) (0, j) =
      (((q k t ^ C.d i) ^ (-(m : ℤ) * ((n : ℤ) - 2 * (j : ℕ))) : k⟦X⟧ˣ) : k⟦X⟧) := by
  have hcol := tensorRep_rMatrixOp_apply_of_col (dualStdRep k C t m ht) (stdRep k C t n ht) hC i
    (dualStdRep_H_eq_diagonal C ht i m) (stdRep_H_eq_diagonal C ht i n) m
    (dualStdRep_F_kronecker_stdRep_E_pow C ht i m n) (0, j)
    (fun x => by rw [dualStdRep_F_apply, if_neg (by simp)])
  have hrow := tensorRep_rMatrixOp_apply_of_row (stdRep k C t n ht) (dualStdRep k C t m ht) hC i
    (stdRep_H_eq_diagonal C ht i n) (dualStdRep_H_eq_diagonal C ht i m) n
    (stdRep_F_kronecker_dualStdRep_E_pow C ht i m n) (j, 0)
    (fun y => by rw [dualStdRep_E_apply, if_neg (by simp)]) (j, 0)
  rw [map_mul, Matrix.mul_apply, Finset.sum_eq_single (0, j)
      (fun z _ hz => by rw [hcol z, if_neg hz, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h),
    Hadic.tensorRep_completedTensorComm, hcol, if_pos rfl]
  change Hadic.tensorRep k (stdRep k C t n ht) (dualStdRep k C t m ht) (rMatrixOp k C t hC [i])
    (j, 0) (j, 0) * _ = _
  rw [hrow, if_pos rfl]
  have h0 : ((0 : Fin (m + 1)) : ℕ) = 0 := rfl
  simp only [h0]
  have := q_mul_q_eq_zpow k t (C.d i) (-(m : ℤ)) ((n : ℤ) - 2 * (j : ℕ))
  simpa using this

include ht in
omit [Fintype I] [DecidableEq I] [Subsingleton I] in
/-- For `t` with non-zero constant coefficient the quantum integers `[z]`, `z ≠ 0`, at
`q_i = e^{t h d_i}` do not vanish. -/
theorem qInt_q_pow_ne_zero {z : ℤ} (hz : z ≠ 0) : qInt (q k t ^ C.d i) z ≠ 0 := by
  intro h0
  have h1 := sub_inv_mul_qInt (q k t ^ C.d i) z
  rw [h0, mul_zero] at h1
  have h2 : (q k t ^ C.d i) ^ z = (q k t ^ C.d i) ^ (-z) := Units.ext (sub_eq_zero.1 h1.symm)
  have h3 : q k t ^ ((C.d i : ℤ) * (2 * z)) = 1 := by
    rw [zpow_mul, zpow_natCast, two_mul, zpow_add]
    nth_rewrite 2 [h2]
    rw [← zpow_add, add_neg_cancel, zpow_zero]
  refine q_zpow_sub_one_ne_zero ht (a := (C.d i : ℤ) * (2 * z))
    (mul_ne_zero (Nat.cast_ne_zero.2 (C.d_pos i).ne') (mul_ne_zero two_ne_zero hz)) ?_
  rw [h3, Units.val_one, sub_self]

/-- The element `R₂₁ R` commutes with the coproducts: the matrices in the tensor product of
the dual of `V_m` with `V_n`. -/
theorem tensorRep_clasp_mul_comul (x : UhB k C t) :
    Hadic.tensorRep k (dualStdRep k C t m ht) (stdRep k C t n ht)
          (Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (rMatrixOp k C t hC [i]) *
            rMatrixOp k C t hC [i]) *
        Hadic.tensorRep k (dualStdRep k C t m ht) (stdRep k C t n ht) (comul k C t x) =
      Hadic.tensorRep k (dualStdRep k C t m ht) (stdRep k C t n ht) (comul k C t x) *
        Hadic.tensorRep k (dualStdRep k C t m ht) (stdRep k C t n ht)
          (Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (rMatrixOp k C t hC [i]) *
            rMatrixOp k C t hC [i]) := by
  rw [← map_mul, ← map_mul,
    (isUniversalRMatrix_rMatrixOp k C t hC ht (C.isLongestWord_singleton i)).comm_mul_mul_comul k x]

/-- The partial trace over `V_n` of `(1 ⊗ K⁻¹) R₂₁ R` on the tensor product of the dual of `V_m`
with `V_n` is a multiple of the identity: it commutes with `H` and `F`. -/
theorem traceSnd_clasp_eq_smul_one :
    Matrix.traceSnd (((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) k⟦X⟧) ⊗ₖ
          stdRep k C t n ht (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) *
        Hadic.tensorRep k (dualStdRep k C t m ht) (stdRep k C t n ht)
          (Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (rMatrixOp k C t hC [i]) *
            rMatrixOp k C t hC [i])) =
      Matrix.traceSnd (((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) k⟦X⟧) ⊗ₖ
          stdRep k C t n ht (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) *
        Hadic.tensorRep k (dualStdRep k C t m ht) (stdRep k C t n ht)
          (Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (rMatrixOp k C t hC [i]) *
            rMatrixOp k C t hC [i])) 0 0 •
        (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) k⟦X⟧) := by
  refine Matrix.eq_smul_one_of_commute _ (dualStdRep k C t m ht (F k C t i))
    (fun a : Fin (m + 1) => (PowerSeries.C (((-((m : ℤ) - 2 * (a : ℕ)) : ℤ) : k)) : k⟦X⟧))
    ?_ ?_ ?_ ?_
  · intro a b hab
    have h1 : (-((m : ℤ) - 2 * (a : ℕ)) : ℤ) = -((m : ℤ) - 2 * (b : ℕ)) :=
      Int.cast_injective (α := k) (PowerSeries.C_injective hab)
    exact Fin.ext (by omega)
  · intro a b hab
    rw [dualStdRep_F_apply, if_pos hab]
    exact neg_ne_zero.2 (mul_ne_zero
      (qInt_q_pow_ne_zero C ht i (by omega))
      (Units.ne_zero _))
  · rw [← dualStdRep_H_eq_diagonal C ht i m]
    refine Matrix.mul_traceSnd_eq_of_commute_add_one _ _ _ (stdRep k C t n ht (H k C t i)) ?_ ?_
    · rw [stdRep_H, stdH, (stdRep_K C ht i).2, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      congr 1
      funext b
      exact mul_comm _ _
    · have h := tensorRep_clasp_mul_comul C ht hC i m n (H k C t i)
      rwa [comul_H, map_add, Hadic.tensorRep_tmul, Hadic.tensorRep_tmul, map_one, map_one] at h
  · refine Matrix.mul_traceSnd_eq_of_commute_add _ _ (stdRep k C t n ht (K k C t i : UhB k C t)) _
      (stdRep k C t n ht (F k C t i)) ?_ ?_ ?_
    · rw [← map_mul, Units.mul_inv, map_one]
    · rw [← map_mul, Units.inv_mul, map_one]
    · have h := tensorRep_clasp_mul_comul C ht hC i m n (F k C t i)
      rwa [comul_F, map_add, Hadic.tensorRep_tmul, Hadic.tensorRep_tmul, map_one] at h

/-- The scalar by which the partial trace over `V_n` of `(1 ⊗ K⁻¹) R₂₁ R` acts on the dual of
`V_m` is the quantum integer `[n + 1]` at `v^(m + 1)`. -/
theorem traceSnd_clasp_apply_zero :
    Matrix.traceSnd (((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) k⟦X⟧) ⊗ₖ
          stdRep k C t n ht (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) *
        Hadic.tensorRep k (dualStdRep k C t m ht) (stdRep k C t n ht)
          (Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (rMatrixOp k C t hC [i]) *
            rMatrixOp k C t hC [i])) 0 0 =
      qInt ((q k t ^ C.d i) ^ ((m : ℤ) + 1)) ((n + 1 : ℕ) : ℤ) := by
  rw [Matrix.traceSnd_apply, ← sum_zpow_neg_eq_qInt]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(stdRep_K C ht i).2, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal,
    Matrix.diagonal_mul, tensorRep_clasp_apply_zero, one_mul, ← Units.val_mul, ← zpow_add,
    ← zpow_mul]
  exact val_zpow_congr _ (by ring)

/-- **The Hopf link matrix.**  The trace of `(K ⊗ K⁻¹) R₂₁ R` over the tensor product of the
dual of `V_m` with `V_n` is the quantum integer `[(m + 1)(n + 1)]`. -/
theorem trace_kronecker_mul_tensorRep_clasp :
    Matrix.trace ((dualStdRep k C t m ht (K k C t i : UhB k C t) ⊗ₖ
          stdRep k C t n ht (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) *
        Hadic.tensorRep k (dualStdRep k C t m ht) (stdRep k C t n ht)
          (Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (rMatrixOp k C t hC [i]) *
            rMatrixOp k C t hC [i])) =
      qInt (q k t ^ C.d i) (((m + 1) * (n + 1) : ℕ) : ℤ) := by
  rw [← Matrix.trace_traceSnd, Matrix.traceSnd_kronecker_mul,
    traceSnd_clasp_eq_smul_one C ht hC i m n, Matrix.mul_smul, mul_one, Matrix.trace_smul,
    traceSnd_clasp_apply_zero, dualStdRep_K, Matrix.trace_diagonal, sum_zpow_neg_eq_qInt,
    smul_eq_mul]
  have hv := q_nsmul_sub_inv_ne_zero k C t ht i
  rw [q_nsmul_eq] at hv
  have h := qInt_zpow_mul_qInt (q k t ^ C.d i) hv ((m : ℤ) + 1) ((n + 1 : ℕ) : ℤ)
  rw [show (((m + 1) * (n + 1) : ℕ) : ℤ) = ((m : ℤ) + 1) * ((n + 1 : ℕ) : ℤ) by push_cast; ring,
    ← h]
  push_cast
  rfl

/-- **The values of the Hopf link pairing.**  The tensor product of the quantum traces
`x ↦ tr (K⁻¹ x)` in `V_m` and in `V_n` takes the value `[(m + 1)(n + 1)]` on the clasp element
`(S ⊗̂ id)(R₂₁ R)` of the `h`-adic quantum group of rank one. -/
theorem completedTensorForm_trace_claspElement :
    Hadic.completedTensorForm k
        (Matrix.traceLinearMap (Fin (m + 1)) k⟦X⟧ k⟦X⟧ ∘ₗ (stdRep k C t m ht).toLinearMap ∘ₗ
          LinearMap.mulLeft k⟦X⟧ (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
        (Matrix.traceLinearMap (Fin (n + 1)) k⟦X⟧ k⟦X⟧ ∘ₗ (stdRep k C t n ht).toLinearMap ∘ₗ
          LinearMap.mulLeft k⟦X⟧ (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
        (Hadic.claspElement k (antipode k C t) (rMatrixOp k C t hC [i])) =
      qInt (q k t ^ C.d i) (((m + 1) * (n + 1) : ℕ) : ℤ) := by
  have h := completedTensorForm_trace_antipode (n := n) ht m (K k C t i : UhB k C t)
    (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)
    (Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (rMatrixOp k C t hC [i]) *
      rMatrixOp k C t hC [i])
  rw [antipode_K] at h
  exact h.trans (trace_kronecker_mul_tensorRep_clasp C ht hC i m n)

/-- Along the empty word, where `R` is the Cartan part alone, the trace of `(K ⊗ K⁻¹) R₂₁ R`
over the tensor product of the dual of `V_m` with `V_n` is the sum of the powers
`v^(-(m - 2 a)) v^(-(n - 2 b)) v^(-(m - 2 a)(n - 2 b))`. -/
theorem trace_kronecker_mul_tensorRep_clasp_nil :
    Matrix.trace ((dualStdRep k C t m ht (K k C t i : UhB k C t) ⊗ₖ
          stdRep k C t n ht (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) *
        Hadic.tensorRep k (dualStdRep k C t m ht) (stdRep k C t n ht)
          (Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (rMatrixOp k C t hC []) *
            rMatrixOp k C t hC [])) =
      ∑ a : Fin (m + 1), ∑ b : Fin (n + 1),
        (((q k t ^ C.d i) ^ (-((m : ℤ) - 2 * (a : ℕ))) : (k⟦X⟧)ˣ) : k⟦X⟧) *
          (((q k t ^ C.d i) ^ (-((n : ℤ) - 2 * (b : ℕ))) : (k⟦X⟧)ˣ) : k⟦X⟧) *
          (((q k t ^ C.d i) ^ (-((m : ℤ) - 2 * (a : ℕ)) * ((n : ℤ) - 2 * (b : ℕ))) : (k⟦X⟧)ˣ) :
            k⟦X⟧) := by
  have h : rMatrixOp k C t hC [] = rMatrix.cartan k C t t := by
    have h1 : rMatrixOp k C t hC [] =
        rMatrix.cartan k C t t * Ring.inverse (quasiRMatrixOp k C t []) := rfl
    rw [h1, inverse_quasiRMatrixOp_nil, mul_one]
  have hflip : ∀ x : Fin (m + 1) × Fin (n + 1),
      Hadic.tensorRep k (dualStdRep k C t m ht) (stdRep k C t n ht)
        (Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (rMatrix.cartan k C t t)) x x =
      ((q k (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2)) *
        (PowerSeries.C ((((n : ℤ) - 2 * (x.2 : ℕ) : ℤ) : k)) *
          PowerSeries.C (((-((m : ℤ) - 2 * (x.1 : ℕ)) : ℤ) : k)))) : k⟦X⟧ˣ) : k⟦X⟧) := by
    intro x
    rw [Hadic.tensorRep_completedTensorComm,
      tensorRep_cartan (stdRep k C t n ht) (dualStdRep k C t m ht) i
        (stdRep_H_eq_diagonal C ht i n) (dualStdRep_H_eq_diagonal C ht i m),
      Matrix.diagonal_apply_eq]
    rfl
  rw [h, map_mul, tensorRep_cartan (dualStdRep k C t m ht) (stdRep k C t n ht) i
      (dualStdRep_H_eq_diagonal C ht i m) (stdRep_H_eq_diagonal C ht i n),
    dualStdRep_K, (stdRep_K C ht i).2, Matrix.diagonal_kronecker_diagonal, Matrix.trace,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.diag_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, hflip, mul_assoc,
    q_mul_q_eq_zpow]
  exact (mul_assoc _ _ _).symm

end Value

end UhB

end QuantumGroup
