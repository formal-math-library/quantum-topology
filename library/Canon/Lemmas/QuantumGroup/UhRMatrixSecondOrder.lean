/-
The universal R-matrix of `U_h(𝔤)` modulo `h²`, in rank one.
-/
import Canon.Lemmas.Hadic.Truncation.ModHSq
import Canon.Lemmas.QuantumGroup.RMatrix.OppositeForm
import Canon.Lemmas.QuantumGroup.RMatrix.VectorValues
import Canon.Lemmas.QuantumGroup.UhTensorRep

/-!
# The universal R-matrix modulo `h²`, in rank one

Let `R = D Θ⁻¹` be the universal R-matrix of `U_h(𝔤)` at `q = e^{t h}` along a one-letter word,
for a Cartan datum of rank one with the symmetrizer `d`, and let `t₀` be the constant term of
`t`.  Then `R = D exp_{v⁻²} ((v - v⁻¹) • F ⊗̂ E)` for `v = q ^ d`, and

`R₂₁ R = 1 + h t₀ d (2 (E ⊗ F + F ⊗ E) + H ⊗ H)` modulo `h²`.

## Main results

* `QuantumGroup.UhB.rMatrixOp_singleton`: the R-matrix of a one-letter word.
* `QuantumGroup.UhB.cartan_eq_exp_of_subsingleton`: the Cartan part `D` in rank one.
* `QuantumGroup.UhB.mk_two_rMatrixOp_singleton`: the R-matrix modulo `h²`.
* `QuantumGroup.UhB.exists_completedTensorComm_rMatrixOp_singleton_mul`: the product `R₂₁ R`
  modulo `h²`; `QuantumGroup.UhB.exists_completedTensorComm_rMatrixOp_singleton_mul_of_eq`: over
  a field, `R₂₁ R = 1 + h (c (E ⊗ F + F ⊗ E + (1 / 2) H ⊗ H) + h Y)`, where `c = 2 t₀ d`.
-/

open PowerSeries

namespace QuantumGroup

namespace UhB

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k]
  [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-- **The R-matrix of a one-letter word.**  `D Θ⁻¹ = D exp_{v⁻²} ((v - v⁻¹) • F ⊗̂ E)`, where
`v = e^{t h d}`. -/
theorem rMatrixOp_singleton (hC : C.IsFiniteType) (i : I) :
    rMatrixOp k C t hC [i] =
      rMatrix.cartan k C t t *
        Hadic.qExp k (((q k t ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
          ((((q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
            Hadic.tmul k (F k C t i) (E k C t i)) := by
  have h0 : (List.ofFn fun r : Fin [i].length =>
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
  rw [rMatrixOp_eq_mul_completedTensorComm_map_quasi, completedTensorComm_map_quasi, h0, mul_one,
    rootVectorE_cons_zero, rootVectorF_cons_zero]

variable [Subsingleton I]

/-- In rank one the Cartan part of the R-matrix is `exp (s h (d / 2) • H ⊗̂ H)`. -/
theorem cartan_eq_exp_of_subsingleton (i : I) (s : k⟦X⟧) :
    rMatrix.cartan k C t s =
      Hadic.exp k ((X * (s * PowerSeries.C (algebraMap ℚ k (C.d i / 2))) : k⟦X⟧) •
        Hadic.tmul k (H k C t i) (H k C t i)) := by
  have hd : (C.d i : ℚ) * rMatrix.invPairing C i i * C.d i = C.d i / 2 := by
    have hd0 : (C.d i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
    rw [rMatrix.invPairing, Matrix.inv_subsingleton, Matrix.diagonal_apply_eq,
      Ring.inverse_eq_inv', Matrix.of_apply, CartanDatum.pairing, C.cartan_diag]
    push_cast
    field_simp
  rw [rMatrix.cartan_eq, rMatrix.cartanExponent, Fintype.sum_subsingleton _ i,
    Fintype.sum_subsingleton _ i, hd, smul_smul, mul_assoc]

/-- **The R-matrix modulo `h²`, in rank one.**  Along the one-letter word,
`R = 1 + h t₀ d ((1 / 2) H ⊗ H + 2 F ⊗ E)` modulo `h²`, for the constant term `t₀` of the
parameter `t`, where `q = e^{t h}`. -/
theorem mk_two_rMatrixOp_singleton (hC : C.IsFiniteType) (i : I) :
    Hadic.Truncation.mk k (Hadic.completedTensor k (UhB k C t) (UhB k C t)) 2
        (rMatrixOp k C t hC [i]) =
      1 + Hadic.Truncation.mk k (Hadic.completedTensor k (UhB k C t) (UhB k C t)) 2
        ((X : k⟦X⟧) •
          ((PowerSeries.C (constantCoeff t * algebraMap ℚ k (C.d i / 2)) : k⟦X⟧) •
              Hadic.tmul k (H k C t i) (H k C t i) +
            (PowerSeries.C (2 * C.d i * constantCoeff t) : k⟦X⟧) •
              Hadic.tmul k (F k C t i) (E k C t i))) := by
  have ha : coeff 1 (X * (t * PowerSeries.C (algebraMap ℚ k (C.d i / 2)))) =
      constantCoeff t * algebraMap ℚ k (C.d i / 2) := by
    rw [(coeff_succ_X_mul 0 _).trans (coeff_zero_eq_constantCoeff_apply _), map_mul,
      constantCoeff_C]
  rw [rMatrixOp_singleton, cartan_eq_exp_of_subsingleton k C t i]
  exact Hadic.mk_two_exp_mul_qExp k _ (by simp) (constantCoeff_q_pow_sub_inv k t _) ha
    (coeff_one_q_pow_sub_inv k t _) _ _

omit [Fintype I] [DecidableEq I] [Subsingleton I] in
/-- The sum of `t₀ d ((1 / 2) H ⊗ H + 2 F ⊗ E)` and its flip is
`t₀ d (2 (E ⊗ F + F ⊗ E) + H ⊗ H)`. -/
theorem completedTensorComm_add_self_eq (i : I) :
    Hadic.completedTensorComm k (UhB k C t) (UhB k C t)
          ((PowerSeries.C (constantCoeff t * algebraMap ℚ k (C.d i / 2)) : k⟦X⟧) •
              Hadic.tmul k (H k C t i) (H k C t i) +
            (PowerSeries.C (2 * C.d i * constantCoeff t) : k⟦X⟧) •
              Hadic.tmul k (F k C t i) (E k C t i)) +
        ((PowerSeries.C (constantCoeff t * algebraMap ℚ k (C.d i / 2)) : k⟦X⟧) •
            Hadic.tmul k (H k C t i) (H k C t i) +
          (PowerSeries.C (2 * C.d i * constantCoeff t) : k⟦X⟧) •
            Hadic.tmul k (F k C t i) (E k C t i)) =
      (PowerSeries.C (constantCoeff t * C.d i) : k⟦X⟧) •
        ((2 : k⟦X⟧) • (Hadic.tmul k (E k C t i) (F k C t i) +
            Hadic.tmul k (F k C t i) (E k C t i)) +
          Hadic.tmul k (H k C t i) (H k C t i)) := by
  have ha : constantCoeff t * (C.d i : k) = constantCoeff t * algebraMap ℚ k (C.d i / 2) * 2 := by
    rw [mul_assoc, ← map_ofNat (algebraMap ℚ k) 2, ← map_mul, div_mul_cancel₀ _ (two_ne_zero' ℚ),
      map_natCast]
  have hb : 2 * (C.d i : k) * constantCoeff t =
      constantCoeff t * algebraMap ℚ k (C.d i / 2) * 2 * 2 := by
    rw [← ha]
    ring
  rw [map_add, map_smul, map_smul, Hadic.completedTensorComm_tmul,
    Hadic.completedTensorComm_tmul, ha, hb]
  simp only [map_mul, map_ofNat, mul_smul, smul_add, ofNat_smul_eq_nsmul, two_nsmul]
  abel

/-- **`R₂₁ R` modulo `h²`, in rank one.**  Along the one-letter word,
`R₂₁ R = 1 + h t₀ d (2 (E ⊗ F + F ⊗ E) + H ⊗ H)` modulo `h²`, for the constant term `t₀` of the
parameter `t`, where `q = e^{t h}`. -/
theorem exists_completedTensorComm_rMatrixOp_singleton_mul (hC : C.IsFiniteType) (i : I) :
    ∃ Y : Hadic.completedTensor k (UhB k C t) (UhB k C t),
      Hadic.completedTensorComm k _ _ (rMatrixOp k C t hC [i]) * rMatrixOp k C t hC [i] =
        1 + (X : k⟦X⟧) • (PowerSeries.C (constantCoeff t * C.d i) : k⟦X⟧) •
            ((2 : k⟦X⟧) • (Hadic.tmul k (E k C t i) (F k C t i) +
                Hadic.tmul k (F k C t i) (E k C t i)) +
              Hadic.tmul k (H k C t i) (H k C t i)) +
          (X : k⟦X⟧) ^ 2 • Y := by
  obtain ⟨Y, hY⟩ := Hadic.exists_map_mul_eq_of_mk_two k (Hadic.completedTensorComm k _ _)
    (mk_two_rMatrixOp_singleton k C t hC i)
  exact ⟨Y, by rw [hY, completedTensorComm_add_self_eq]⟩

omit [Subsingleton I] [Fintype I] [DecidableEq I] in
/-- Over a field of characteristic zero, `c (2 x + y) = 2 c (x + (1 / 2) y)` in a module over the
formal power series. -/
theorem C_smul_two_smul_add {K : Type*} [Field K] [CharZero K] {M : Type*} [AddCommGroup M]
    [Module K⟦X⟧ M] (c : K) (x y : M) :
    (PowerSeries.C c : K⟦X⟧) • ((2 : K⟦X⟧) • x + y) =
      (PowerSeries.C (2 * c) : K⟦X⟧) • (x + (PowerSeries.C ((2 : K)⁻¹) : K⟦X⟧) • y) := by
  rw [smul_add, smul_smul, smul_add, smul_smul, ← map_ofNat (PowerSeries.C : K →+* K⟦X⟧) 2,
    ← map_mul, ← map_mul, mul_comm c 2, mul_comm 2 c, mul_assoc,
    mul_inv_cancel₀ (two_ne_zero' K), mul_one]

/-- **`R₂₁ R` modulo `h²`, in rank one, over a field.**  Along the one-letter word,
`R₂₁ R = 1 + h (c (E ⊗ F + F ⊗ E + (1 / 2) H ⊗ H) + h Y)` for some `Y`, where `c = 2 t₀ d` for
the constant term `t₀` of the parameter `t`. -/
theorem exists_completedTensorComm_rMatrixOp_singleton_mul_of_eq {K : Type*} [Field K]
    [Algebra ℚ K] (C : CartanDatum I) (t : K⟦X⟧) (hC : C.IsFiniteType) (i : I) {c : K}
    (hc : 2 * (constantCoeff t * C.d i) = c) :
    ∃ Y : Hadic.completedTensor K (UhB K C t) (UhB K C t),
      Hadic.completedTensorComm K _ _ (rMatrixOp K C t hC [i]) * rMatrixOp K C t hC [i] =
        1 + (X : K⟦X⟧) • ((PowerSeries.C c : K⟦X⟧) •
            (Hadic.tmul K (E K C t i) (F K C t i) + Hadic.tmul K (F K C t i) (E K C t i) +
              (PowerSeries.C ((2 : K)⁻¹) : K⟦X⟧) • Hadic.tmul K (H K C t i) (H K C t i)) +
          (X : K⟦X⟧) • Y) := by
  have : CharZero K := algebraRat.charZero K
  obtain ⟨Y, hY⟩ := exists_completedTensorComm_rMatrixOp_singleton_mul K C t hC i
  exact ⟨Y, by
    rw [hY, C_smul_two_smul_add, hc, smul_add (X : K⟦X⟧), smul_smul (X : K⟦X⟧) X, ← sq,
      add_assoc 1]⟩

end UhB

end QuantumGroup
