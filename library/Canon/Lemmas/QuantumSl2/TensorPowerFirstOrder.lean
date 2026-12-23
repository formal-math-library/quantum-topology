/-
Expansions to first order in `h` in the completed tensor powers of `U_h(sl₂)`.
-/
import Canon.Lemmas.QuantumSl2.TensorPowerRep

/-!
# First order in `h` in the completed tensor powers of `U_h(sl₂)`

Every class of a word series is a class of words, plus `h` times such a class, plus a multiple of
`h²`. The `h`-coefficient of the two-dimensional representation `UhTensorPowerRep.tensorRep` is
the resulting linear functional used to tell two such expansions apart.
-/

noncomputable section

open PowerSeries QuantumSl2 Matrix

namespace UhTensorPowerRep

variable {n : ℕ}

/-- The class of a constant series. -/
abbrev constClass (w : Words n) : TensorPower n :=
  RingQuot.mkAlgHom ℚ⟦X⟧ _ (C w : (Words n)⟦X⟧)

/-- A rational multiple of a constant series has the multiple class. -/
theorem constClass_smul (q : ℚ) (w : Words n) :
    constClass (q • w) = (C q : ℚ⟦X⟧) • constClass w := by
  have hC : (C (algebraMap ℚ (Words n) q) : (Words n)⟦X⟧) = algebraMap ℚ⟦X⟧ _ (C q) := by
    rw [RingHom.algebraMap_toAlgebra', map_C]
  rw [constClass, Algebra.smul_def, map_mul, hC, map_mul, AlgHom.commutes, ← Algebra.smul_def]

/-- The class of a series is known to first order from its first two coefficients. -/
theorem exists_mk_eq_firstOrder (f : (Words n)⟦X⟧) : ∃ z : TensorPower n,
    RingQuot.mkAlgHom ℚ⟦X⟧ _ f = constClass (coeff 0 f) +
      (X : ℚ⟦X⟧) • constClass (coeff 1 f) + (X ^ 2 : ℚ⟦X⟧) • z := by
  refine ⟨RingQuot.mkAlgHom ℚ⟦X⟧ _ (mk fun k => coeff (k + 2) f), ?_⟩
  have hf : f = C (coeff 0 f) + algebraMap ℚ⟦X⟧ _ X * C (coeff 1 f) +
      algebraMap ℚ⟦X⟧ _ (X ^ 2) * mk fun k => coeff (k + 2) f := by
    rw [map_pow, algebraMap_X, pow_two, mul_assoc]
    ext k
    rcases k with _ | _ | k <;> simp [coeff_succ_X_mul, coeff_X]
  conv_lhs => rw [hf]
  simp only [map_add, map_mul, AlgHom.commutes, Algebra.smul_def]

/-- `exp (s h H_i) = 1 + s h H_i + h² z`. -/
theorem exists_wordExpH_eq_firstOrder (i : Fin n) (s : ℚ) : ∃ z : TensorPower n,
    RingQuot.mkAlgHom ℚ⟦X⟧ _ (wordExpH i s) = 1 + (X : ℚ⟦X⟧) • ((C s : ℚ⟦X⟧) • gen i .H) +
      (X ^ 2 : ℚ⟦X⟧) • z := by
  obtain ⟨z, hz⟩ := exists_mk_eq_firstOrder (wordExpH i s)
  refine ⟨z, ?_⟩
  rw [hz]
  have h0 : coeff 0 (wordExpH i s) = 1 := by simp [wordExpH]
  have h1 : coeff 1 (wordExpH i s) = s • FreeAlgebra.ι ℚ (i, Generator.H) := by simp [wordExpH]
  rw [h0, h1, constClass_smul, constClass, map_one, map_one]
  rfl

variable (n)

/-- The `h`-coefficient of the two-dimensional representation. -/
def firstOrder (x : TensorPower n) : Matrix (Fin 2) (Fin 2) ℚ :=
  (tensorRep n x).map (coeff 1)

variable {n}

/-- The `h`-coefficient is additive. -/
theorem firstOrder_add (x y : TensorPower n) :
    firstOrder n (x + y) = firstOrder n x + firstOrder n y := by
  ext a b
  simp [firstOrder]

/-- The `h`-coefficient of the opposite is the opposite of the `h`-coefficient. -/
theorem firstOrder_neg (x : TensorPower n) : firstOrder n (-x) = -firstOrder n x := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← firstOrder_add, neg_add_cancel]
  ext a b
  simp [firstOrder]

/-- The product rule for the `h`-coefficient. -/
theorem firstOrder_mul (x y : TensorPower n) :
    firstOrder n (x * y) =
      firstOrder n x * tensorRepModH n y + tensorRepModH n x * firstOrder n y := by
  ext a b
  have h : ∀ f g : ℚ⟦X⟧,
      coeff 1 (f * g) = coeff 1 f * constantCoeff g + constantCoeff f * coeff 1 g := fun f g => by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      add_comm]
  simp only [firstOrder, tensorRepModH, Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply,
    RingHom.comp_apply, RingHom.mapMatrix_apply, RingHom.coe_coe, map_mul, map_sum, h,
    Finset.sum_add_distrib]

/-- The `h`-coefficient of `h y` is the reduction of `y` modulo `h`. -/
theorem firstOrder_X_smul (y : TensorPower n) :
    firstOrder n ((X : ℚ⟦X⟧) • y) = tensorRepModH n y := by
  ext a b
  simp [firstOrder, tensorRepModH, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]

/-- The `h`-coefficient of a multiple of `h²` vanishes. -/
theorem firstOrder_X_sq_smul (z : TensorPower n) :
    firstOrder n ((X ^ 2 : ℚ⟦X⟧) • z) = 0 := by
  ext a b
  simp [firstOrder, coeff_X_pow_mul']

/-- The `h`-coefficient of `1` vanishes. -/
theorem firstOrder_one : firstOrder n (1 : TensorPower n) = 0 := by
  ext a b
  rw [firstOrder, map_one, Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
  split_ifs <;> simp [coeff_one]

/-- `K_i` acts as `1 + h H_i / 2` modulo `h²`. -/
theorem firstOrder_K (i : Fin n) :
    firstOrder n (K i) = (1 / 2 : ℚ) • genMatrix n (i, .H) := by
  obtain ⟨z, hz⟩ := exists_wordExpH_eq_firstOrder i (1 / 2)
  rw [K, hz, firstOrder_add, firstOrder_add, firstOrder_one, firstOrder_X_smul,
    firstOrder_X_sq_smul, tensorRepModH_smul, tensorRepModH_gen, constantCoeff_C, zero_add,
    add_zero]

/-- `K_i⁻¹` acts as `1 - h H_i / 2` modulo `h²`. -/
theorem firstOrder_Kinv (i : Fin n) :
    firstOrder n (Kinv i) = (-1 / 2 : ℚ) • genMatrix n (i, .H) := by
  obtain ⟨z, hz⟩ := exists_wordExpH_eq_firstOrder i (-1 / 2)
  rw [Kinv, hz, firstOrder_add, firstOrder_add, firstOrder_one, firstOrder_X_smul,
    firstOrder_X_sq_smul, tensorRepModH_smul, tensorRepModH_gen, constantCoeff_C, zero_add,
    add_zero]

/-- `K_i` acts as `1` modulo `h`. -/
theorem tensorRepModH_K (i : Fin n) : tensorRepModH n (K i) = 1 := by
  obtain ⟨z, hz⟩ := exists_wordExpH_eq_firstOrder i (1 / 2)
  rw [K, hz, map_add, map_add, map_one]
  simp only [tensorRepModH_smul, map_pow, constantCoeff_X, zero_pow two_ne_zero, zero_smul,
    add_zero]

/-- `K_i⁻¹` acts as `1` modulo `h`. -/
theorem tensorRepModH_Kinv (i : Fin n) : tensorRepModH n (Kinv i) = 1 := by
  obtain ⟨z, hz⟩ := exists_wordExpH_eq_firstOrder i (-1 / 2)
  rw [Kinv, hz, map_add, map_add, map_one]
  simp only [tensorRepModH_smul, map_pow, constantCoeff_X, zero_pow two_ne_zero, zero_smul,
    add_zero]

end UhTensorPowerRep
