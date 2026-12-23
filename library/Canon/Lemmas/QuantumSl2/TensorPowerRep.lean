import Canon.Lemmas.QuantumSl2.UhTwoDimRep

/-!
# A two-dimensional representation of the completed tensor powers of `U_h(sl₂)`

The algebra map `U_h^{⊗̂ n} → Mat₂(ℚ⟦h⟧)` in which the factor `0` acts on `ℚ⟦h⟧²` by the
two-dimensional representation (`H ↦ diag(1, -1)`, `E ↦ e₁₂`, `F ↦ e₂₁`) and every other factor
by the counit, descended from the presentation; its reduction modulo `h`; and what an expansion
`1 + h y + h² z` of the class of a word series says about the first two coefficients of the
series.
-/

noncomputable section

open PowerSeries QuantumSl2 Matrix

namespace UhTensorPowerRep

variable (n : ℕ)

/-- The matrix of a generator of a factor: that of the two-dimensional representation for the
factor `0`, zero for the other factors. -/
def genMatrix (x : Fin n × Generator) : Matrix (Fin 2) (Fin 2) ℚ :=
  if (x.1 : ℕ) = 0 then UhTwoDimRep.genMatrix x.2 else 0

/-- The free algebra `B_n` acting on `ℚ²` through `genMatrix`. -/
def wordRep : Words n →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
  FreeAlgebra.lift ℚ (genMatrix n)

/-- A letter of `B_n` goes to the matrix of its generator. -/
theorem wordRep_ι (x : Fin n × Generator) : wordRep n (FreeAlgebra.ι ℚ x) = genMatrix n x := by
  rw [wordRep, FreeAlgebra.lift_ι_apply]

/-- The coefficientwise extension of `wordRep` to power series, as a matrix of power series. -/
def seriesRepFun (f : (Words n)⟦X⟧) : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧ :=
  Matrix.of fun i j => mk fun k => wordRep n (coeff k f) i j

/-- The `h^k`-coefficient of an entry is that entry of the image of the `h^k`-coefficient. -/
theorem coeff_seriesRepFun (f : (Words n)⟦X⟧) (i j : Fin 2) (k : ℕ) :
    coeff k (seriesRepFun n f i j) = wordRep n (coeff k f) i j := by
  simp [seriesRepFun]

/-- The coefficientwise extension `B_n⟦h⟧ → Mat₂(ℚ⟦h⟧)`, a `ℚ⟦h⟧`-algebra map. -/
def seriesRep : (Words n)⟦X⟧ →ₐ[ℚ⟦X⟧] Matrix (Fin 2) (Fin 2) ℚ⟦X⟧ where
  toFun := seriesRepFun n
  map_one' := by
    ext i j k
    rw [coeff_seriesRepFun, coeff_one, Matrix.one_apply]
    split_ifs <;> simp_all [coeff_one]
  map_mul' f g := by
    ext i j k
    simp only [coeff_seriesRepFun, coeff_mul, map_sum, map_mul, Matrix.mul_apply,
      Matrix.sum_apply]
    rw [Finset.sum_comm]
  map_zero' := by ext; simp [coeff_seriesRepFun]
  map_add' f g := by ext; simp [coeff_seriesRepFun]
  commutes' c := by
    ext i j k
    rw [coeff_seriesRepFun, Matrix.algebraMap_matrix_apply]
    simp only [RingHom.algebraMap_toAlgebra', coeff_map, AlgHom.commutes,
      Matrix.algebraMap_matrix_apply, RingHom.id_apply]
    split_ifs <;> simp

/-- `seriesRep` is `seriesRepFun`. -/
theorem seriesRep_apply (f : (Words n)⟦X⟧) : seriesRep n f = seriesRepFun n f := rfl

/-- A constant series goes to the constant matrix of its image. -/
theorem seriesRep_C (w : Words n) : seriesRep n (C w) = (wordRep n w).map C := by
  ext i j k
  rw [seriesRep_apply, coeff_seriesRepFun, coeff_C, Matrix.map_apply, coeff_C]
  split_ifs <;> simp

/-- The generator `g` of the factor `i` goes to the constant matrix `genMatrix (i, g)`. -/
theorem seriesRep_wordGen (i : Fin n) (g : Generator) :
    seriesRep n (wordGen i g) = (genMatrix n (i, g)).map C := by
  rw [wordGen, seriesRep_C, wordRep_ι]

/-- `h` in `B_n⟦h⟧` is the image of `h ∈ ℚ⟦h⟧`. -/
theorem algebraMap_X : algebraMap ℚ⟦X⟧ (Words n)⟦X⟧ X = X := by
  ext k
  simp only [RingHom.algebraMap_toAlgebra', map_X, coeff_X]

/-- `(K_i - K_i⁻¹)/(v - v⁻¹)` acts as `H_i`. -/
theorem seriesRep_cartanQuotient (i : Fin n) :
    seriesRep n (cartanQuotient i) = (genMatrix n (i, .H)).map C := by
  have hW : seriesRep n (mk fun k => coeff (k + 1) (wordExpH i (1 / 2) - wordExpH i (-1 / 2))) =
      (mk fun k => coeff (k + 1) vDiff) • (genMatrix n (i, .H)).map C := by
    ext a b k
    rw [seriesRep_apply, coeff_seriesRepFun, coeff_mk, Matrix.smul_apply, smul_eq_mul,
      Matrix.map_apply, coeff_mul_C, coeff_mk]
    by_cases hi : (i : ℕ) = 0
    · simp only [wordExpH, map_sub, coeff_mk, map_smul, map_pow, wordRep_ι, genMatrix, hi,
        if_true, UhTwoDimRep.genMatrix, Matrix.diagonal_pow, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.diagonal_apply, vDiff]
      fin_cases a <;> fin_cases b <;> simp
      · ring
      · rw [show (-1 / 2 : ℚ) ^ (k + 1) = (-1) ^ (k + 1) * (2 ^ (k + 1))⁻¹ by
          rw [div_eq_mul_inv, mul_pow, inv_pow]]
        have h1 : ((-1 : ℚ) ^ (k + 1)) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]
          norm_num
        linear_combination -((2 ^ (k + 1) : ℚ)⁻¹ / (k + 1).factorial) * h1
    · simp [wordExpH, wordRep_ι, genMatrix, hi]
  have hD : (mk fun k => coeff (k + 1) vDiff)⁻¹ * mk (fun k => coeff (k + 1) vDiff) = 1 :=
    PowerSeries.inv_mul_cancel _ (by
      rw [UhTwoDimRep.constantCoeff_vDiffShift]
      exact one_ne_zero)
  rw [cartanQuotient, map_smul, hW, smul_smul, hD, one_smul]

/-- The coefficientwise map kills every defining relation of `U_h^{⊗ n}`. -/
theorem seriesRep_relations {r : (Words n)⟦X⟧} (hr : r ∈ relations n) : seriesRep n r = 0 := by
  rcases hr with ⟨i, rfl | rfl | rfl⟩ | ⟨i, j, g, g', hij, rfl⟩
  · simp only [map_sub, map_mul, two_mul, map_add, seriesRep_wordGen]
    by_cases hi : (i : ℕ) = 0
    · ext a b
      fin_cases a <;> fin_cases b <;>
        simp [genMatrix, hi, UhTwoDimRep.genMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [genMatrix, hi]
  · simp only [map_add, map_sub, map_mul, two_mul, seriesRep_wordGen]
    by_cases hi : (i : ℕ) = 0
    · ext a b
      fin_cases a <;> fin_cases b <;>
        simp [genMatrix, hi, UhTwoDimRep.genMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [genMatrix, hi]
  · simp only [map_sub, map_mul, seriesRep_wordGen, seriesRep_cartanQuotient]
    by_cases hi : (i : ℕ) = 0
    · ext a b
      fin_cases a <;> fin_cases b <;>
        simp [genMatrix, hi, UhTwoDimRep.genMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [genMatrix, hi]
  · simp only [map_sub, map_mul, seriesRep_wordGen]
    have hne : ¬ ((i : ℕ) = 0 ∧ (j : ℕ) = 0) := fun h => hij (Fin.ext (h.1.trans h.2.symm))
    by_cases hi : (i : ℕ) = 0
    · have hj : (j : ℕ) ≠ 0 := fun hj => hne ⟨hi, hj⟩
      simp [genMatrix, hj]
    · simp [genMatrix, hi]

/-- The reduction `Mat₂(ℚ⟦h⟧) → Mat₂(ℚ⟦h⟧/(h^m))` after `seriesRep`. -/
abbrev reduceRep (m : ℕ) :
    (Words n)⟦X⟧ →+* Matrix (Fin 2) (Fin 2) (ℚ⟦X⟧ ⧸ Ideal.span {(X : ℚ⟦X⟧) ^ m}) :=
  (Ideal.Quotient.mk (Ideal.span {(X : ℚ⟦X⟧) ^ m})).mapMatrix.comp
    (seriesRep n : (Words n)⟦X⟧ →+* Matrix (Fin 2) (Fin 2) ℚ⟦X⟧)

/-- `J + (h^m)` is killed by `seriesRep` followed by reduction modulo `h^m`. -/
theorem span_relations_sup_le_ker (m : ℕ) :
    TwoSidedIdeal.span (relations n) ⊔ TwoSidedIdeal.span {(X : (Words n)⟦X⟧) ^ m} ≤
      TwoSidedIdeal.ker (reduceRep n m) := by
  refine sup_le (TwoSidedIdeal.span_le.2 fun r hr => ?_) (TwoSidedIdeal.span_le.2 ?_)
  · rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, RingHom.comp_apply, RingHom.coe_coe,
      seriesRep_relations n hr, map_zero]
  · rw [Set.singleton_subset_iff, SetLike.mem_coe, TwoSidedIdeal.mem_ker, RingHom.comp_apply,
      RingHom.coe_coe, ← algebraMap_X, ← map_pow, AlgHom.commutes]
    ext a b
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply,
      Matrix.zero_apply]
    split_ifs
    · exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    · exact map_zero _

/-- `seriesRep` kills the h-adic closure `⋂ₘ (J + h^m)` of the relation ideal. -/
theorem seriesRep_eq_zero_of_mem {f : (Words n)⟦X⟧} (hf : f ∈ relationIdeal n) :
    seriesRep n f = 0 := by
  have hf' : f ∈ ⨅ m : ℕ, TwoSidedIdeal.span (relations n) ⊔
      TwoSidedIdeal.span {(X : (Words n)⟦X⟧) ^ m} := hf
  ext a b k
  have h := span_relations_sup_le_ker n (k + 1) ((TwoSidedIdeal.mem_iInf _).1 hf' (k + 1))
  rw [TwoSidedIdeal.mem_ker] at h
  have hab := congrFun (congrFun h a) b
  rw [RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hab
  rw [Matrix.zero_apply, map_zero]
  exact X_pow_dvd_iff.1 hab k (Nat.lt_succ_self k)

/-- The representation `U_h^{⊗̂ n} → Mat₂(ℚ⟦h⟧)`, descended from the presentation. -/
def tensorRep : TensorPower n →ₐ[ℚ⟦X⟧] Matrix (Fin 2) (Fin 2) ℚ⟦X⟧ :=
  RingQuot.liftAlgHom ℚ⟦X⟧ ⟨seriesRep n, fun a b h => by
    rw [← sub_eq_zero, ← map_sub]
    exact seriesRep_eq_zero_of_mem n h⟩

/-- On the class of a word series the representation is computed coefficientwise. -/
theorem coeff_tensorRep_mk (f : (Words n)⟦X⟧) (a b : Fin 2) (k : ℕ) :
    coeff k (tensorRep n (RingQuot.mkAlgHom ℚ⟦X⟧ _ f) a b) = wordRep n (coeff k f) a b := by
  rw [tensorRep, RingQuot.liftAlgHom_mkAlgHom_apply]
  exact coeff_seriesRepFun n f a b k

/-- The reduction modulo `h` of the representation: `U_h^{⊗̂ n} → Mat₂(ℚ)`. -/
def tensorRepModH : TensorPower n →+* Matrix (Fin 2) (Fin 2) ℚ :=
  (constantCoeff (R := ℚ)).mapMatrix.comp (tensorRep n : TensorPower n →+* _)

/-- Modulo `h` the generator `g` of the factor `i` acts by `genMatrix (i, g)`. -/
theorem tensorRepModH_gen (i : Fin n) (g : Generator) :
    tensorRepModH n (gen i g) = genMatrix n (i, g) := by
  ext a b
  rw [tensorRepModH, RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    RingHom.coe_coe, gen, ← coeff_zero_eq_constantCoeff_apply, coeff_tensorRep_mk, wordGen,
    coeff_C, if_pos rfl, wordRep_ι]

/-- Modulo `h` a scalar series acts through its constant coefficient. -/
theorem tensorRepModH_smul (c : ℚ⟦X⟧) (x : TensorPower n) :
    tensorRepModH n (c • x) = constantCoeff c • tensorRepModH n x := by
  ext a b
  rw [tensorRepModH, RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    RingHom.coe_coe, map_smul, Matrix.smul_apply, smul_eq_mul, map_mul, Matrix.smul_apply,
    smul_eq_mul, RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply, RingHom.coe_coe]

/-- If the class of a word series `f` is `1 + h y + h² z`, then the constant coefficient of `f`
acts as the identity and its `h`-coefficient acts as `y` does modulo `h`. -/
theorem wordRep_coeff_of_expand {f : (Words n)⟦X⟧} {y z : TensorPower n}
    (h : (RingQuot.mkAlgHom ℚ⟦X⟧ _ f : TensorPower n) =
      1 + (X : ℚ⟦X⟧) • y + (X ^ 2 : ℚ⟦X⟧) • z) :
    wordRep n (coeff 0 f) = 1 ∧ wordRep n (coeff 1 f) = tensorRepModH n y := by
  have key (a b : Fin 2) (k : ℕ) : wordRep n (coeff k f) a b =
      coeff k ((1 : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧) a b + X * tensorRep n y a b +
        X ^ 2 * tensorRep n z a b) := by
    rw [← coeff_tensorRep_mk, h]
    simp only [map_add, map_one, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  constructor
  · ext a b
    rw [key a b 0, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp [coeff_zero_eq_constantCoeff]
  · ext a b
    rw [key a b 1, tensorRepModH, RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      RingHom.coe_coe, Matrix.one_apply, map_add, map_add, pow_two, mul_assoc,
      coeff_succ_X_mul, coeff_succ_X_mul, coeff_zero_X_mul, add_zero,
      coeff_zero_eq_constantCoeff_apply]
    split_ifs <;> simp [coeff_one]

/-- The generator `g` of the factor `i` acts by the constant matrix `genMatrix (i, g)`. -/
theorem tensorRep_gen (i : Fin n) (g : Generator) :
    tensorRep n (gen i g) = (genMatrix n (i, g)).map C := by
  rw [gen, tensorRep, RingQuot.liftAlgHom_mkAlgHom_apply]
  exact seriesRep_wordGen n i g

/-- If the class of a word series `f` is `1 + h y₁ + h² y₂ + h³ z`, then the `h²`-coefficient of
`f` acts as the sum of the `h`-coefficient of the action of `y₁` and the constant coefficient of
the action of `y₂`. -/
theorem wordRep_coeff_two_of_expand {f : (Words n)⟦X⟧} {y₁ y₂ z : TensorPower n}
    (h : (RingQuot.mkAlgHom ℚ⟦X⟧ _ f : TensorPower n) =
      1 + (X : ℚ⟦X⟧) • y₁ + (X ^ 2 : ℚ⟦X⟧) • y₂ + (X ^ 3 : ℚ⟦X⟧) • z) (a b : Fin 2) :
    wordRep n (coeff 2 f) a b =
      coeff 1 (tensorRep n y₁ a b) + constantCoeff (tensorRep n y₂ a b) := by
  rw [← coeff_tensorRep_mk, h]
  simp only [map_add, map_one, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have h0 : coeff 2 ((1 : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧) a b) = 0 := by
    rw [Matrix.one_apply]
    split_ifs <;> simp [coeff_one]
  have h1 : coeff 2 ((X : ℚ⟦X⟧) * tensorRep n y₁ a b) = coeff 1 (tensorRep n y₁ a b) :=
    coeff_succ_X_mul 1 _
  have h2 : coeff 2 ((X : ℚ⟦X⟧) ^ 2 * tensorRep n y₂ a b) =
      constantCoeff (tensorRep n y₂ a b) := by
    rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply]
  have h3 : coeff 2 ((X : ℚ⟦X⟧) ^ 3 * tensorRep n z a b) = 0 := by
    rw [coeff_X_pow_mul', if_neg (by norm_num)]
  rw [h0, h1, h2, h3, zero_add, add_zero]

end UhTensorPowerRep
