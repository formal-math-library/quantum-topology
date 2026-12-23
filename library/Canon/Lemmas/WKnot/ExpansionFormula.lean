import Canon.Lemmas.WKnot.Structure
import Canon.Lemmas.WKnot.CableFormula
import Canon.Lemmas.WKnot.ExpansionWeight
import Canon.Lemmas.WKnot.CompletionExp
import Canon.Lemmas.WKnot.ReducedSpace
import Canon.Lemmas.WKnot.LaurentExp
import Canon.Lemmas.WKnot.ArrowDivision

/-!
# The expansion of a long w-knot diagram and the Alexander polynomial

For the Gauss diagram `K` of a long w-knot, `WKnot.LongGaussDiagram.expansion_eq_exp` is
formula (22) of Bar-Natan and Dancso: the expansion of `K` is the exponential of the
self-linking number times the arrow minus the series of wheels of the logarithm of the
Alexander polynomial at `e ^ x`. The proof compares, degree by degree, the images under the
weight system `WKnot.ArrowSpace.weightSystem`, which is one to one: the weight of the term of
degree `m` of the expansion is the coefficient `WKnot.expRec` of an exponential
(`WKnot.LongGaussDiagram.weightSystem_expansion_eq_expRec`, from `WKnot.cable_formula`).

The consequences are that the expansion and the pair of the self-linking number and the
Alexander polynomial up to powers of `t` determine each other
(`WKnot.LongGaussDiagram.expansion_eq_iff`), that modulo the arrow the expansion and the
Alexander polynomial up to powers of `t` determine each other
(`WKnot.LongGaussDiagram.exists_expansion_sub_eq_arrow_mul_iff`), and formula (23)
(`WKnot.LongGaussDiagram.reduction_expansion_mul`).
-/

namespace WKnot

open ArrowSpace ArrowSpace.Completion LongGaussDiagram Finset

namespace LongGaussDiagram

/-- The value of the Alexander polynomial of a diagram at `e ^ x`. -/
noncomputable def alexanderExp (K : LongGaussDiagram) : PowerSeries ℚ :=
  LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.isUnit_exp ℚ).unit
    K.alexander

/-- The weights of the terms of the exponent in formula (22), for a logarithm `ℓ` of the
Alexander polynomial at `e ^ x`: the self-linking number times `X 0` in degree one and
`-ℓ_j * X (j - 1)` in degree `j ≥ 2`. -/
noncomputable def exponentWeight (K : LongGaussDiagram) (ℓ : PowerSeries ℚ) (j : ℕ) :
    MvPolynomial ℕ ℚ :=
  if j = 1 then (K.selfLinking : ℚ) • MvPolynomial.X 0
  else -(PowerSeries.coeff j ℓ • MvPolynomial.X (j - 1))

/-- The Alexander polynomial of a diagram at `e ^ x` has constant term `1`. -/
theorem constantCoeff_alexanderExp (K : LongGaussDiagram) :
    PowerSeries.constantCoeff K.alexanderExp = 1 := by
  rw [alexanderExp, eval₂_alexander]
  exact constantCoeff_alexanderSeries _ _ _

/-- The Alexander polynomial of a diagram at `e ^ x` has no term of degree one. -/
theorem coeff_one_alexanderExp (K : LongGaussDiagram) :
    PowerSeries.coeff 1 K.alexanderExp = 0 := by
  rw [alexanderExp, eval₂_alexander]
  exact coeff_one_alexanderSeries _ _ _ (fun i => K.spanMatrix_apply_self i)
    (fun i => K.direction_eq i) (fun i => K.sign_eq i)

/-- The weight of the term of degree `m` of the expansion of a diagram is the coefficient of
the exponential with the exponent of formula (22). -/
theorem weightSystem_expansion_eq_expRec (K : LongGaussDiagram) {ℓ : PowerSeries ℚ}
    (hℓ : K.alexanderExp * PowerSeries.derivative ℚ ℓ = PowerSeries.derivative ℚ K.alexanderExp)
    (m : ℕ) :
    weightSystem (K.expansion m : ArrowSpace) = expRec (K.exponentWeight ℓ) m := by
  have hℓ' := hℓ
  rw [alexanderExp, eval₂_alexander] at hℓ'
  have h0 : PowerSeries.constantCoeff (PowerSeries.mk (expRec (K.exponentWeight ℓ))) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, expRec_zero]
  have hrec : ∀ k : ℕ, (k + 1) • PowerSeries.coeff (k + 1)
        (PowerSeries.mk (expRec (K.exponentWeight ℓ))) =
      (∑ i : Fin K.crossings, ((K.sign i : ℤ) : ℚ)) •
          ((MvPolynomial.X (1 - 1) : MvPolynomial ℕ ℚ) *
            PowerSeries.coeff k (PowerSeries.mk (expRec (K.exponentWeight ℓ)))) -
        ∑ j ∈ range k, (j + 2) • (PowerSeries.coeff (j + 2) ℓ •
          ((MvPolynomial.X (j + 2 - 1) : MvPolynomial ℕ ℚ) *
            PowerSeries.coeff (k - 1 - j) (PowerSeries.mk (expRec (K.exponentWeight ℓ))))) := by
    intro k
    simp only [PowerSeries.coeff_mk]
    have h := succ_smul_expRec_succ (K.exponentWeight ℓ) k
    rw [Finset.sum_range_succ'] at h
    have hg1 : K.exponentWeight ℓ (0 + 1) = (K.selfLinking : ℚ) • MvPolynomial.X 0 := if_pos rfl
    have hg2 : ∀ j : ℕ, K.exponentWeight ℓ (j + 1 + 1) =
        -(PowerSeries.coeff (j + 2) ℓ • MvPolynomial.X (j + 2 - 1)) := fun j => if_neg (by omega)
    rw [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_add, Nat.cast_one, h, hg1, add_comm, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · rw [selfLinking_eq_sum, Nat.cast_zero, zero_add, one_smul, Nat.sub_zero, Nat.sub_self,
        smul_mul_assoc, Int.cast_sum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [hg2, ← Nat.cast_smul_eq_nsmul ℚ, show k - (j + 1) = k - 1 - j by omega, neg_mul,
        smul_neg, smul_mul_assoc]
      push_cast
      rw [add_assoc, one_add_one_eq_two]
  have key := cable_formula (fun i j => K.spanMatrix i j)
    (fun i : Fin K.crossings => K.direction i) (fun i : Fin K.crossings => K.sign i)
    (fun i => K.spanMatrix_apply_self i) (fun i => K.direction_eq i) (fun i => K.sign_eq i) hℓ'
    (fun n => (MvPolynomial.X (n - 1) : MvPolynomial ℕ ℚ)) h0 hrec m
  have ew := factorial_smul_weightSystem_expansion K m
  rw [key, PowerSeries.coeff_mk, ← Nat.cast_smul_eq_nsmul ℚ] at ew
  exact smul_right_injective _ (Nat.cast_ne_zero.2 m.factorial_ne_zero) ew


/-- The value at `e ^ x` of `t ^ n` times the Alexander polynomial. -/
theorem eval₂_T_mul_alexander (K : LongGaussDiagram) (n : ℤ) :
    LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.isUnit_exp ℚ).unit
        (LaurentPolynomial.T n * K.alexander) =
      (((PowerSeries.isUnit_exp ℚ).unit ^ n : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
        K.alexanderExp := by
  rw [map_mul, LaurentPolynomial.eval₂_T, alexanderExp]

/-- **Formula (22)**: the expansion of a diagram is the exponential of the self-linking
number times the arrow minus the series of wheels of the logarithm of the Alexander
polynomial at `e ^ x`, for every representative `t ^ n * A(K)`. -/
theorem expansion_eq_exp (K : LongGaussDiagram) (n : ℤ) :
    K.expansion = NormedSpace.exp (K.selfLinking • arrow -
      wheelSeries (PowerSeries.logOf (LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℚ))
        (PowerSeries.isUnit_exp ℚ).unit (LaurentPolynomial.T n * K.alexander)))) := by
  rw [eval₂_T_mul_alexander]
  set F : PowerSeries ℚ :=
    (((PowerSeries.isUnit_exp ℚ).unit ^ n : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * K.alexanderExp
    with hF
  have hf := K.constantCoeff_alexanderExp
  have hℓ := mul_derivative_logOf_zpow_exp_mul n hf
  rw [← hF] at hℓ
  have hF0 : PowerSeries.constantCoeff (PowerSeries.logOf F) = 0 :=
    PowerSeries.constantCoeff_logOf (constantCoeff_zpow_exp_mul n hf)
  set a : Completion := K.selfLinking • arrow - wheelSeries (PowerSeries.logOf F) with ha
  have hcoe : ∀ j : ℕ, (a j : ArrowSpace) =
      (K.selfLinking : ℚ) • (if j = 1 then arrowClass else 0) -
        PowerSeries.coeff j (PowerSeries.logOf F) • (if j = j then wheelClass j else 0) := by
    intro j
    have h1 : ((K.selfLinking • arrow) j : ArrowSpace) =
        (K.selfLinking : ℚ) • (arrow j : ArrowSpace) := by
      rw [← Int.cast_smul_eq_zsmul ℚ K.selfLinking arrow, Completion.smul_apply,
        Submodule.coe_smul]
    have h2 : (wheelSeries (PowerSeries.logOf F) j : ArrowSpace) =
        PowerSeries.coeff j (PowerSeries.logOf F) • (wheel j j : ArrowSpace) := rfl
    rw [ha, Completion.sub_apply, Submodule.coe_sub, ← coe_arrow_apply, ← coe_wheel_apply, h1, h2]
  have ha0 : a 0 = 0 := by
    refine Subtype.ext ?_
    rw [hcoe, if_neg (by decide), smul_zero, zero_sub,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hF0, zero_smul, neg_zero]
    rfl
  refine Completion.ext fun m => Subtype.ext (weightSystem_injective ?_)
  rw [K.weightSystem_expansion_eq_expRec hℓ m, coe_exp_apply mul_comm' ha0 m, map_expRec]
  refine expRec_congr fun j hj1 _ => ?_
  rw [hcoe, if_pos rfl, exponentWeight]
  by_cases hj : j = 1
  · subst hj
    rw [if_pos rfl, if_pos rfl, wheelClass_one, smul_zero, sub_zero, map_smul,
      weightSystem_arrowClass]
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
    rw [if_neg hj, if_neg hj, smul_zero, zero_sub, map_neg, map_smul, weightSystem_wheelClass,
      map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_X, if_neg hj, smul_zero, sub_zero]
    rfl


/-- The logarithmic derivative of the Alexander polynomial at `e ^ x` is the derivative of
its logarithm. -/
theorem mul_derivative_logOf_alexanderExp (K : LongGaussDiagram) :
    K.alexanderExp * PowerSeries.derivative ℚ (PowerSeries.logOf K.alexanderExp) =
      PowerSeries.derivative ℚ K.alexanderExp :=
  PowerSeries.mul_derivative_logOf K.constantCoeff_alexanderExp

/-- Two diagrams whose Alexander polynomials at `e ^ x` have logarithms with the same
coefficients from degree two on have the same Alexander polynomial. -/
theorem alexander_eq_of_coeff_logOf_eq {K K' : LongGaussDiagram}
    (h : ∀ j : ℕ, PowerSeries.coeff (j + 2) (PowerSeries.logOf K.alexanderExp) =
      PowerSeries.coeff (j + 2) (PowerSeries.logOf K'.alexanderExp)) :
    K.alexander = K'.alexander := by
  have hf := K.constantCoeff_alexanderExp
  have hf' := K'.constantCoeff_alexanderExp
  have hlog : PowerSeries.logOf K.alexanderExp = PowerSeries.logOf K'.alexanderExp := by
    ext j
    rcases j with _ | _ | j
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_logOf hf,
        PowerSeries.constantCoeff_logOf hf']
    · rw [zero_add, PowerSeries.coeff_one_logOf hf, PowerSeries.coeff_one_logOf hf',
        coeff_one_alexanderExp, coeff_one_alexanderExp]
    · exact h j
  have h' := K'.mul_derivative_logOf_alexanderExp
  rw [← hlog] at h'
  exact eval₂_exp_injective (eq_of_mul_derivative_eq hf hf' K.mul_derivative_logOf_alexanderExp h')

/-- The weight of the term of degree one of the exponent of formula (22). -/
theorem exponentWeight_one (K : LongGaussDiagram) (ℓ : PowerSeries ℚ) :
    K.exponentWeight ℓ 1 = (K.selfLinking : ℚ) • MvPolynomial.X 0 :=
  if_pos rfl

/-- The weight of the term of degree `j + 2` of the exponent of formula (22). -/
theorem exponentWeight_add_two (K : LongGaussDiagram) (ℓ : PowerSeries ℚ) (j : ℕ) :
    K.exponentWeight ℓ (j + 2) = -(PowerSeries.coeff (j + 2) ℓ • MvPolynomial.X (j + 1)) :=
  if_neg (by omega)

/-- Two diagrams have the same expansion exactly when they have the same self-linking number
and their Alexander polynomials differ by a power of `t`. -/
theorem expansion_eq_iff (K K' : LongGaussDiagram) :
    K.expansion = K'.expansion ↔
      K.selfLinking = K'.selfLinking ∧
        ∃ n : ℤ, K'.alexander = LaurentPolynomial.T n * K.alexander := by
  constructor
  · intro h
    have hw : ∀ m, expRec (K.exponentWeight (PowerSeries.logOf K.alexanderExp)) m =
        expRec (K'.exponentWeight (PowerSeries.logOf K'.alexanderExp)) m := fun m => by
      rw [← K.weightSystem_expansion_eq_expRec K.mul_derivative_logOf_alexanderExp,
        ← K'.weightSystem_expansion_eq_expRec K'.mul_derivative_logOf_alexanderExp, h]
    have hg := fun j (hj : 1 ≤ j) => eq_of_expRec_eq hw hj
    refine ⟨?_, 0, ?_⟩
    · have h1 := hg 1 le_rfl
      rw [exponentWeight_one, exponentWeight_one] at h1
      exact Int.cast_injective (smul_left_injective ℚ (MvPolynomial.X_ne_zero (0 : ℕ)) h1)
    · rw [LaurentPolynomial.T_zero, one_mul]
      refine (alexander_eq_of_coeff_logOf_eq fun j => ?_).symm
      have h2 := hg (j + 2) (by omega)
      rw [exponentWeight_add_two, exponentWeight_add_two, neg_inj] at h2
      exact smul_left_injective ℚ (MvPolynomial.X_ne_zero (j + 1)) h2
  · rintro ⟨hsl, n, hn⟩
    rw [K.expansion_eq_exp 0, K'.expansion_eq_exp (-n), hsl, hn, ← mul_assoc,
      ← LaurentPolynomial.T_add, neg_add_cancel]

/-- The expansions of two diagrams agree modulo the arrow exactly when their Alexander
polynomials differ by a power of `t`. -/
theorem exists_expansion_sub_eq_arrow_mul_iff (K K' : LongGaussDiagram) :
    (∃ u : Completion, K.expansion - K'.expansion = arrow * u) ↔
      ∃ n : ℤ, K'.alexander = LaurentPolynomial.T n * K.alexander := by
  constructor
  · rintro ⟨u, hu⟩
    have hw : ∀ m, expRec (fun j => killArrow
          (K.exponentWeight (PowerSeries.logOf K.alexanderExp) j)) m =
        expRec (fun j => killArrow
          (K'.exponentWeight (PowerSeries.logOf K'.alexanderExp) j)) m := fun m => by
      rw [← map_expRec, ← map_expRec,
        ← K.weightSystem_expansion_eq_expRec K.mul_derivative_logOf_alexanderExp,
        ← K'.weightSystem_expansion_eq_expRec K'.mul_derivative_logOf_alexanderExp, ← sub_eq_zero,
        ← map_sub, ← map_sub, ← Submodule.coe_sub, ← Completion.sub_apply, hu]
      exact killArrow_weightSystem_arrow_mul u m
    refine ⟨0, ?_⟩
    rw [LaurentPolynomial.T_zero, one_mul]
    refine (alexander_eq_of_coeff_logOf_eq fun j => ?_).symm
    have h2 := eq_of_expRec_eq hw (j := j + 2) (by omega)
    simp only [exponentWeight_add_two, map_neg, map_smul, killArrow_X_succ, neg_inj] at h2
    exact smul_left_injective ℚ (MvPolynomial.X_ne_zero (j + 1)) h2
  · rintro ⟨n, hn⟩
    have hf := K.constantCoeff_alexanderExp
    have hf' := K'.constantCoeff_alexanderExp
    have hℓ' := mul_derivative_logOf_zpow_exp_mul (-n) hf'
    have hF : (((PowerSeries.isUnit_exp ℚ).unit ^ (-n) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
        K'.alexanderExp = K.alexanderExp := by
      rw [← eval₂_T_mul_alexander, hn, ← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel,
        LaurentPolynomial.T_zero, one_mul, alexanderExp]
    rw [hF] at hℓ'
    refine exists_eq_arrow_mul fun m => ?_
    rw [Completion.sub_apply, Submodule.coe_sub, map_sub, map_sub,
      K.weightSystem_expansion_eq_expRec K.mul_derivative_logOf_alexanderExp,
      K'.weightSystem_expansion_eq_expRec hℓ', map_expRec, map_expRec, sub_eq_zero]
    refine expRec_congr fun j hj1 _ => ?_
    rcases j with _ | _ | j
    · omega
    · rw [zero_add, exponentWeight_one, exponentWeight_one, map_smul, map_smul, killArrow_X_zero,
        smul_zero, smul_zero]
    · rw [exponentWeight_add_two, exponentWeight_add_two, map_sub, PowerSeries.coeff_smul,
        PowerSeries.coeff_X, if_neg (by omega), smul_zero, sub_zero]


/-- The reduction of the expansion of a diagram is the inverse of its Alexander polynomial
at `e ^ x` (formula (23)). -/
theorem reduction_expansion_mul (K : LongGaussDiagram) :
    reduction K.expansion * K.alexanderExp = 1 := by
  have hf := K.constantCoeff_alexanderExp
  have hℓ := K.mul_derivative_logOf_alexanderExp
  have hred : reduction K.expansion = PowerSeries.mk
      (expRec fun j => -PowerSeries.coeff j (PowerSeries.logOf K.alexanderExp)) := by
    ext m
    rw [coeff_reduction, K.weightSystem_expansion_eq_expRec hℓ, map_expRec, PowerSeries.coeff_mk]
    refine expRec_congr fun j hj1 _ => ?_
    rcases j with _ | _ | j
    · omega
    · rw [zero_add, exponentWeight_one, map_smul, PowerSeries.coeff_one_logOf hf,
        coeff_one_alexanderExp, neg_zero, wheelEval, MvPolynomial.aeval_X, if_pos rfl, smul_zero]
    · rw [exponentWeight_add_two, map_neg, map_smul, wheelEval, MvPolynomial.aeval_X,
        if_neg (by omega), smul_eq_mul, mul_one]
  rw [hred]
  exact mk_expRec_neg_mul hf hℓ

end LongGaussDiagram

end WKnot
