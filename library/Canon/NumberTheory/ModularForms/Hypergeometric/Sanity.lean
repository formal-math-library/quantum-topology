import Canon.NumberTheory.ModularForms.Hypergeometric
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import Mathlib.Data.Fintype.BigOperators
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

open Complex Polynomial ModularForm
open UpperHalfPlane hiding I
open scoped Real MatrixGroups ArithmeticFunction.sigma

private theorem sum_coeff_reflect (k : ℕ) (P : ℂ[X]) (hP : P.natDegree < k + 1) (w c : ℂ) :
    ∑ n : Fin (k + 1), P.coeff (k - n) * (w ^ (k - n) * c) = P.eval w * c := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ P.coeff (k - j) * (w ^ (k - j) * c)) (k + 1),
    eval_eq_sum_range' hP, Finset.sum_mul]
  refine Eq.trans ?_ (Finset.sum_range_reflect _ (k + 1))
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.mp hj
  have e : k + 1 - 1 - j = k - j := by omega
  simp only [e]
  ring

private theorem natDegree_row_lt {k m : ℕ} (hm : m ≤ k) (a b c d : ℂ) :
    ((C a * X + C b) ^ (k - m) * (C c * X + C d) ^ m).natDegree < k + 1 := by
  have h1 : (C a * X + C b).natDegree ≤ 1 := natDegree_linear_le
  have h2 : (C c * X + C d).natDegree ≤ 1 := natDegree_linear_le
  have h3 := natDegree_mul_le (p := (C a * X + C b) ^ (k - m)) (q := (C c * X + C d) ^ m)
  have h4 : ((C a * X + C b) ^ (k - m)).natDegree ≤ (k - m) * 1 :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left _ h1)
  have h5 : ((C c * X + C d) ^ m).natDegree ≤ m * 1 :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left _ h2)
  omega

private theorem eta_quot_aux (q1 q2 q3 q6 r P1 P2 P3 P6 : ℂ) (h2 : q2 ≠ 0) (h3 : q3 ≠ 0)
    (h : q1 * q6 = q2 * q3 * r) :
    q1 * P1 * (q6 * P6) / (q2 * P2 * (q3 * P3)) = r * (P1 * P6 / (P2 * P3)) := by
  rw [show q1 * P1 * (q6 * P6) = (q2 * q3) * (r * (P1 * P6)) by linear_combination (P1 * P6) * h,
    show q2 * P2 * (q3 * P3) = (q2 * q3) * (P2 * P3) by ring,
    mul_div_mul_left _ _ (mul_ne_zero h2 h3), mul_div_assoc]

private theorem eta_quot_aux' (q1 q2 q3 q6 P1 P2 P3 P6 : ℂ) (h1 : q1 ≠ 0) (h6 : q6 ≠ 0)
    (h : q2 ^ 7 * q3 ^ 7 = q1 ^ 5 * q6 ^ 5) :
    (q2 * P2) ^ 7 * (q3 * P3) ^ 7 / ((q1 * P1) ^ 5 * (q6 * P6) ^ 5) =
      P2 ^ 7 * P3 ^ 7 / (P1 ^ 5 * P6 ^ 5) := by
  rw [mul_pow, mul_pow, mul_pow, mul_pow,
    show q2 ^ 7 * P2 ^ 7 * (q3 ^ 7 * P3 ^ 7) = (q1 ^ 5 * q6 ^ 5) * (P2 ^ 7 * P3 ^ 7) by
      linear_combination (P2 ^ 7 * P3 ^ 7) * h,
    show q1 ^ 5 * P1 ^ 5 * (q6 ^ 5 * P6 ^ 5) = (q1 ^ 5 * q6 ^ 5) * (P1 ^ 5 * P6 ^ 5) by ring,
    mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h6))]

private theorem eta_mul_ne_zero (z : ℍ) (c : ℝ) (hc : 0 < c) : ModularForm.eta ((c : ℂ) * z) ≠ 0 :=
  eta_ne_zero (by
    show 0 < ((c : ℂ) * z).im
    rw [im_ofReal_mul]
    exact mul_pos hc z.im_pos)

private theorem E₄_eq (w : ℍ) :
    E₄ w = 1 + 240 * ∑' n : ℕ+, (σ 3 n : ℂ) * cexp (2 * π * I * w) ^ (n : ℕ) := by
  have h := EisensteinSeries.q_expansion_bernoulli (k := 4) (by norm_num) ⟨2, rfl⟩ w
  simp_rw [zpow_natCast] at h
  refine h.trans ?_
  rw [bernoulli_eq_bernoulli'_of_ne_one (n := 4) (by norm_num), bernoulli'_four]
  norm_num

private theorem cexp_shift (c : ℂ) (n : ℕ) (hc : c = n) (w : ℂ) :
    cexp (2 * π * I * (c * (1 + w))) = cexp (2 * π * I * (c * w)) := by
  rw [show 2 * π * I * (c * (1 + w)) = 2 * π * I * (c * w) + n * (2 * π * I) by rw [hc]; ring,
    Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- The identity `F(a, b; c; 0) = 1` for Mathlib's `₂F₁`, for all complex parameters. -/
theorem ordinaryHypergeometric_complex_zero (a b c : ℂ) :
    ordinaryHypergeometric a b c (0 : ℂ) = 1 :=
  ordinaryHypergeometric_zero a b c

/-- The degenerate parameter `a = 0`: `(0)ₙ = 0` for `n ≥ 1`, so `F(0, b; c; x) = 1` for every
`x` (the series is the constant `1`, with no junk value anywhere). -/
theorem ordinaryHypergeometric_complex_zero_left (b c x : ℂ) :
    ordinaryHypergeometric (0 : ℂ) b c x = 1 := by
  simp only [ordinaryHypergeometric_eq_tsum]
  rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
  simp

/-- `S^1(γ) = γ`: the first symmetric power is the standard representation, not its transpose. -/
theorem Matrix.symmetricPower_one {R : Type*} [CommRing R] (γ : Matrix (Fin 2) (Fin 2) R) :
    Matrix.symmetricPower 1 γ = γ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.symmetricPower, coeff_X, coeff_C]

/-- `S^k` of the identity matrix is the identity of size `k + 1`. -/
theorem Matrix.symmetricPower_id {R : Type*} [CommRing R] (k : ℕ) :
    Matrix.symmetricPower k !![(1 : R), 0; 0, 1] = 1 := by
  ext m n
  have hm := m.isLt
  have hn := n.isLt
  simp only [Matrix.symmetricPower, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, map_one, map_zero, one_mul,
    add_zero, zero_mul, zero_add, one_pow, mul_one, coeff_X_pow]
  split_ifs with h1 h2 <;> first | rfl | (exfalso; omega)

/-- The transformation law of Proof 1 of Proposition 21: if `f(γz) = (cz + d)^k f(z)` for
`γ ∈ SL(2, ℤ)`, then `F(γz) = S^k(γ) F(z)` for the lift `F_m(z) = z^{k-m} f(z)`. -/
theorem ModularForm.symmetricPowerLift_smul (k : ℕ) (f : ℍ → ℂ) (γ : SL(2, ℤ)) (z : ℍ)
    (hf : f (γ • z) = (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) ^ k * f z) :
    symmetricPowerLift k f (γ • z) =
      (Matrix.symmetricPower k ((γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℂ))).mulVec
        (symmetricPowerLift k f z) := by
  have hz := UpperHalfPlane.coe_specialLinearGroup_apply γ z
  simp only [eq_intCast, ofReal_intCast] at hz
  have hden : ((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro h0
    have him := (γ • z).im_pos
    rw [← UpperHalfPlane.coe_im, hz, h0, div_zero, zero_im] at him
    exact lt_irrefl _ him
  funext m
  have hm : (m : ℕ) ≤ k := Nat.lt_succ_iff.mp m.isLt
  simp only [Matrix.mulVec, dotProduct, Matrix.symmetricPower, Matrix.of_apply, Matrix.map_apply,
    symmetricPowerLift]
  rw [sum_coeff_reflect]
  · simp only [eval_mul, eval_pow, eval_add, eval_C, eval_X]
    rw [hf, hz, div_pow,
      show (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) ^ k =
        (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) ^ (k - m) *
          (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)) ^ (m : ℕ) by
        rw [← pow_add, Nat.sub_add_cancel hm],
      div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hden)]
    ring
  · exact natDegree_row_lt hm _ _ _ _

/-- The last component of the lift is `f` itself: `F_k = z⁰ f = f`. -/
theorem ModularForm.symmetricPowerLift_last (k : ℕ) (f : ℍ → ℂ) (z : ℍ) :
    symmetricPowerLift k f z (Fin.last k) = f z := by
  simp [symmetricPowerLift]

/-- `t(z) = q · (∏(1 - qⁿ)(1 - q⁶ⁿ) / ∏(1 - q²ⁿ)(1 - q³ⁿ))^{12}`: the leading term of `t` is `q`
(a simple zero at `∞`, leading coefficient `1`), agreeing with `t = q - 12q² + ⋯` at order one. -/
theorem ModularForm.hauptmodulGamma0PlusSix_eq (z : ℍ) :
    hauptmodulGamma0PlusSix z = cexp (2 * π * I * z) *
      ((∏' n, (1 - eta_q n z)) * (∏' n, (1 - eta_q n (6 * z))) /
        ((∏' n, (1 - eta_q n (2 * z))) * ∏' n, (1 - eta_q n (3 * z)))) ^ 12 := by
  have hq : cexp (2 * π * I * z / 24) * cexp (2 * π * I * (6 * z) / 24) =
      cexp (2 * π * I * (2 * z) / 24) * cexp (2 * π * I * (3 * z) / 24) *
        cexp (2 * π * I * z / 12) := by
    simp only [← Complex.exp_add]
    congr 1
    ring
  have hr : cexp (2 * π * I * z / 12) ^ 12 = cexp (2 * π * I * z) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [hauptmodulGamma0PlusSix, ModularForm.eta, Function.Periodic.qParam, ofReal_ofNat]
  rw [eta_quot_aux _ _ _ _ _ _ _ _ _ (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) hq, mul_pow,
    hr]

/-- `t` has no zero on `ℍ` (its only zero is at the cusp `∞`). -/
theorem ModularForm.hauptmodulGamma0PlusSix_ne_zero (z : ℍ) : hauptmodulGamma0PlusSix z ≠ 0 := by
  have h1 := eta_mul_ne_zero z 1 one_pos
  have h2 := eta_mul_ne_zero z 2 two_pos
  have h3 := eta_mul_ne_zero z 3 three_pos
  have h6 := eta_mul_ne_zero z 6 (by norm_num)
  simp only [ofReal_one, one_mul, ofReal_ofNat] at h1 h2 h3 h6
  exact pow_ne_zero _ (div_ne_zero (mul_ne_zero h1 h6) (mul_ne_zero h2 h3))

/-- `f(z) = ∏(1 - q²ⁿ)⁷(1 - q³ⁿ)⁷ / ∏(1 - qⁿ)⁵(1 - q⁶ⁿ)⁵`: the powers of `q^{1/24}` cancel, so the
leading term of `f` is `q⁰`: `f = 1 + 5q + ⋯` at order zero (weight 2, not weight 0). -/
theorem ModularForm.aperyWeightTwoForm_eq (z : ℍ) :
    aperyWeightTwoForm z =
      (∏' n, (1 - eta_q n (2 * z))) ^ 7 * (∏' n, (1 - eta_q n (3 * z))) ^ 7 /
        ((∏' n, (1 - eta_q n z)) ^ 5 * (∏' n, (1 - eta_q n (6 * z))) ^ 5) := by
  have hq : cexp (2 * π * I * (2 * z) / 24) ^ 7 * cexp (2 * π * I * (3 * z) / 24) ^ 7 =
      cexp (2 * π * I * z / 24) ^ 5 * cexp (2 * π * I * (6 * z) / 24) ^ 5 := by
    simp only [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [aperyWeightTwoForm, ModularForm.eta, Function.Periodic.qParam, ofReal_ofNat]
  rw [eta_quot_aux' _ _ _ _ _ _ _ _ (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) hq]

/-- `f` has no zero on `ℍ`. -/
theorem ModularForm.aperyWeightTwoForm_ne_zero (z : ℍ) : aperyWeightTwoForm z ≠ 0 := by
  have h1 := eta_mul_ne_zero z 1 one_pos
  have h2 := eta_mul_ne_zero z 2 two_pos
  have h3 := eta_mul_ne_zero z 3 three_pos
  have h6 := eta_mul_ne_zero z 6 (by norm_num)
  simp only [ofReal_one, one_mul, ofReal_ofNat] at h1 h2 h3 h6
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3))
    (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h6))

/-- `g = Σ σ₃(n)(qⁿ - 28q²ⁿ + 63q³ⁿ - 36q⁶ⁿ)` termwise: the constant terms of
`G₄ = 1/240 + Σ σ₃(n) qⁿ` cancel and the normalisation is Zagier's `G₄`, not `E₄`. -/
theorem ModularForm.aperyWeightFourForm_eq (z : ℍ) :
    aperyWeightFourForm z =
      (∑' n : ℕ+, (σ 3 n : ℂ) * cexp (2 * π * I * z) ^ (n : ℕ)) -
        28 * (∑' n : ℕ+, (σ 3 n : ℂ) * cexp (2 * π * I * (2 * z)) ^ (n : ℕ)) +
        63 * (∑' n : ℕ+, (σ 3 n : ℂ) * cexp (2 * π * I * (3 * z)) ^ (n : ℕ)) -
        36 * (∑' n : ℕ+, (σ 3 n : ℂ) * cexp (2 * π * I * (6 * z)) ^ (n : ℕ)) := by
  have hc : ∀ c : ℝ, 0 < c → ((ofComplex ((c : ℂ) * z) : ℍ) : ℂ) = c * z := fun c hc ↦ by
    rw [ofComplex_apply_of_im_pos (by rw [im_ofReal_mul]; exact mul_pos hc z.im_pos)]
  have h2 := hc 2 two_pos
  have h3 := hc 3 three_pos
  have h6 := hc 6 (by norm_num)
  simp only [ofReal_ofNat] at h2 h3 h6
  simp only [aperyWeightFourForm, E₄_eq, h2, h3, h6]
  ring

/-- `g(z + 1) = g(z)`: `g` is invariant under `T = (1 1; 0 1) ∈ Γ₀(6)`. -/
theorem ModularForm.aperyWeightFourForm_vadd_one (z : ℍ) :
    aperyWeightFourForm ((1 : ℝ) +ᵥ z) = aperyWeightFourForm z := by
  rw [aperyWeightFourForm_eq, aperyWeightFourForm_eq, coe_vadd, ofReal_one,
    show 2 * π * I * (1 + (z : ℂ)) = 2 * π * I * (1 * (1 + z)) by ring,
    cexp_shift 1 1 (by norm_num), cexp_shift 2 2 (by norm_num), cexp_shift 3 3 (by norm_num),
    cexp_shift 6 6 (by norm_num), one_mul]

/-- The Eichler integral of `E₄` (weight 4, width 1) is `Σ 240 σ₃(n) n⁻³ qⁿ`: the exponent is
`-(k - 1) = -3`, the normalisation is `D = q d/dq`. -/
theorem ModularForm.eichlerIntegral_E₄ (z : ℍ) :
    eichlerIntegral 1 4 E₄ z =
      ∑' n : ℕ, 240 * (σ 3 (n + 1) : ℂ) / (n + 1 : ℂ) ^ 3 * cexp (2 * π * I * z) ^ (n + 1) := by
  have hb : (bernoulli 4 : ℂ) = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (n := 4) (by norm_num), bernoulli'_four]
    push_cast
    ring
  unfold eichlerIntegral
  congr 1
  funext n
  rw [E₄, EisensteinSeries.E_qExpansion_coeff (k := 4) (by norm_num) ⟨2, rfl⟩ (n + 1),
    if_neg (Nat.add_one_ne_zero n), hb]
  simp only [Function.Periodic.qParam, ofReal_one, div_one,
    show (1 : ℤ) - 4 = -(3 : ℕ) from rfl, zpow_neg, zpow_natCast]
  push_cast
  ring

/-- The Eichler integral drops the constant term: that of the constant function `1` is `0`
(no `a₀ (2πiz)^{k-1}/(k-1)!` term). -/
theorem ModularForm.eichlerIntegral_one (h : ℝ) (k : ℤ) (z : ℍ) : eichlerIntegral h k 1 z = 0 := by
  simp [eichlerIntegral, qExpansion_one]

/-- At `γ = T = (1 1; 0 1)` for width 1: `g̃(z + 1) = g̃(z)`, so `g̃|_{2-k} T - g̃` is
the zero polynomial, for every weight `k` and every `g`. -/
theorem ModularForm.eichlerIntegral_vadd_one (k : ℤ) (g : ℍ → ℂ) (z : ℍ) :
    eichlerIntegral 1 k g ((1 : ℝ) +ᵥ z) = eichlerIntegral 1 k g z := by
  unfold eichlerIntegral
  congr 1
  funext n
  congr 1
  simp only [Function.Periodic.qParam, coe_vadd, ofReal_one, div_one]
  rw [show 2 * (π : ℂ) * I * (1 + (z : ℂ)) = 2 * π * I * (1 * (1 + z)) by ring,
    cexp_shift 1 1 (by norm_num), one_mul]
