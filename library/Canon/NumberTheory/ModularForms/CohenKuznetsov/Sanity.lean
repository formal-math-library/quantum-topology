import Canon.NumberTheory.ModularForms.CohenKuznetsov
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

open UpperHalfPlane hiding I
open Complex EisensteinSeries
open scoped Real MatrixGroups Derivative Manifold

noncomputable section

namespace Derivative

/-- `q = e^{2πiz}` on `ℍ`. -/
abbrev qFun : ℍ → ℂ := fun z ↦ cexp (2 * π * I * z)

lemma D_zero' : normalizedDerivOfComplex (0 : ℍ → ℂ) = 0 :=
  normalizedDerivOfComplex_const 0

lemma iterate_D_const (c : ℂ) (n : ℕ) :
    normalizedDerivOfComplex^[n + 1] (fun _ : ℍ ↦ c) = 0 := by
  rw [Function.iterate_succ_apply, normalizedDerivOfComplex_const]
  exact Function.iterate_fixed D_zero' n

lemma D_qFun : normalizedDerivOfComplex qFun = qFun := by
  funext z
  have h : (qFun ∘ ofComplex) =ᶠ[nhds (z : ℂ)] fun w ↦ cexp (2 * π * I * w) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [Function.comp_apply, ofComplex_apply_of_im_pos hw]
  have hd : HasDerivAt (fun w : ℂ ↦ cexp (2 * π * I * w))
      (cexp (2 * π * I * z) * (2 * π * I)) z := by
    simpa using ((hasDerivAt_id (z : ℂ)).const_mul (2 * π * I)).cexp
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [normalizedDerivOfComplex, h.deriv_eq, hd.deriv]
  field_simp

/-- `f_D` of a constant (weight-`0` modular form) is the constant series: `Dⁿ c = 0`, `n ≥ 1`. -/
theorem cohenKuznetsov_const (k c : ℂ) :
    cohenKuznetsov k (fun _ ↦ c) = PowerSeries.C (fun _ ↦ c) := by
  ext n : 1
  rcases n with _ | n
  · simp [cohenKuznetsov, cohenKuznetsovOf]
  · simp only [cohenKuznetsov, cohenKuznetsovOf, PowerSeries.coeff_mk, iterate_D_const,
      smul_zero, PowerSeries.coeff_C, Nat.add_one_ne_zero, if_false]

/-- The `X²` coefficient of `f_D` for `f = q` (`D q = q`) is `q / (2! (k)_2) = q / (2k(k+1))`. -/
theorem coeff_two_cohenKuznetsov_qFun (k : ℂ) :
    PowerSeries.coeff 2 (cohenKuznetsov k qFun) = (2 * (k * (k + 1)))⁻¹ • qFun := by
  simp only [cohenKuznetsov, cohenKuznetsovOf, PowerSeries.coeff_mk,
    Function.iterate_fixed D_qFun]
  congr 1
  rw [ascPochhammer_succ_eval, ascPochhammer_one, Polynomial.eval_X]
  norm_num [Nat.factorial]

lemma fderiv_one_comp (z : ℍ) : fderiv ℝ ((fun _ : ℍ ↦ (1 : ℂ)) ∘ ofComplex) (z : ℂ) = 0 := by
  simp [Function.comp_def]

/-- `f_∂(1) = e^{-X/4πy} f_D(1) = e^{-X/4πy}` at order `X`: `∂_k 1 / k = -1/(4πy)`, `k ≠ 0`. -/
theorem coeff_one_modifiedCohenKuznetsov_one {k : ℂ} (hk : k ≠ 0) :
    PowerSeries.coeff 1 (modifiedCohenKuznetsov k fun _ ↦ 1) =
      fun z : ℍ ↦ (-1 / (4 * π * z.im) : ℂ) := by
  funext z
  simp only [modifiedCohenKuznetsov, cohenKuznetsovOf, PowerSeries.coeff_mk, Pi.smul_apply,
    smul_eq_mul, maassShimuraIter, maassShimura, fderiv_one_comp, zero_apply,
    Nat.factorial_one, Nat.cast_one, ascPochhammer_one, Polynomial.eval_X, one_mul,
    CharP.cast_eq_zero, mul_zero, add_zero, mul_one]
  rw [inv_mul_eq_iff_eq_mul₀ hk]
  ring

lemma wirtinger_of_mdiff {f : ℍ → ℂ} (hf : MDiff f) (z : ℍ) :
    (fderiv ℝ (f ∘ ofComplex) z 1 - I * fderiv ℝ (f ∘ ofComplex) z I) / 2 =
      deriv (f ∘ ofComplex) z := by
  have h := (UpperHalfPlane.mdifferentiableAt_iff.mp (hf z)).hasDerivAt
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]
  linear_combination (-(deriv (f ∘ ofComplex) z) / 2) * I_sq

/-- For holomorphic `f`, `f_ϑ = e^{-X E₂*/12} f_∂` at order `X`:
`∂_k f / k = ϑ_k f / k + (E₂*/12) f` (eq. (66), `E₂* = E₂ - 3/(πy)`). -/
theorem coeff_one_modifiedCohenKuznetsov_eq {k : ℂ} (hk : k ≠ 0) {f : ℍ → ℂ} (hf : MDiff f) :
    PowerSeries.coeff 1 (modifiedCohenKuznetsov k f) =
      PowerSeries.coeff 1 (serreCohenKuznetsov k f) + fun z ↦ E2Star z / 12 * f z := by
  funext z
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hy : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_pos.ne'
  simp only [modifiedCohenKuznetsov, serreCohenKuznetsov, cohenKuznetsovOf, PowerSeries.coeff_mk,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, maassShimuraIter, modifiedSerreDerivative,
    maassShimura, wirtinger_of_mdiff hf z, serreDerivative_apply, normalizedDerivOfComplex,
    E2Star, Nat.factorial_one, Nat.cast_one, ascPochhammer_one, Polynomial.eval_X, one_mul,
    CharP.cast_eq_zero, mul_zero, add_zero]
  field_simp
  ring

/-- In weight `0`, `ϑ^[n] 1 = 0` for `n ≥ 1`: the coefficient `r(k + r - 1)` of `E₄ ϑ^[r-1]`
vanishes at `r = 1`, `k = 0`. -/
theorem modifiedSerreDerivative_weight_zero_one (n : ℕ) :
    modifiedSerreDerivative 0 (fun _ ↦ 1) (n + 1) = 0 := by
  have key : ∀ n : ℕ, modifiedSerreDerivative 0 (fun _ ↦ 1) (n + 1) = 0 ∧
      modifiedSerreDerivative 0 (fun _ ↦ 1) (n + 2) = 0 := by
    intro n
    induction n with
    | zero =>
      have h1 : modifiedSerreDerivative 0 (fun _ ↦ 1) (0 + 1) = 0 := by
        funext z
        simp [modifiedSerreDerivative]
      refine ⟨h1, ?_⟩
      rw [modifiedSerreDerivative.eq_3, h1]
      funext z
      simp [D_zero']
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [show n + 1 + 2 = (n + 1) + 2 from rfl, modifiedSerreDerivative.eq_3,
        show n + 1 + 1 = n + 2 from rfl, ih.2, ih.1]
      funext z
      simp [D_zero']
  exact (key n).1

/-- Given Ramanujan's identity `D(E₂/12) = (E₂² - E₄)/144`, `ϑ^[n] = ϑ_{E₂/12}^[n]`
(`ω = D(E₂/12) - (E₂/12)² = -E₄/144`). -/
theorem modifiedSerreDerivative_eq_with
    (hR : normalizedDerivOfComplex (fun z ↦ E2 z / 12) =
      fun z ↦ (E2 z ^ 2 - ModularForm.E₄ z) / 144) (k : ℂ) (f : ℍ → ℂ) (n : ℕ) :
    modifiedSerreDerivative k f n = modifiedSerreDerivativeWith (fun z ↦ E2 z / 12) k f n := by
  have hS : ∀ (k : ℂ) (g : ℍ → ℂ),
      serreDerivativeWith (fun z ↦ E2 z / 12) k g = serreDerivative k g := by
    intro k g
    funext z
    simp only [serreDerivativeWith, serreDerivative_apply]
    ring
  have hω : serreOmega (fun z ↦ E2 z / 12) = fun z ↦ -(ModularForm.E₄ z / 144) := by
    funext z
    simp only [serreOmega, hR]
    ring
  have key : ∀ n : ℕ,
      modifiedSerreDerivative k f n = modifiedSerreDerivativeWith (fun z ↦ E2 z / 12) k f n ∧
      modifiedSerreDerivative k f (n + 1) =
        modifiedSerreDerivativeWith (fun z ↦ E2 z / 12) k f (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨rfl, (hS k f).symm⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [show n + 1 + 1 = n + 2 from rfl, modifiedSerreDerivative.eq_3,
        modifiedSerreDerivativeWith.eq_3, ih.1, ih.2]
      funext z
      simp only [hS, hω]
      ring
  exact (key n).1

/-- For a constant `φ = c` (`ω = -c²`), `ϑ_φ^[n] 1 = (-c)ⁿ (k)_n`. -/
theorem modifiedSerreDerivativeWith_const (c k : ℂ) (n : ℕ) :
    modifiedSerreDerivativeWith (fun _ ↦ c) k (fun _ ↦ 1) n =
      fun _ ↦ (-c) ^ n * (ascPochhammer ℂ n).eval k := by
  have key : ∀ n : ℕ,
      modifiedSerreDerivativeWith (fun _ ↦ c) k (fun _ ↦ 1) n =
        (fun _ ↦ (-c) ^ n * (ascPochhammer ℂ n).eval k) ∧
      modifiedSerreDerivativeWith (fun _ ↦ c) k (fun _ ↦ 1) (n + 1) =
        fun _ ↦ (-c) ^ (n + 1) * (ascPochhammer ℂ (n + 1)).eval k := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · funext z
        simp [modifiedSerreDerivativeWith]
      · funext z
        simp only [zero_add, modifiedSerreDerivativeWith, serreDerivativeWith,
          normalizedDerivOfComplex_const, Pi.zero_apply, ascPochhammer_one, Polynomial.eval_X,
          pow_one]
        ring
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [show n + 1 + 1 = n + 2 from rfl, modifiedSerreDerivativeWith.eq_3, ih.1, ih.2]
      funext z
      simp only [serreDerivativeWith, serreOmega, normalizedDerivOfComplex_const, Pi.zero_apply,
        ascPochhammer_succ_eval]
      push_cast
      ring
  exact (key n).1

/-- For `φ = 0` (`ϑ_0 = D`, `ω = 0`), `ϑ_φ^[n] f = Dⁿ f`. -/
theorem modifiedSerreDerivativeWith_zero (k : ℂ) (f : ℍ → ℂ) (n : ℕ) :
    modifiedSerreDerivativeWith 0 k f n = normalizedDerivOfComplex^[n] f := by
  have key : ∀ n : ℕ, modifiedSerreDerivativeWith 0 k f n = normalizedDerivOfComplex^[n] f ∧
      modifiedSerreDerivativeWith 0 k f (n + 1) = normalizedDerivOfComplex^[n + 1] f := by
    intro n
    induction n with
    | zero =>
      refine ⟨rfl, ?_⟩
      funext z
      simp [modifiedSerreDerivativeWith, serreDerivativeWith]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [show n + 1 + 1 = n + 2 from rfl, modifiedSerreDerivativeWith.eq_3, ih.1, ih.2]
      funext z
      simp [serreDerivativeWith, serreOmega, D_zero', Function.iterate_succ_apply']
  exact (key n).1

/-- `f_{ϑ_φ} = e^{-φX} f_D` for `φ = c`, `f = 1`: the `Xⁿ` coefficient is `(-c)ⁿ/n!` when
`(k)_n ≠ 0`. -/
theorem coeff_serreCohenKuznetsovWith_const (c k : ℂ) (n : ℕ)
    (hk : (ascPochhammer ℂ n).eval k ≠ 0) :
    PowerSeries.coeff n (serreCohenKuznetsovWith (fun _ ↦ c) k fun _ ↦ 1) =
      fun _ ↦ (-c) ^ n / n.factorial := by
  funext z
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  simp only [serreCohenKuznetsovWith, cohenKuznetsovOf, PowerSeries.coeff_mk,
    modifiedSerreDerivativeWith_const, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- `f_{ϑ_φ} = e^{-φX} f_D` at `φ = 0`: `f_{ϑ_0} = f_D`. -/
theorem serreCohenKuznetsovWith_zero (k : ℂ) (f : ℍ → ℂ) :
    serreCohenKuznetsovWith 0 k f = cohenKuznetsov k f := by
  simp only [serreCohenKuznetsovWith, cohenKuznetsov]
  congr 1
  funext n
  exact modifiedSerreDerivativeWith_zero k f n

/-- `f_ϑ(1) = e^{-X E₂/12} f_D(1) = e^{-X E₂/12}` at order `X`: `ϑ_k 1 / k = -E₂/12`, `k ≠ 0`. -/
theorem coeff_one_serreCohenKuznetsov_one {k : ℂ} (hk : k ≠ 0) :
    PowerSeries.coeff 1 (serreCohenKuznetsov k fun _ ↦ 1) = fun z ↦ -(E2 z / 12) := by
  funext z
  simp only [serreCohenKuznetsov, cohenKuznetsovOf, PowerSeries.coeff_mk, modifiedSerreDerivative,
    Pi.smul_apply, smul_eq_mul, serreDerivative_apply, normalizedDerivOfComplex_const,
    Pi.zero_apply, Nat.factorial_one, Nat.cast_one, ascPochhammer_one, Polynomial.eval_X, one_mul]
  rw [inv_mul_eq_iff_eq_mul₀ hk]
  ring

/-- Given Ramanujan's identity, `f_ϑ = f_{ϑ_φ}` at `φ = E₂/12` (Zagier's `Γ = Γ₁` case). -/
theorem serreCohenKuznetsov_eq_with
    (hR : normalizedDerivOfComplex (fun z ↦ E2 z / 12) =
      fun z ↦ (E2 z ^ 2 - ModularForm.E₄ z) / 144) (k : ℂ) (f : ℍ → ℂ) :
    serreCohenKuznetsov k f = serreCohenKuznetsovWith (fun z ↦ E2 z / 12) k f := by
  simp only [serreCohenKuznetsov, serreCohenKuznetsovWith]
  congr 1
  funext n
  exact modifiedSerreDerivative_eq_with hR k f n

open MvPolynomial in
/-- `P_1 = ϑ E₄ = -R/3`. -/
theorem modifiedSerrePoly_one : modifiedSerrePoly 1 = -(C (1 / 3) * X 1) := by
  simp [modifiedSerrePoly, pderiv_X]

open MvPolynomial in
/-- `P_2 = ϑ^[2] E₄ = Q²/6 - Q²/36 = 5Q²/36`. -/
theorem modifiedSerrePoly_two : modifiedSerrePoly 2 = C (5 / 36) * X 0 ^ 2 := by
  have h : modifiedSerrePoly 2 = -(C (1 / 3) * X 1 * pderiv 0 (modifiedSerrePoly 1)) -
      C (1 / 2) * X 0 ^ 2 * pderiv 1 (modifiedSerrePoly 1) -
      C ((((0 : ℕ) : ℚ) + 1) * ((0 : ℕ) + 4) / 144) * X 0 * modifiedSerrePoly 0 := rfl
  rw [h, modifiedSerrePoly_one, map_neg, map_neg, pderiv_C_mul, pderiv_C_mul,
    pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), pderiv_X_self]
  apply MvPolynomial.funext
  intro x
  simp only [modifiedSerrePoly, map_sub, map_neg, map_mul, map_pow, eval_C, eval_X, mul_zero,
    neg_zero, mul_one, map_zero]
  push_cast
  ring

open Polynomial in
/-- `p_1 = -t/3` (`P_1 = -R/3 = Q^{3/2} p_1(R/Q^{3/2})`). -/
theorem modifiedSerrePolyOneVar_one : modifiedSerrePolyOneVar 1 = C (-1 / 3) * X := by
  apply Polynomial.funext
  intro t
  simp only [modifiedSerrePolyOneVar, derivative_one, mul_zero, zero_sub, eval_neg, eval_mul,
    eval_C, eval_X]
  ring

open Polynomial in
/-- `p_2 = 5/36` (`P_2 = 5Q²/36 = Q² p_2`). -/
theorem modifiedSerrePolyOneVar_two : modifiedSerrePolyOneVar 2 = C (5 / 36) := by
  apply Polynomial.funext
  intro t
  simp [modifiedSerrePolyOneVar]
  ring

end Derivative

namespace ModularForm

lemma const_mem_holomorphicModerateGrowth' (c : ℂ) :
    (fun _ : ℍ ↦ c) ∈ holomorphicModerateGrowth := by
  refine ⟨mdifferentiable_const, fun C hC ↦ ⟨?_, ?_⟩⟩
  · refine Asymptotics.IsBigO.of_bound ‖c‖ (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [Real.norm_eq_abs, Real.abs_exp]
    exact le_mul_of_one_le_right (norm_nonneg c) (Real.one_le_exp (mul_pos hC z.im_pos).le)
  · refine Asymptotics.IsBigO.of_bound ‖c‖ (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [Real.norm_eq_abs, Real.abs_exp]
    exact le_mul_of_one_le_right (norm_nonneg c) (Real.one_le_exp (div_pos hC z.im_pos).le)

lemma levelOneSL_denom_cohenKuznetsov (g : SL(2, ℤ)) (z : ℍ) :
    denom (Matrix.SpecialLinearGroup.map (algebraMap ℤ ℝ) g : GL (Fin 2) ℝ) z = denom g z := rfl

/-- The identity operator `1 = D⁰` is `κ`-twisted `Γ`-invariant for every `Γ` and `κ`
(`(cz+d)^κ (cz+d)^{-κ} = 1`, and `J^{1-0} J^{-0-1} = 1`). -/
theorem isTwistedInvariantPseudoDiff_one (Γ : Subgroup SL(2, ℝ)) (κ : ℂ) :
    IsTwistedInvariantPseudoDiff Γ κ 1 := by
  refine ⟨fun n ↦ ?_, fun γ _ N z ↦ ?_⟩
  · rw [HahnSeries.coeff_one]
    split_ifs
    · exact const_mem_holomorphicModerateGrowth' 1
    · exact zero_mem _
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [HahnSeries.coeff_one]
    split_ifs with h
    · have hj : ((j : ℤ) : ℂ) - (N : ℂ) = 0 := by
        rw [sub_eq_zero]
        exact_mod_cast (by omega : (j : ℤ) = N)
      rw [hj]
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · have hN : N = 0 := by omega
        subst hN
        have hd : denom γ z ≠ 0 := denom_ne_zero _ z
        have hκ : denom γ z ^ κ ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hd]
        simp [Complex.cpow_neg, hd, hκ]
      · rw [Ring.choose_zero_pos ℂ hpos]
        simp
    · simp

/-- `D = D^{-(-1)}` (leading coefficient `1` of weight `0 ≠ 2h = -2`) is not `SL(2, ℤ)`-invariant:
at `γ = S`, `z = i` the `D¹` coefficients are `(cz+d)² = i² = -1` and `1`. -/
theorem not_isTwistedInvariantPseudoDiff_D :
    ¬ IsTwistedInvariantPseudoDiff ⊤ 0 (HahnSeries.single (-1) 1) := by
  intro h
  have h1 := h.smul_eq _
    (Subgroup.mem_top (Matrix.SpecialLinearGroup.map (algebraMap ℤ ℝ) ModularGroup.S)) (-1)
    UpperHalfPlane.I
  rw [HahnSeries.order_single one_ne_zero, levelOneSL_denom_cohenKuznetsov,
    ModularGroup.denom_S] at h1
  norm_num [HahnSeries.coeff_single, Ring.choose_zero_right] at h1

open Filter Asymptotics

/-- `SL(2, ℤ)` as a subgroup of `SL(2, ℝ)`. -/
def levelOneSLTwoR : Subgroup SL(2, ℝ) :=
  (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)).range

/-- A holomorphic `f` with `|f(z)| ≤ K (1 + y + 1/y)^N` on `ℍ` is in `Hol₀(ℍ)`. -/
lemma mem_holomorphicModerateGrowth_of_bound' {f : ℍ → ℂ} (hf : MDiff f) (K : ℝ) (N : ℕ)
    (hb : ∀ z : ℍ, ‖f z‖ ≤ K * (1 + z.im + z.im⁻¹) ^ N) : f ∈ holomorphicModerateGrowth := by
  have hK : 0 ≤ K := by
    have h := (norm_nonneg _).trans (hb UpperHalfPlane.I)
    have hP : 0 < (1 + UpperHalfPlane.I.im + UpperHalfPlane.I.im⁻¹) ^ N := by
      have := UpperHalfPlane.I.im_pos
      positivity
    by_contra hK
    nlinarith [mul_neg_of_neg_of_pos (not_le.mp hK) hP]
  refine ⟨hf, fun C hC ↦ ⟨?_, ?_⟩⟩
  · refine IsBigO.of_bound (K * 3 ^ N * (N.factorial / C ^ N)) ?_
    filter_upwards [(eventually_ge_atTop (1 : ℝ)).comap UpperHalfPlane.im] with z hz
    have hy := z.im_pos
    have h1 : (1 + z.im + z.im⁻¹) ^ N ≤ (3 * z.im) ^ N :=
      pow_le_pow_left₀ (by positivity) (by linarith [inv_le_one_of_one_le₀ hz]) N
    have h2 : (C * z.im) ^ N / N.factorial ≤ Real.exp (C * z.im) :=
      Real.pow_div_factorial_le_exp _ (by positivity) N
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    calc ‖f z‖ ≤ K * (1 + z.im + z.im⁻¹) ^ N := hb z
      _ ≤ K * (3 * z.im) ^ N := mul_le_mul_of_nonneg_left h1 hK
      _ = K * 3 ^ N * (N.factorial / C ^ N) * ((C * z.im) ^ N / N.factorial) := by
        have : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
        field_simp
        ring
      _ ≤ K * 3 ^ N * (N.factorial / C ^ N) * Real.exp (C * z.im) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
  · refine IsBigO.of_bound (K * 3 ^ N * (N.factorial / C ^ N)) ?_
    filter_upwards [(eventually_mem_set.mpr (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).comap
      UpperHalfPlane.im] with z hz
    have hy := z.im_pos
    have h1 : (1 + z.im + z.im⁻¹) ^ N ≤ (3 * z.im⁻¹) ^ N := by
      refine pow_le_pow_left₀ (by positivity) ?_ N
      have : 1 ≤ z.im⁻¹ := one_le_inv₀ hy |>.mpr hz.2
      linarith [hz.2]
    have h2 : (C / z.im) ^ N / N.factorial ≤ Real.exp (C / z.im) :=
      Real.pow_div_factorial_le_exp _ (by positivity) N
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    calc ‖f z‖ ≤ K * (1 + z.im + z.im⁻¹) ^ N := hb z
      _ ≤ K * (3 * z.im⁻¹) ^ N := mul_le_mul_of_nonneg_left h1 hK
      _ = K * 3 ^ N * (N.factorial / C ^ N) * ((C / z.im) ^ N / N.factorial) := by
        have : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
        field_simp
        ring
      _ ≤ K * 3 ^ N * (N.factorial / C ^ N) * Real.exp (C / z.im) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

/-- `E₄ ∈ Hol₀(ℍ)`: `|E₄(z)| ≤ C max(1, y⁻⁴) ≤ C (1 + y + 1/y)⁴`. -/
lemma E₄_mem_holomorphicModerateGrowth : ⇑ModularForm.E₄ ∈ holomorphicModerateGrowth := by
  obtain ⟨C, hC⟩ := ModularFormClass.exists_bound (by norm_num : (0 : ℤ) ≤ 4) ModularForm.E₄
  refine mem_holomorphicModerateGrowth_of_bound' (ModularFormClass.holo ModularForm.E₄) C 4
    fun z ↦ (hC z).trans ?_
  have hy := z.im_pos
  have hC0 : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hC z)
    have : 0 < max 1 (1 / z.im ^ (4 : ℤ)) := lt_max_of_lt_left one_pos
    exact nonneg_of_mul_nonneg_left h this
  refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) hC0
  · exact one_le_pow₀ (by linarith [inv_pos.mpr hy])
  · rw [one_div, zpow_ofNat, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 4

/-- For `f` holomorphic of moderate growth with `f(γz) = (cz+d)^{2h} f(z)` on `Γ`, the one-term
operator `f D^{-h}` is `(h + 1)`-twisted `Γ`-invariant (Bol's identity). -/
theorem isTwistedInvariantPseudoDiff_single {Γ : Subgroup SL(2, ℝ)} (h : ℤ) {f : ℍ → ℂ}
    (hf : f ∈ holomorphicModerateGrowth)
    (hinv : ∀ γ ∈ Γ, ∀ z : ℍ, f (γ • z) = denom γ z ^ (2 * h) * f z) :
    IsTwistedInvariantPseudoDiff Γ ((h : ℂ) + 1) (HahnSeries.single h f) := by
  refine ⟨fun n ↦ ?_, fun γ hγ N z ↦ ?_⟩
  · rw [HahnSeries.coeff_single]
    split_ifs
    · exact hf
    · exact zero_mem _
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [HahnSeries.coeff_single]
    split_ifs with hN
    · have hd : denom γ z ≠ 0 := denom_ne_zero _ z
      have hfun : (fun w : ℍ ↦ denom γ w ^ (-(N - j) - 1)) =
          fun w : ℍ ↦ denom γ w ^ (-((h : ℂ) + 1)) := by
        funext w
        rw [show -((h : ℂ) + 1) = ((-(N - j) - 1 : ℤ) : ℂ) by rw [hN]; push_cast; ring,
          Complex.cpow_intCast]
      rw [hfun, hinv γ hγ z, hN, show ((h : ℂ) + 1) = ((h + 1 : ℤ) : ℂ) by push_cast; ring,
        Complex.cpow_intCast, show h + 1 = 2 * h + (1 - h) by ring, zpow_add₀ hd]
      ring
    · simp

/-- `E₄ D^{-2}` (`X = D^{-1}`, leading coefficient the weight-`4` Eisenstein series
`E₄ = 1 + 240q + ⋯`) is a `3`-twisted `SL(2, ℤ)`-invariant pseudodifferential operator: the
twisted law `Ψ(γz) = (cz+d)³ Ψ(z) (cz+d)^{-3}` is Bol's identity for `(J²D)^{-2}`.
See more: Zagier, *Elliptic modular forms and their applications*, §5.2, 'Exotic Multiplications
of Modular Forms', p. 57 (twisted invariant operators with leading coefficient in `M_{2h}(Γ)`). -/
theorem twistedInvariantPseudoDiff_E₄ :
    IsTwistedInvariantPseudoDiff levelOneSLTwoR 3 (HahnSeries.single 2 ⇑ModularForm.E₄) := by
  have h := isTwistedInvariantPseudoDiff_single (Γ := levelOneSLTwoR) 2
    E₄_mem_holomorphicModerateGrowth ?_
  · norm_num at h
    exact h
  · rintro γ ⟨g, rfl⟩ z
    exact SlashInvariantForm.slash_action_eqn'' (Γ := 𝒮ℒ) ModularForm.E₄
      (γ := Matrix.SpecialLinearGroup.mapGL ℝ g) (MonoidHom.mem_range.mpr ⟨g, rfl⟩) z

/-- `E₄ D^{-2}` is a non-zero operator: its `D^{-2}` coefficient is `E₄ ≠ 0`. -/
theorem single_E₄_ne_zero :
    (HahnSeries.single 2 ⇑ModularForm.E₄ : LaurentSeries (ℍ → ℂ)) ≠ 0 := by
  rw [Ne, HahnSeries.single_eq_zero_iff]
  intro h
  exact EisensteinSeries.E_ne_zero (by norm_num : 3 ≤ 4) (by decide) (DFunLike.coe_injective h)

end ModularForm
