import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Wirtinger
import Canon.Lemmas.StableMappingClass.Recon.Isothermal.TorusFourier
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Ring.Units

/-!
# The Beltrami equation with a small series of monomials

On the absolutely convergent series of monomials the operator taking `∂̄v` to `∂v` multiplies
each coefficient by a number of length at most one, and a product is a convolution, so a Neumann
series solves `∂̄F = μ ∂F` near the identity when `μ` has small coefficients, continuously in them.

## Main definitions

* `StableMappingClass.Recon.seriesSolution`: the coefficients of `∂̄` of the solution.
* `StableMappingClass.Recon.seriesMap`: the solution.

## Main results

* `StableMappingClass.Recon.seriesMap_spec`: the equation and injectivity.
* `StableMappingClass.Recon.norm_seriesSolution_sub_le`: the continuity.
-/

noncomputable section

open Complex Set Filter Topology
open StableMappingClass.Moduli (wirtinger wirtingerBar eq_wirtinger_of_fderiv_apply)
open scoped ComplexConjugate ENNReal lp

namespace StableMappingClass.Recon

/-- The absolutely summable families of coefficients. -/
abbrev Coeff : Type :=
  lp (fun _ : Fin 2 → ℤ => ℂ) 1

/-- Membership is absolute summability. -/
theorem memℓp_one_iff {f : (Fin 2 → ℤ) → ℂ} : Memℓp f 1 ↔ Summable fun k => ‖f k‖ := by
  rw [memℓp_gen_iff (by simp)]
  simp

/-- The norm is the sum of the lengths. -/
theorem norm_coeff_eq (a : Coeff) : ‖a‖ = ∑' k, ‖a k‖ := by
  rw [lp.norm_eq_tsum_rpow (by simp)]
  simp

/-- The lengths are summable. -/
theorem summable_norm_coeff (a : Coeff) : Summable fun k => ‖a k‖ :=
  memℓp_one_iff.1 (lp.memℓp a)

/-- Translation of the index, the product with a monomial. -/
def shiftCoeff (n : Fin 2 → ℤ) : Coeff →L[ℂ] Coeff :=
  LinearMap.mkContinuous
    { toFun := fun a => ⟨fun k => a (k - n), memℓp_one_iff.2
        ((summable_norm_coeff a).comp_injective (Equiv.subRight n).injective)⟩
      map_add' := fun a b => rfl
      map_smul' := fun c a => rfl } 1 fun a => by
    rw [one_mul, norm_coeff_eq, norm_coeff_eq]
    exact ((Equiv.subRight n).tsum_eq fun k => ‖a k‖).le

/-- The translations have norm at most one. -/
theorem norm_shiftCoeff_le (n : Fin 2 → ℤ) : ‖shiftCoeff n‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The multiplier of `∂` at `k`: `π (i k₀ + k₁)`. -/
def holSymbol (k : Fin 2 → ℤ) : ℂ :=
  Real.pi * (I * k 0 + k 1)

/-- The multiplier of `∂̄` at `k`: `π (i k₀ - k₁)`. -/
def antiSymbol (k : Fin 2 → ℤ) : ℂ :=
  Real.pi * (I * k 0 - k 1)

/-- Off zero the multiplier of `∂̄` has length at least one, that of `∂`. -/
theorem symbol_bounds {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    1 ≤ ‖antiSymbol k‖ ∧ ‖holSymbol k‖ = ‖antiSymbol k‖ := by
  have h : ∀ s : ℝ, ‖(I * k 0 + s * k 1 : ℂ)‖ ^ 2 = (k 0 : ℝ) ^ 2 + s ^ 2 * (k 1 : ℝ) ^ 2 :=
    fun s => by simp [Complex.sq_norm, Complex.normSq_apply]; ring
  have hp := h 1
  have hn := h (-1)
  simp only [ofReal_one, one_mul, ofReal_neg, neg_one_mul, one_pow, even_two, Even.neg_pow,
    ← sub_eq_add_neg] at hp hn
  have h1 : (1 : ℝ) ≤ (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ k 0 ^ 2 + k 1 ^ 2 := by
      by_contra h
      have h0 : k 0 ^ 2 = 0 := by nlinarith [sq_nonneg (k 0), sq_nonneg (k 1)]
      have h1 : k 1 ^ 2 = 0 := by nlinarith [sq_nonneg (k 0), sq_nonneg (k 1)]
      exact hk (funext (Fin.forall_fin_two.2 ⟨by simpa using h0, by simpa using h1⟩))
    exact_mod_cast this
  have hpos : 1 ≤ ‖(I * k 0 - k 1 : ℂ)‖ := by nlinarith [norm_nonneg (I * k 0 - k 1 : ℂ)]
  refine ⟨?_, ?_⟩
  · rw [antiSymbol, norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    nlinarith [Real.two_le_pi]
  · rw [holSymbol, antiSymbol, norm_mul, norm_mul, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)
      |>.1 (hp.trans hn.symm)]

/-- The quotient of the multipliers, zero at zero. -/
def beurlingSymbol (k : Fin 2 → ℤ) : ℂ :=
  holSymbol k / antiSymbol k

/-- It has length at most one. -/
theorem norm_beurlingSymbol_le (k : Fin 2 → ℤ) : ‖beurlingSymbol k‖ ≤ 1 := by
  by_cases hk : k = 0
  · simp [beurlingSymbol, holSymbol, hk]
  · rw [beurlingSymbol, norm_div, (symbol_bounds hk).2,
      div_self (one_pos.trans_le (symbol_bounds hk).1).ne']

/-- The operator multiplying the coefficient at `k` by a number of length at most one. -/
def diagonalCoeff (s : (Fin 2 → ℤ) → ℂ) (hs : ∀ k, ‖s k‖ ≤ 1) : Coeff →L[ℂ] Coeff :=
  LinearMap.mkContinuous
    { toFun := fun a => ⟨fun k => s k * a k, memℓp_one_iff.2
        ((summable_norm_coeff a).of_nonneg_of_le (fun k => norm_nonneg _) fun k => by
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hs k))⟩
      map_add' := fun a b => lp.ext (funext fun k => mul_add _ _ _)
      map_smul' := fun c a => lp.ext (funext fun k => mul_left_comm _ _ _) } 1 fun a => by
    rw [one_mul, norm_coeff_eq, norm_coeff_eq]
    refine Summable.tsum_le_tsum (fun k => ?_) (summable_norm_coeff _) (summable_norm_coeff a)
    change ‖s k * a k‖ ≤ _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hs k)

/-- It has norm at most one. -/
theorem norm_diagonalCoeff_le (s : (Fin 2 → ℤ) → ℂ) (hs : ∀ k, ‖s k‖ ≤ 1) :
    ‖diagonalCoeff s hs‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The operator taking `∂̄v` to `∂v`. -/
def beurlingCoeff : Coeff →L[ℂ] Coeff :=
  diagonalCoeff beurlingSymbol norm_beurlingSymbol_le

/-- It has norm at most one. -/
theorem norm_beurlingCoeff_le : ‖beurlingCoeff‖ ≤ 1 :=
  norm_diagonalCoeff_le _ _

/-- The inverse of the multiplier of `∂̄` has length at most one. -/
theorem norm_inv_antiSymbol_le (k : Fin 2 → ℤ) : ‖(antiSymbol k)⁻¹‖ ≤ 1 := by
  by_cases hk : k = 0
  · simp [antiSymbol, hk]
  · rw [norm_inv]
    exact inv_le_one_of_one_le₀ (symbol_bounds hk).1

/-- The periodic part of the primitive of a series. -/
def primitiveCoeff : Coeff →L[ℂ] Coeff :=
  diagonalCoeff (fun k => (antiSymbol k)⁻¹) norm_inv_antiSymbol_le

/-- The product with a series. -/
def convolve (c : Coeff) : Coeff →L[ℂ] Coeff :=
  ∑' n, c n • shiftCoeff n

/-- The products are absolutely summable. -/
theorem summable_convolve (c : Coeff) : Summable fun n => ‖c n • shiftCoeff n‖ :=
  (summable_norm_coeff c).of_nonneg_of_le (fun n => norm_nonneg _) fun n => by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_shiftCoeff_le n)

/-- A product is bounded by the product of the norms. -/
theorem norm_convolve_le (c : Coeff) : ‖convolve c‖ ≤ ‖c‖ := by
  refine (norm_tsum_le_tsum_norm (summable_convolve c)).trans ?_
  rw [norm_coeff_eq c]
  refine Summable.tsum_le_tsum (fun n => ?_) (summable_convolve c) (summable_norm_coeff c)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_shiftCoeff_le n)

/-- Products are additive in the series. -/
theorem convolve_sub (c d : Coeff) : convolve (c - d) = convolve c - convolve d := by
  rw [convolve, convolve, convolve,
    ← (summable_convolve c).of_norm.tsum_sub (summable_convolve d).of_norm]
  exact tsum_congr fun n => sub_smul (c n) (d n) (shiftCoeff n)

/-- The value of a series at a point. -/
def evalCoeff (z : ℂ) : Coeff →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun a => ∑' k, a k * latticePhase k z
      map_add' := fun a b => by
        rw [← Summable.tsum_add]
        · exact tsum_congr fun k => add_mul _ _ _
        all_goals
          refine Summable.of_norm ?_
          simpa [norm_latticePhase] using summable_norm_coeff _
      map_smul' := fun c a => by
        rw [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
        exact tsum_congr fun k => mul_assoc _ _ _ } 1 fun a => by
    rw [one_mul, norm_coeff_eq]
    refine (norm_tsum_le_tsum_norm ?_).trans_eq ?_
    · simpa [norm_latticePhase] using summable_norm_coeff a
    · simp [norm_latticePhase]

/-- Values are bounded by the norm. -/
theorem norm_evalCoeff_le (z : ℂ) (a : Coeff) : ‖evalCoeff z a‖ ≤ ‖a‖ :=
  ((evalCoeff z).le_opNorm a).trans (mul_le_of_le_one_left (norm_nonneg _)
    (LinearMap.mkContinuous_norm_le _ zero_le_one _))

/-- Values depend continuously on the point. -/
theorem continuous_evalCoeff (a : Coeff) : Continuous fun z => evalCoeff z a :=
  continuous_tsum (fun k => continuous_const.mul
    (continuous_iff_continuousAt.2 fun z => (hasFDerivAt_latticePhase k z).continuousAt))
    (summable_norm_coeff a) fun k z => by simp [norm_latticePhase]

/-- The monomials multiply by adding their indices. -/
theorem latticePhase_add (k n : Fin 2 → ℤ) (z : ℂ) :
    latticePhase (k + n) z = latticePhase k z * latticePhase n z := by
  rw [← mFourier_toTorus, ← mFourier_toTorus, ← mFourier_toTorus, UnitAddTorus.mFourier_add]

/-- A product is the sum of the translates. -/
theorem hasSum_convolve_apply (c a : Coeff) :
    HasSum (fun n => c n • shiftCoeff n a) (convolve c a) := by
  have hs : HasSum (fun n => c n • shiftCoeff n) (convolve c) :=
    (summable_convolve c).of_norm.hasSum
  have h := (ContinuousLinearMap.apply ℂ Coeff a).hasSum hs
  simpa only [ContinuousLinearMap.apply_apply, smul_apply] using h

/-- A translate has the value times the monomial. -/
theorem evalCoeff_shiftCoeff (n : Fin 2 → ℤ) (a : Coeff) (z : ℂ) :
    evalCoeff z (shiftCoeff n a) = latticePhase n z * evalCoeff z a := by
  change ∑' k, a (k - n) * latticePhase k z = _ * ∑' k, a k * latticePhase k z
  rw [← tsum_mul_left, ← (Equiv.addRight n).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [Equiv.coe_addRight, add_sub_cancel_right, latticePhase_add]
  ring

/-- **A product has the product of the values.** -/
theorem evalCoeff_convolve (c a : Coeff) (z : ℂ) :
    evalCoeff z (convolve c a) = evalCoeff z c * evalCoeff z a := by
  have h := (evalCoeff z).hasSum (hasSum_convolve_apply c a)
  simp only [map_smul, evalCoeff_shiftCoeff, smul_eq_mul, ← mul_assoc] at h
  have hc : Summable fun n => c n * latticePhase n z :=
    Summable.of_norm (by simpa [norm_latticePhase] using summable_norm_coeff c)
  exact h.unique (hc.hasSum.mul_right _)

/-- The series one. -/
def oneCoeff : Coeff :=
  lp.single 1 0 1

/-- Its value is one. -/
theorem evalCoeff_oneCoeff (z : ℂ) : evalCoeff z oneCoeff = 1 := by
  change ∑' k, oneCoeff k * latticePhase k z = 1
  rw [tsum_eq_single 0 fun k hk => by simp [oneCoeff, hk]]
  simp [oneCoeff, latticePhase, latticeForm]

/-- It has norm one. -/
theorem norm_oneCoeff : ‖oneCoeff‖ = 1 := by
  simp [oneCoeff, lp.norm_single]

/-- The operator of the equation. -/
def beltramiOp (c : Coeff) : Coeff →L[ℂ] Coeff :=
  (convolve c).comp beurlingCoeff

/-- It is small with the series. -/
theorem norm_beltramiOp_le (c : Coeff) : ‖beltramiOp c‖ ≤ ‖c‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) norm_beurlingCoeff_le).trans (norm_convolve_le c))

/-- The coefficients of `∂̄` of the solution: the fixed point of `a ↦ c * (1 + S a)`. -/
def seriesSolution (c : Coeff) : Coeff :=
  Ring.inverse (1 - beltramiOp c) (convolve c oneCoeff)

/-- The fixed point equation. -/
theorem seriesSolution_eq {c : Coeff} (hc : ‖c‖ < 1) :
    seriesSolution c = convolve c (oneCoeff + beurlingCoeff (seriesSolution c)) := by
  let u := Units.oneSub (beltramiOp c) ((norm_beltramiOp_le c).trans_lt hc)
  have h : (1 - beltramiOp c) (seriesSolution c) = convolve c oneCoeff := by
    rw [seriesSolution, show (1 - beltramiOp c : Coeff →L[ℂ] Coeff) = u from rfl,
      Ring.inverse_unit]
    change ((u : Coeff →L[ℂ] Coeff) * (↑u⁻¹ : Coeff →L[ℂ] Coeff)) _ = _
    rw [u.mul_inv]
    rfl
  rw [sub_apply, one_apply_eq_self, sub_eq_iff_eq_add] at h
  rw [map_add]
  exact h

/-- The solution is small. -/
theorem norm_seriesSolution_le {c : Coeff} (hc : ‖c‖ ≤ 1 / 8) :
    ‖seriesSolution c‖ ≤ 2 * ‖c‖ := by
  have h := ((convolve c).le_opNorm (oneCoeff + beurlingCoeff (seriesSolution c))).trans
    (mul_le_mul (norm_convolve_le c) ((norm_add_le _ _).trans (add_le_add norm_oneCoeff.le
      ((beurlingCoeff.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
        norm_beurlingCoeff_le)))) (norm_nonneg _) (norm_nonneg _))
  rw [← seriesSolution_eq (hc.trans_lt (by norm_num))] at h
  nlinarith [norm_nonneg (seriesSolution c), norm_nonneg c]

/-- **The solution depends continuously on the series.** -/
theorem norm_seriesSolution_sub_le {c d : Coeff} (hc : ‖c‖ ≤ 1 / 8) (hd : ‖d‖ ≤ 1 / 8) :
    ‖seriesSolution c - seriesSolution d‖ ≤ 3 * ‖c - d‖ := by
  set a := seriesSolution c with ha
  set b := seriesSolution d with hb
  have e : a - b = convolve c (beurlingCoeff (a - b)) +
      convolve (c - d) (oneCoeff + beurlingCoeff b) := by
    conv_lhs => rw [ha, hb, seriesSolution_eq (hc.trans_lt (by norm_num)),
      seriesSolution_eq (hd.trans_lt (by norm_num)), ← ha, ← hb]
    simp only [convolve_sub, sub_apply, map_sub, map_add]
    abel
  have h1 : ‖convolve c (beurlingCoeff (a - b))‖ ≤ ‖c‖ * ‖a - b‖ :=
    ((convolve c).le_opNorm _).trans (mul_le_mul (norm_convolve_le c)
      ((beurlingCoeff.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
        norm_beurlingCoeff_le)) (norm_nonneg _) (norm_nonneg _))
  have h2 : ‖convolve (c - d) (oneCoeff + beurlingCoeff b)‖ ≤ ‖c - d‖ * (1 + ‖b‖) :=
    ((convolve (c - d)).le_opNorm _).trans (mul_le_mul (norm_convolve_le _)
      ((norm_add_le _ _).trans (add_le_add norm_oneCoeff.le ((beurlingCoeff.le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) norm_beurlingCoeff_le))))
      (norm_nonneg _) (norm_nonneg _))
  have h3 := (congrArg norm e).trans_le (norm_add_le _ _)
  have := norm_seriesSolution_le hd
  nlinarith [norm_nonneg (a - b), norm_nonneg (c - d), norm_nonneg c]

/-- The terms of the primitive. -/
def primitiveTerm (a : Coeff) (k : Fin 2 → ℤ) (z : ℂ) : ℂ :=
  if k = 0 then a k * conj z else a k / antiSymbol k * latticePhase k z

/-- **The function with `∂̄` the series `a`, near the identity.** -/
def seriesMap (a : Coeff) (z : ℂ) : ℂ :=
  z + ∑' k, primitiveTerm a k z

/-- The derivative of a term. -/
def primitiveDeriv (a : Coeff) (k : Fin 2 → ℤ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (a k * latticePhase k z * beurlingSymbol k) • ContinuousLinearMap.id ℝ ℂ +
    (a k * latticePhase k z) • (conjCLE : ℂ →L[ℝ] ℂ)

/-- The derivatives of the terms. -/
theorem hasFDerivAt_primitiveTerm (a : Coeff) (k : Fin 2 → ℤ) (z : ℂ) :
    HasFDerivAt (primitiveTerm a k) (primitiveDeriv a k z) z := by
  by_cases hk : k = 0
  · have h := ((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt (x := z)).const_mul (a k)
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun w => if_pos hk)
    subst hk
    refine ContinuousLinearMap.ext fun v => ?_
    simp [primitiveDeriv, beurlingSymbol, holSymbol, latticePhase, latticeForm]
  · have h := (hasFDerivAt_latticePhase k z).const_mul (a k / antiSymbol k)
    refine (h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)).congr_of_eventuallyEq
      (Eventually.of_forall fun w => if_neg hk)
    have hne : antiSymbol k ≠ 0 := norm_ne_zero_iff.1 (one_pos.trans_le (symbol_bounds hk).1).ne'
    have hv : (latticeForm k v : ℂ) * (2 * Real.pi * I) =
        holSymbol k * v + antiSymbol k * conj v := by
      conv_rhs => rw [← Complex.re_add_im v]
      simp only [latticeForm, holSymbol, antiSymbol, add_apply, smul_apply, reCLM_apply,
        imCLM_apply, smul_eq_mul, map_add, map_mul, conj_ofReal, conj_I]
      push_cast
      ring
    simp only [primitiveDeriv, beurlingSymbol, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, ofRealCLM_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe,
      conjCLE_apply]
    field_simp
    linear_combination a k * latticePhase k z * hv

/-- The derivatives are bounded by the coefficients. -/
theorem norm_primitiveDeriv_le (a : Coeff) (k : Fin 2 → ℤ) (z : ℂ) :
    ‖primitiveDeriv a k z‖ ≤ 2 * ‖a k‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  simp only [primitiveDeriv, add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    ContinuousLinearEquiv.coe_coe, conjCLE_apply]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_latticePhase, mul_one, RCLike.norm_conj]
  nlinarith [norm_beurlingSymbol_le k, mul_nonneg (norm_nonneg (a k)) (norm_nonneg v)]

/-- The derivative of the map. -/
theorem hasFDerivAt_seriesMap (a : Coeff) (z : ℂ) :
    HasFDerivAt (seriesMap a) ((1 + evalCoeff z (beurlingCoeff a)) • ContinuousLinearMap.id ℝ ℂ +
      evalCoeff z a • (conjCLE : ℂ →L[ℝ] ℂ)) z := by
  have hs : Summable fun k => primitiveTerm a k 0 := by
    refine Summable.of_norm ((summable_norm_coeff a).of_nonneg_of_le (fun k => norm_nonneg _)
      fun k => ?_)
    unfold primitiveTerm
    split_ifs with hk
    · simp
    · rw [norm_mul, norm_div, norm_latticePhase, mul_one]
      exact div_le_self (norm_nonneg _) (symbol_bounds hk).1
  have h := (hasFDerivAt_id (𝕜 := ℝ) z).add (hasFDerivAt_tsum
    ((summable_norm_coeff a).mul_left 2) (hasFDerivAt_primitiveTerm a)
    (norm_primitiveDeriv_le a) hs z)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have hd : Summable fun k => primitiveDeriv a k z :=
    Summable.of_norm (((summable_norm_coeff a).mul_left 2).of_nonneg_of_le
      (fun k => norm_nonneg _) fun k => norm_primitiveDeriv_le a k z)
  have happ : (∑' k, primitiveDeriv a k z) v = ∑' k, primitiveDeriv a k z v :=
    (ContinuousLinearMap.apply ℝ ℂ v).map_tsum hd
  rw [add_apply, happ]
  simp only [ContinuousLinearMap.id_apply, add_apply, smul_apply, smul_eq_mul, add_mul, one_mul,
    add_assoc, ContinuousLinearEquiv.coe_coe, conjCLE_apply, primitiveDeriv]
  congr 1
  have s1 : Summable fun k => a k * latticePhase k z * beurlingSymbol k * v := by
    refine (Summable.of_norm ((summable_norm_coeff a).of_nonneg_of_le (fun k => norm_nonneg _)
      fun k => ?_)).mul_right v
    rw [norm_mul, norm_mul, norm_latticePhase, mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_beurlingSymbol_le k)
  have s2 : Summable fun k => a k * latticePhase k z * conj v := by
    refine (Summable.of_norm ?_).mul_right (conj v)
    simpa [norm_latticePhase] using summable_norm_coeff a
  rw [s1.tsum_add s2, tsum_mul_right, tsum_mul_right]
  refine congrArg₂ (· + ·) (congrArg (· * v) (tsum_congr fun k => ?_)) rfl
  change _ = beurlingSymbol k * a k * _
  ring

/-- The map through the value of the periodic part. -/
theorem seriesMap_eq (a : Coeff) (z : ℂ) :
    seriesMap a z = z + (a 0 * conj z + evalCoeff z (primitiveCoeff a)) := by
  have hs : Summable fun k => primitiveCoeff a k * latticePhase k z :=
    Summable.of_norm (by simpa [norm_latticePhase] using summable_norm_coeff (primitiveCoeff a))
  have h0 : HasSum (fun k : Fin 2 → ℤ => if k = 0 then a 0 * conj z else 0) (a 0 * conj z) :=
    hasSum_ite_eq _ _
  change z + ∑' k, primitiveTerm a k z = _
  congr 1
  refine (HasSum.congr_fun (h0.add hs.hasSum) fun k => ?_).tsum_eq
  change primitiveTerm a k z = (if k = 0 then _ else (0 : ℂ)) + (antiSymbol k)⁻¹ * a k * _
  unfold primitiveTerm
  split_ifs with hk
  · simp [hk, antiSymbol]
  · rw [zero_add, div_eq_inv_mul]

/-- The values are jointly continuous. -/
theorem continuous_evalCoeff_uncurry : Continuous fun w : Coeff × ℂ => evalCoeff w.2 w.1 :=
  continuous_prod_of_continuous_lipschitzWith _ 1 continuous_evalCoeff fun z =>
    LipschitzWith.of_dist_le_mul fun a b => by
      simpa [dist_eq_norm, map_sub] using norm_evalCoeff_le z (a - b)

/-- The map is jointly continuous. -/
theorem continuous_seriesMap_uncurry : Continuous fun w : Coeff × ℂ => seriesMap w.1 w.2 := by
  simp only [seriesMap_eq]
  have h0 : Continuous fun w : Coeff × ℂ => w.1 0 :=
    (continuous_apply 0).comp ((lp.uniformContinuous_coe (p := 1)).continuous.comp continuous_fst)
  exact continuous_snd.add ((h0.mul (continuous_conj.comp continuous_snd)).add
    (continuous_evalCoeff_uncurry.comp
      ((primitiveCoeff.continuous.comp continuous_fst).prodMk continuous_snd)))

/-- Values of continuously varying series at continuously varying points. -/
theorem continuousOn_evalCoeff {Q : Type*} [TopologicalSpace Q] {S : Set Q} {A : Q → Coeff}
    {u : Q → ℂ} (hA : ContinuousOn A S) (hu : ContinuousOn u S) :
    ContinuousOn (fun q => evalCoeff (u q) (A q)) S :=
  Continuous.comp_continuousOn (g := fun v : Coeff × ℂ => evalCoeff v.2 v.1)
    (f := fun q => (A q, u q)) continuous_evalCoeff_uncurry (hA.prodMk hu)

/-- Maps of continuously varying series at continuously varying points. -/
theorem continuousOn_seriesMap {Q : Type*} [TopologicalSpace Q] {S : Set Q} {A : Q → Coeff}
    {u : Q → ℂ} (hA : ContinuousOn A S) (hu : ContinuousOn u S) :
    ContinuousOn (fun q => seriesMap (A q) (u q)) S :=
  Continuous.comp_continuousOn (g := fun v : Coeff × ℂ => seriesMap v.1 v.2)
    (f := fun q => (A q, u q)) continuous_seriesMap_uncurry (hA.prodMk hu)

/-- **The solution of the Beltrami equation.** -/
theorem seriesMap_spec {c : Coeff} (hc : ‖c‖ ≤ 1 / 8) :
    ContDiff ℝ 1 (seriesMap (seriesSolution c)) ∧
      Function.Injective (seriesMap (seriesSolution c)) ∧ ∀ z,
      wirtingerBar (seriesMap (seriesSolution c)) z =
          evalCoeff z c * wirtinger (seriesMap (seriesSolution c)) z ∧
        normSq (wirtingerBar (seriesMap (seriesSolution c)) z) <
          normSq (wirtinger (seriesMap (seriesSolution c)) z) := by
  set a := seriesSolution c with ha
  have hder := hasFDerivAt_seriesMap a
  have hfd : ∀ z, fderiv ℝ (seriesMap a) z = _ := fun z => (hder z).fderiv
  have hna : ‖a‖ ≤ 1 / 4 := (norm_seriesSolution_le hc).trans (by linarith)
  have hb : ∀ z, ‖evalCoeff z (beurlingCoeff a)‖ ≤ 1 / 4 := fun z =>
    (norm_evalCoeff_le z _).trans (((beurlingCoeff.le_opNorm a).trans
      (mul_le_of_le_one_left (norm_nonneg _) norm_beurlingCoeff_le)).trans hna)
  have he : ∀ z, ‖evalCoeff z a‖ ≤ 1 / 4 := fun z => (norm_evalCoeff_le z a).trans hna
  refine ⟨?_, ?_, fun z => ?_⟩
  · refine contDiff_one_iff_fderiv.2 ⟨fun z => (hder z).differentiableAt, ?_⟩
    simp only [funext hfd]
    exact ((continuous_const.add (continuous_evalCoeff _)).smul continuous_const).add
      ((continuous_evalCoeff a).smul continuous_const)
  · intro x y hxy
    have h := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun w => seriesMap a w - w) (C := 1 / 2)
      (fun w _ => ((hder w).sub (hasFDerivAt_id w)).hasFDerivWithinAt) (fun w _ => ?_)
      (mem_univ x) (mem_univ y)
    · simp only [← hxy] at h
      rw [show seriesMap a x - y - (seriesMap a x - x) = -(y - x) by ring, norm_neg] at h
      exact (sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [norm_nonneg (y - x)]))).symm
    · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
      simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        ContinuousLinearEquiv.coe_coe, conjCLE_apply]
      rw [show (1 + evalCoeff w (beurlingCoeff a)) * v + evalCoeff w a * conj v - v =
        evalCoeff w (beurlingCoeff a) * v + evalCoeff w a * conj v by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, RCLike.norm_conj]
      nlinarith [hb w, he w, norm_nonneg v]
  · have hw := eq_wirtinger_of_fderiv_apply (f := seriesMap a) (z := z)
      (a := 1 + evalCoeff z (beurlingCoeff a)) (b := evalCoeff z a) fun v => by
        rw [hfd]; simp
    rw [hw.1, hw.2]
    refine ⟨?_, ?_⟩
    · conv_lhs => rw [ha, seriesSolution_eq (hc.trans_lt (by norm_num)), ← ha]
      rw [evalCoeff_convolve, map_add, evalCoeff_oneCoeff]
    · rw [normSq_eq_norm_sq, normSq_eq_norm_sq]
      refine pow_lt_pow_left₀ ((he z).trans_lt ?_) (norm_nonneg _) two_ne_zero
      have := norm_sub_norm_le (1 : ℂ) (-evalCoeff z (beurlingCoeff a))
      rw [norm_one, norm_neg, sub_neg_eq_add] at this
      linarith [hb z]

end StableMappingClass.Recon
