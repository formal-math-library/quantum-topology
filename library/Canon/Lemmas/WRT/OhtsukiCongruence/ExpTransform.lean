/-
The Gaussian transform of exponentials as formal Gaussian moments.
-/
import Canon.Lemmas.WRT.FormalGauss
import Canon.Lemmas.WRT.OhtsukiCongruence.Laplace
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# The substitution `q = exp ħ` and the Gaussian transform

The substitution `X = exp ħ - 1` carries a series in `q - 1` to one in `ħ` and `(1 + X) ^ r` to
`exp (r ħ)`. Reading `y ^ e` as `exp (e ħ n / 2)`, the transform of a product of combinations of
exponentials, one in each variable, is their formal Gaussian moments.

## Main results

* `OhtsukiLaplace.toHbar_qPow`
* `OhtsukiLaplace.moments_prod_colourExp`
-/

noncomputable section

open Finset LaurentPolynomial FormalGauss

namespace OhtsukiLaplace

/-- The series `exp ħ - 1` has no constant term and so may be substituted. -/
theorem hasSubst_expSubOne : PowerSeries.HasSubst (PowerSeries.exp ℚ - 1) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)

/-- A series in `q - 1` as a series in `ħ`, `q = exp ħ`. -/
def toHbar : PowerSeries ℚ →+* PowerSeries ℚ :=
  (PowerSeries.substAlgHom hasSubst_expSubOne).toRingHom

/-- The change to `ħ` substitutes `exp ħ - 1` for the variable. -/
theorem toHbar_apply (f : PowerSeries ℚ) :
    toHbar f = PowerSeries.subst (PowerSeries.exp ℚ - 1) f :=
  congrFun (PowerSeries.coe_substAlgHom (R := ℚ) hasSubst_expSubOne) f

/-- The coefficient at `ħ ^ d` sees the coefficients up to `d` alone. -/
theorem coeff_toHbar (f : PowerSeries ℚ) (d : ℕ) :
    PowerSeries.coeff d (toHbar f) = ∑ k ∈ range (d + 1),
      PowerSeries.coeff k f * PowerSeries.coeff d ((PowerSeries.exp ℚ - 1) ^ k) := by
  rw [toHbar_apply, PowerSeries.coeff_subst' hasSubst_expSubOne]
  refine (finsum_eq_finsetSum_of_support_subset _ fun k hk => ?_).trans (sum_congr rfl fun k _ =>
    by rw [smul_eq_mul])
  by_contra hkd
  refine right_ne_zero_of_mul (show PowerSeries.coeff k f *
    PowerSeries.coeff d ((PowerSeries.exp ℚ - 1) ^ k) ≠ 0 by simpa using hk) ?_
  exact PowerSeries.X_pow_dvd_iff.1
    (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 (by simp)) k) d (by simpa using hkd)

/-- A multiple of `X ^ k` becomes one of `ħ ^ k`. -/
theorem X_pow_dvd_toHbar {f : PowerSeries ℚ} {k : ℕ} (h : PowerSeries.X ^ k ∣ f) :
    PowerSeries.X ^ k ∣ toHbar f := by
  refine dvd_trans ?_ (map_dvd toHbar h)
  rw [map_pow, toHbar_apply, PowerSeries.subst_X hasSubst_expSubOne]
  exact pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 (by simp)) k

/-- The series `(1 + X) ^ r` becomes `exp (r ħ)`. -/
theorem toHbar_qPow (r : ℚ) : toHbar (qPow r) = PowerSeries.rescale r (PowerSeries.exp ℚ) := by
  ext d
  set P : Polynomial ℚ := ∑ k ∈ range (d + 1),
    Polynomial.C ((k.factorial : ℚ)⁻¹ * PowerSeries.coeff d ((PowerSeries.exp ℚ - 1) ^ k)) *
      descPochhammer ℚ k with hP
  have hval : ∀ t : ℚ, PowerSeries.coeff d (toHbar (qPow t)) = P.eval t := fun t => by
    rw [coeff_toHbar, hP, Polynomial.eval_finsetSum]
    refine sum_congr rfl fun k _ => ?_
    rw [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one, Ring.choose_eq_smul, smul_eq_mul,
      Polynomial.eval_mul, Polynomial.eval_C, ← descPochhammer_map (Int.castRingHom ℚ) k,
      Polynomial.eval_map, ← Polynomial.aeval_eq_smeval, Polynomial.aeval_def, algebraMap_int_eq]
    ring
  have hnat : ∀ n : ℕ,
      P.eval (n : ℚ) = (Polynomial.C ((d.factorial : ℚ)⁻¹) * Polynomial.X ^ d).eval (n : ℚ) :=
    fun n => by
    rw [← hval, qPow, PowerSeries.binomialSeries_nat, map_pow, map_add, map_one, toHbar_apply,
      PowerSeries.subst_X hasSubst_expSubOne, add_sub_cancel, PowerSeries.exp_pow_eq_rescale_exp,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Algebra.algebraMap_self, RingHom.id_apply]
    ring
  rw [hval, Polynomial.eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective
    Nat.cast_injective).mono (Set.range_subset_iff.2 hnat)), PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Algebra.algebraMap_self, RingHom.id_apply]
  ring

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The exponential `exp (ħ n_i / 2)`, a unit. -/
def colourUnit (i : σ) : (PowerSeries (MvPolynomial σ ℚ))ˣ where
  val := expLinear (Pi.single i (1 / 2))
  inv := expLinear (Pi.single i (-(1 / 2)))
  val_inv := by rw [← expLinear_add, ← Pi.single_add, add_neg_cancel, Pi.single_zero, expLinear_zero]
  inv_val := by rw [← expLinear_add, ← Pi.single_add, neg_add_cancel, Pi.single_zero, expLinear_zero]

/-- The powers of the colour unit are exponentials of multiples of half the colour. -/
theorem colourUnit_zpow (i : σ) (n : ℤ) :
    ((colourUnit i ^ n : (PowerSeries (MvPolynomial σ ℚ))ˣ) : PowerSeries (MvPolynomial σ ℚ)) =
      expLinear (Pi.single i ((n : ℚ) / 2)) := by
  induction n using Int.induction_on with
  | zero => simp [expLinear_zero]
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih, colourUnit, ← expLinear_add, ← Pi.single_add]
    push_cast
    ring_nf
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih, colourUnit, Units.inv_mk, ← expLinear_add,
      ← Pi.single_add]
    push_cast
    ring_nf

/-- A combination of exponentials in one colour: the coefficients at `q = exp ħ`, and `y` the
exponential `exp (ħ n_i / 2)`. -/
def colourExp (i : σ) :
    LaurentPolynomial (PowerSeries ℚ) →+* PowerSeries (MvPolynomial σ ℚ) :=
  LaurentPolynomial.eval₂ ((PowerSeries.map MvPolynomial.C).comp toHbar) (colourUnit i)

/-- On `s T ^ e` the colour exponential gives `s` in `ħ` times `exp (e ħ n_i / 2)`. -/
theorem colourExp_C_mul_T (i : σ) (s : PowerSeries ℚ) (e : ℤ) :
    colourExp i (C s * T e) =
      PowerSeries.map MvPolynomial.C (toHbar s) * expLinear (Pi.single i ((e : ℚ) / 2)) := by
  rw [colourExp, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, colourUnit_zpow]
  rfl

/-- Values of the colour exponential are of exponential type. -/
theorem isExpType_colourExp (i : σ) (a : LaurentPolynomial (PowerSeries ℚ)) :
    IsExpType (colourExp i a) := by
  induction a using LaurentPolynomial.induction_on' with
  | add a b ha hb => rw [map_add]; exact ha.add hb
  | C_mul_T e s =>
    rw [colourExp_C_mul_T]
    exact (isExpType_map_C _).mul (isExpType_expLinear _)

/-- The moments of a product of combinations of exponentials, one in each colour of `s`, times an
exponential in the other colours, are the product of the transforms. -/
theorem moments_expLinear_mul_prod (c : σ → ℚ) (a : σ → LaurentPolynomial (PowerSeries ℚ))
    (s : Finset σ) (b : σ → ℚ) (hb : ∀ i ∈ s, b i = 0) :
    moments c (expLinear b * ∏ i ∈ s, colourExp i (a i)) =
      PowerSeries.rescale (∑ i, c i * b i ^ 2 / 2) (PowerSeries.exp ℚ) *
        ∏ i ∈ s, toHbar (substExp (fun e => qPow (c i * (e : ℚ) ^ 2 / 8)) (a i)) := by
  induction s using Finset.induction_on generalizing b with
  | empty => simp [moments_expLinear]; congr!
  | insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj]
    have hsum : ∀ b : σ → ℚ, IsExpType (expLinear b * ∏ i ∈ s, colourExp i (a i)) := fun b =>
      (isExpType_expLinear b).mul (IsExpType.prod fun i _ => isExpType_colourExp i _)
    induction a j using LaurentPolynomial.induction_on' with
    | add u v hu hv =>
      rw [map_add, add_mul, mul_add, moments_add, hu, hv]
      · simp only [map_add]; ring
      · exact ((isExpType_expLinear b).mul ((isExpType_colourExp j u).mul
          (IsExpType.prod fun i _ => isExpType_colourExp i _))).isSummable
      · exact ((isExpType_expLinear b).mul ((isExpType_colourExp j v).mul
          (IsExpType.prod fun i _ => isExpType_colourExp i _))).isSummable
    | C_mul_T e r =>
      rw [colourExp_C_mul_T, show expLinear b *
          (PowerSeries.map MvPolynomial.C (toHbar r) * expLinear (Pi.single j ((e : ℚ) / 2)) *
            ∏ i ∈ s, colourExp i (a i)) =
          PowerSeries.map MvPolynomial.C (toHbar r) * (expLinear (b + Pi.single j ((e : ℚ) / 2)) *
            ∏ i ∈ s, colourExp i (a i)) by rw [expLinear_add]; ring,
        moments_map_C_mul (hsum _).isSummable, ih _ fun i hi => by
          rw [Pi.add_apply, hb i (mem_insert_of_mem hi),
            Pi.single_eq_of_ne (ne_of_mem_of_not_mem hi hj), add_zero],
        substExp_C_mul_T, map_mul, toHbar_qPow]
      have hsq : ∑ i, c i * (b + Pi.single j ((e : ℚ) / 2) : σ → ℚ) i ^ 2 / 2 =
          ∑ i, c i * b i ^ 2 / 2 + c j * (e : ℚ) ^ 2 / 8 := by
        rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j),
          sum_congr rfl fun i hi => show c i * (b + Pi.single j ((e : ℚ) / 2) : σ → ℚ) i ^ 2 / 2 =
            c i * b i ^ 2 / 2 by simp [Pi.single_eq_of_ne (mem_erase.1 hi).1],
          Pi.add_apply, Pi.single_eq_same, hb j (mem_insert_self j s)]
        ring
      rw [hsq, ← PowerSeries.exp_mul_exp_eq_exp_add]
      ring

/-- The moments of a product of combinations of exponentials, one in each colour, with the
variances `-2 / f_i`, are the product of the transforms for the framings `f_i`. -/
theorem moments_prod_colourExp (f : σ → ℚ) (a : σ → LaurentPolynomial (PowerSeries ℚ)) :
    moments (fun i => -2 / f i) (∏ i, colourExp i (a i)) = ∏ i, toHbar (laplace (f i) (a i)) := by
  have h := moments_expLinear_mul_prod (fun i => -2 / f i) a univ 0 fun _ _ => rfl
  rw [expLinear_zero, one_mul] at h
  rw [h]
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_div, sum_const_zero, PowerSeries.rescale_zero, RingHom.comp_apply,
    PowerSeries.constantCoeff_exp, map_one, one_mul, laplace]
  refine prod_congr rfl fun i _ => congrArg toHbar (congrArg (fun g => substExp g (a i)) ?_)
  funext e
  congr 1
  ring

/-- A factor `y q ^ α - y⁻¹ q ^ (-α)` vanishes at `ħ = 0`. -/
theorem constantCoeff_colourExp_factor (i : σ) (α : ℚ) :
    PowerSeries.constantCoeff
      (colourExp i (C (qPow α) * T 1 - C (qPow (-α)) * T (-1))) = 0 := by
  rw [map_sub, colourExp_C_mul_T, colourExp_C_mul_T, toHbar_qPow, toHbar_qPow]
  have h : ∀ b : σ → ℚ, PowerSeries.constantCoeff (expLinear b) = 1 := fun b => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, expLinear, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp]
    simp
  have h' : ∀ t : ℚ, PowerSeries.constantCoeff (PowerSeries.map (MvPolynomial.C (σ := σ))
      (PowerSeries.rescale t (PowerSeries.exp ℚ))) = 1 := fun t => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    simp
  rw [map_sub, map_mul, map_mul, h, h, h', h', mul_one, sub_self]

end OhtsukiLaplace

end
