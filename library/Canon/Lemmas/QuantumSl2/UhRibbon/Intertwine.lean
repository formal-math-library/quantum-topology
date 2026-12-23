/-
The universal R-matrix of `U_h(sl₂)` intertwines the coproduct with the opposite coproduct.
-/
import Canon.Lemmas.QuantumSl2.HopfStructureExistence
import Canon.Lemmas.QuantumSl2.RMatrixInverse

/-!
# The universal `R`-matrix intertwines the two coproducts

In the completed tensor powers of `U_h(sl₂)`, for two different factors `i` and `j`, the element
`R = rMatrix i j` satisfies `Δ'(x) R = R Δ(x)` for the three generators `x`, where `Δ` puts the
factor `i` first and `Δ'` the factor `j`.  We also show that `R` is fixed by the antipode taken in
both factors.

## Main results

* `QuantumSl2.UhRibbon.rMatrix_eq`: `R` as the product of the Cartan exponential and the sum `Θ`.
* `QuantumSl2.UhRibbon.rMatrix_intertwine_E`, `QuantumSl2.UhRibbon.rMatrix_intertwine_F`,
  `QuantumSl2.UhRibbon.commute_rMatrix_H`: the intertwining for the generators.
-/

noncomputable section

open PowerSeries

namespace QuantumSl2.UhRibbon

open CartanSeries StructureMaps

variable {n : ℕ}

/-- A product with a negative on the left, in the form of the instances of the quotient. -/
theorem neg_mul_t (x y : TensorPower n) : -x * y = -(x * y) := neg_mul x y

/-- A product with a negative on the right, in the form of the instances of the quotient. -/
theorem mul_neg_t (x y : TensorPower n) : x * -y = -(x * y) := mul_neg x y

/-- The product of two negatives, in the form of the instances of the quotient. -/
theorem neg_mul_neg_t (x y : TensorPower n) : -x * -y = x * y := neg_mul_neg x y

/-! ### Exponentials in a complete algebra -/

section Complete

variable {B : Type*} [Ring B] [Algebra ℚ⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : ℚ⟦X⟧)}) B]

/-- `exp (s h c)` for a rational number `c` is the scalar series `exp (s c h)`. -/
theorem expElt_const (s c : ℚ) :
    expElt s (algebraMap ℚ⟦X⟧ B (C c)) = algebraMap ℚ⟦X⟧ B (rescale (s * c) (exp ℚ)) := by
  have e : rescale (s * c) (exp ℚ) =
      Hadic.hsum (X : ℚ⟦X⟧) fun k => (C ((s * c) ^ k / k.factorial) : ℚ⟦X⟧) := by
    rw [Hadic.hsum_C]
    ext k
    rw [coeff_rescale, coeff_exp, coeff_mk]
    simp [div_eq_mul_inv]
  rw [e, ← Algebra.linearMap_apply, ← Algebra.linearMap_apply, Hadic.map_hsum, expElt]
  refine Hadic.hsum_congr _ fun k => ?_
  rw [Algebra.linearMap_apply, Algebra.linearMap_apply, ← map_pow, ← map_pow, Algebra.smul_def,
    ← map_mul, ← map_mul, mul_pow, div_mul_eq_mul_div]

/-- `exp (-s h a)` is `exp (s h (-a))`. -/
theorem expElt_neg (s : ℚ) (a : B) : expElt s (-a) = expElt (-s) a :=
  Hadic.hsum_congr _ fun k => by
    rcases Nat.even_or_odd k with hk | hk
    · rw [hk.neg_pow, hk.neg_pow]
    · rw [hk.neg_pow, hk.neg_pow, neg_div, map_neg, smul_neg, neg_smul]

/-- `exp (s h a)` and `exp (-s h a)` are inverse. -/
theorem expElt_mul_neg (s : ℚ) (a : B) : expElt s a * expElt (-s) a = 1 := by
  rw [expElt_mul_expElt, add_neg_cancel, expElt_zero]

/-- `h ((exp (h a / 2) - exp (-h a / 2)) / h) = exp (h a / 2) - exp (-h a / 2)`. -/
theorem X_smul_sinhQuot (a : B) :
    (X : ℚ⟦X⟧) • sinhQuot a = expElt (1 / 2) a - expElt (-1 / 2) a := by
  rw [expElt, expElt, sub_eq_add_neg, ← one_smul ℚ⟦X⟧ (Hadic.hsum (X : ℚ⟦X⟧) _)]
  rw [← neg_one_smul ℚ⟦X⟧ (Hadic.hsum (X : ℚ⟦X⟧) _), ← Hadic.hsum_smul, ← Hadic.hsum_smul,
    ← Hadic.hsum_add, Hadic.hsum_succ (X : ℚ⟦X⟧) _]
  simp only [one_smul, neg_one_smul, pow_zero, Nat.factorial_zero, add_neg_cancel, zero_add,
    sinhQuot]
  congr 1
  refine Hadic.hsum_congr _ fun k => ?_
  rw [← sub_eq_add_neg, ← sub_smul, ← map_sub, ← sub_div]

end Complete

/-! ### Scalars -/

/-- `v = exp (h / 2)` in `ℚ⟦h⟧`. -/
theorem vUnit_pow (m : ℕ) : (vUnit : ℚ⟦X⟧) ^ m = rescale ((m : ℚ) / 2) (exp ℚ) := by
  show rescale (1 / 2 : ℚ) (exp ℚ) ^ m = _
  rw [← map_pow, exp_pow_eq_rescale_exp, rescale_rescale]
  ring_nf

/-- `(v - v⁻¹)` times the scalar of the Cartan quotient is `h`. -/
theorem vDiff_mul_cartanScale : vDiff * cartanScale = X := by
  have h : vDiff = X * mk fun k => coeff (k + 1) vDiff := by
    ext k
    rcases k with _ | k
    · simp [vDiff]
    · rw [coeff_succ_X_mul, coeff_mk]
  rw [cartanScale]
  nth_rewrite 1 [h]
  rw [mul_assoc, PowerSeries.mul_inv_cancel _ (by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; norm_num [vDiff]), mul_one]

/-- The balanced integer `[m + 1]` as a series has constant coefficient `m + 1`, so it is a
unit. -/
theorem isUnit_balancedInt_succ (m : ℕ) : IsUnit (balancedInt vUnit ((m : ℤ) + 1)) := by
  have h := balancedFactorial_mul_inv (m + 1)
  rw [show balancedFactorial vUnit (m + 1) =
      balancedFactorial vUnit m * balancedInt vUnit ((m : ℤ) + 1) by
    simp [balancedFactorial, Finset.prod_range_succ]] at h
  refine IsUnit.of_mul_eq_one (balancedFactorial vUnit m * (balancedFactorial vUnit (m + 1))⁻¹) ?_
  rw [show balancedFactorial vUnit (m + 1) =
    balancedFactorial vUnit m * balancedInt vUnit ((m : ℤ) + 1) by
    simp [balancedFactorial, Finset.prod_range_succ]]
  linear_combination h

/-! ### Commutation of the Cartan exponentials with the generators -/

/-- `exp (s h H_i) E_i = exp (2 s h) E_i exp (s h H_i)`. -/
theorem expH_mul_E (i : Fin n) (s : ℚ) :
    expElt s (gen i .H : TensorPower n) * gen i .E =
      rescale (s * 2) (exp ℚ) • (gen i .E * expElt s (gen i .H)) := by
  have h : SemiconjBy (gen i .E : TensorPower n)
      (gen i .H + algebraMap ℚ⟦X⟧ _ (C (2 : ℚ))) (gen i .H) := by
    rw [SemiconjBy, map_ofNat, map_ofNat, mul_add, gen_H_mul_gen_E, mul_two, two_mul]
  rw [← (semiconjBy_expElt h s).eq, expElt_add s (Algebra.commute_algebraMap_right _ _),
    expElt_const, ← mul_assoc, ← Algebra.commutes, ← Algebra.smul_def]

/-- `exp (s h H_i) F_i = exp (-2 s h) F_i exp (s h H_i)`. -/
theorem expH_mul_F (i : Fin n) (s : ℚ) :
    expElt s (gen i .H : TensorPower n) * gen i .F =
      rescale (s * -2) (exp ℚ) • (gen i .F * expElt s (gen i .H)) := by
  have h : SemiconjBy (gen i .F : TensorPower n)
      (gen i .H + algebraMap ℚ⟦X⟧ _ (C (-2 : ℚ))) (gen i .H) := by
    rw [SemiconjBy, mul_add, gen_H_mul_gen_F, ← Algebra.commutes, ← Algebra.smul_def,
      sub_eq_add_neg,
      add_right_inj, eq_neg_iff_add_eq_zero,
      show (2 : TensorPower n) * gen i .F = (C 2 : ℚ⟦X⟧) • gen i .F by
        rw [map_ofNat, ofNat_smul_eq_nsmul, two_nsmul, two_mul],
      ← add_smul, ← map_add, neg_add_cancel, map_zero, zero_smul]
  rw [← (semiconjBy_expElt h s).eq, expElt_add s (Algebra.commute_algebraMap_right _ _),
    expElt_const, ← mul_assoc, ← Algebra.commutes, ← Algebra.smul_def]

/-- `exp (s h H_i)` commutes with the generators of another factor. -/
theorem commute_expH {i j : Fin n} (hij : i ≠ j) (s : ℚ) (g : Generator) :
    Commute (expElt s (gen i .H : TensorPower n)) (gen j g) :=
  (commute_expElt (commute_gen hij.symm g .H) s).symm

/-- Conjugation by `exp (s h H_i H_j)` multiplies `E_i` by `exp (2 s h H_j)`. -/
theorem expHH_mul_E {i j : Fin n} (hij : i ≠ j) (s : ℚ) :
    expElt s (gen i .H * gen j .H : TensorPower n) * gen i .E =
      gen i .E * expElt s (gen i .H * gen j .H) * expElt (2 * s) (gen j .H) := by
  have c : Commute (gen i .H : TensorPower n) (gen j .H) := commute_gen_H i j
  have h : SemiconjBy (gen i .E : TensorPower n)
      (gen i .H * gen j .H + 2 * gen j .H) (gen i .H * gen j .H) := by
    rw [SemiconjBy, mul_assoc, ← (commute_gen hij .E .H).eq, ← mul_assoc (gen i .H),
      gen_H_mul_gen_E, mul_add, add_mul, ← mul_assoc, ← mul_assoc, (Commute.ofNat_right _ 2).eq]
  have e : expElt s (2 * gen j .H : TensorPower n) = expElt (2 * s) (gen j .H) := by
    rw [two_mul, expElt_add s (Commute.refl _), expElt_mul_expElt, two_mul]
  rw [← (semiconjBy_expElt h s).eq, expElt_add s
    ((Commute.ofNat_right _ 2).mul_right (c.mul_left (Commute.refl _))), e, mul_assoc]

/-! ### The `R`-matrix as a product of sums -/

/-- The class of `cartanWord` is the exponential of `H_i H_j`. -/
theorem mk_cartanWord (i j : Fin n) (s : ℚ) :
    TensorPower.mk n (cartanWord i j s) = expElt s (gen i .H * gen j .H) := by
  rw [mk_eq_evalSeries, cartanWord, TensorPower.evalSeries, Hadic.seriesEval_mk, expElt]
  refine Hadic.hsum_congr _ fun k => ?_
  rw [Algebra.smul_def, map_mul, map_pow, TensorPower.wordHom_algebraMap, map_mul,
    TensorPower.wordHom_ι, TensorPower.wordHom_ι, ← Algebra.smul_def]

/-- The reduced coefficient `c m / h ^ m` of `Θ`. -/
def thetaReduced (m : ℕ) : ℚ⟦X⟧ :=
  (X_pow_dvd_thetaCoeff m).choose

/-- `h ^ m` times the reduced coefficient is the coefficient of `Θ`. -/
theorem X_pow_mul_thetaReduced (m : ℕ) : X ^ m * thetaReduced m = thetaCoeff m :=
  (X_pow_dvd_thetaCoeff m).choose_spec.symm

/-- The sum `Θ = ∑ c m F_i ^ m E_j ^ m`. -/
def theta (i j : Fin n) : TensorPower n :=
  Hadic.hsum (X : ℚ⟦X⟧) fun m => thetaReduced m • (gen i .F ^ m * gen j .E ^ m)

/-- The class of the series `Θ` is the sum `Θ`. -/
theorem mk_thetaWord (i j : Fin n) :
    TensorPower.mk n (thetaWord thetaCoeff i j) = theta i j := by
  rw [mk_eq_evalSeries, TensorPower.evalSeries, thetaWord, Hadic.seriesEval_mk]
  symm
  refine Hadic.hsum_eq _ _ fun N => ?_
  obtain ⟨y, hy⟩ := Hadic.hsum_spec (X : ℚ⟦X⟧) (fun k => TensorPower.wordHom
    (fun x : Fin n × Generator => (gen x.1 x.2 : TensorPower n))
    (∑ m ∈ Finset.range (k + 1), coeff k (thetaCoeff m) •
      (FreeAlgebra.ι ℚ (i, Generator.F) ^ m * FreeAlgebra.ι ℚ (j, Generator.E) ^ m))) N
  have key : ∀ m, ∃ z : ℚ⟦X⟧, thetaCoeff m -
      ∑ k ∈ Finset.range N, X ^ k * C (coeff k (thetaCoeff m)) = X ^ N * z :=
    fun m => Hadic.exists_sub_trunc_eq _ N
  choose z hz using key
  refine ⟨y - ∑ m ∈ Finset.range N, z m • (gen i .F ^ m * gen j .E ^ m), ?_⟩
  have hw : ∀ k ∈ Finset.range N, TensorPower.wordHom
      (fun x : Fin n × Generator => (gen x.1 x.2 : TensorPower n))
      (∑ m ∈ Finset.range (k + 1), coeff k (thetaCoeff m) •
        (FreeAlgebra.ι ℚ (i, Generator.F) ^ m * FreeAlgebra.ι ℚ (j, Generator.E) ^ m)) =
      ∑ m ∈ Finset.range N,
        (C (coeff k (thetaCoeff m)) : ℚ⟦X⟧) • (gen i .F ^ m * gen j .E ^ m) := fun k hk => by
    rw [map_sum, ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt
      (Finset.mem_range.1 hk))) (f := fun m => (C (coeff k (thetaCoeff m)) : ℚ⟦X⟧) •
        (gen i .F ^ m * gen j .E ^ m : TensorPower n)) fun m _ hm => ?_]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [Algebra.smul_def, map_mul, TensorPower.wordHom_algebraMap, map_mul, map_pow, map_pow,
        TensorPower.wordHom_ι, TensorPower.wordHom_ι, ← Algebra.smul_def]
    · rw [Finset.mem_range, not_lt] at hm
      rw [X_pow_dvd_iff.1 (X_pow_dvd_thetaCoeff m) k (by omega), map_zero, zero_smul]
  rw [Finset.sum_congr rfl fun k hk => congrArg ((X : ℚ⟦X⟧) ^ k • ·) (hw k hk)] at hy
  simp only [Finset.smul_sum, smul_smul] at hy
  rw [Finset.sum_comm] at hy
  rw [smul_sub, ← hy, Finset.smul_sum, sub_sub, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun m _ => ?_)
  rw [smul_smul, smul_smul, ← hz, X_pow_mul_thetaReduced, ← Finset.sum_smul, ← add_smul,
    add_sub_cancel]

/-- `R_{ij} = exp (h H_i H_j / 4) Θ_{ij}`. -/
theorem rMatrix_eq (i j : Fin n) :
    rMatrix i j = expElt (1 / 4) (gen i .H * gen j .H) * theta i j := by
  rw [rMatrix, ← TensorPower.mk_apply, rMatrixWord, map_mul, mk_cartanWord, mk_thetaWord]

/-! ### `E` past the powers of `F` -/



/-- `(v - v⁻¹) [m + 1] = v ^ (m + 1) - v ^ (-m - 1)`. -/
theorem vDiff_mul_balancedInt (m : ℕ) :
    vDiff * balancedInt vUnit ((m : ℤ) + 1) = (vUnit : ℚ⟦X⟧) ^ (m + 1) - (↑vUnit⁻¹ : ℚ⟦X⟧) ^ (m +
      1) := by
  rw [vDiff_eq_sub, ← geom_sum₂_mul, mul_comm]
  congr 1
  rw [balancedInt, Int.sign_eq_one_of_pos (by omega), Int.cast_one, one_mul,
    show ((m : ℤ) + 1).natAbs = m + 1 by omega]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
    ← zpow_natCast, inv_zpow, ← zpow_neg, ← zpow_add]
  congr 2
  omega

/-- `v - v⁻¹` is not zero. -/
theorem vDiff_ne_zero : vDiff ≠ 0 := fun h =>
  PowerSeries.X_ne_zero (by rw [← vDiff_mul_cartanScale, h, zero_mul])

/-- `K_i F_i = v⁻² F_i K_i`. -/
theorem K_mul_F (i : Fin n) : K i * gen i .F = (↑vUnit⁻¹ : ℚ⟦X⟧) ^ 2 • (gen i .F * K i :
  TensorPower n) := by
  rw [K_eq_expElt, expH_mul_F]
  congr 1
  show _ = rescale (-1 / 2 : ℚ) (exp ℚ) ^ 2
  rw [← map_pow, exp_pow_eq_rescale_exp, rescale_rescale]
  norm_num

/-- `K_i⁻¹ F_i = v² F_i K_i⁻¹`. -/
theorem Kinv_mul_F (i : Fin n) :
    Kinv i * gen i .F = (vUnit : ℚ⟦X⟧) ^ 2 • (gen i .F * Kinv i : TensorPower n) := by
  rw [Kinv_eq_expElt, expH_mul_F, vUnit_pow]
  norm_num

/-- `(v - v⁻¹)(E_i F_i - F_i E_i) = K_i - K_i⁻¹`. -/
theorem vDiff_smul_E_mul_F (i : Fin n) :
    vDiff • (gen i .E * gen i .F - gen i .F * gen i .E : TensorPower n) = K i - Kinv i := by
  rw [gen_E_mul_gen_F, add_sub_cancel_left, smul_smul, vDiff_mul_cartanScale, X_smul_sinhQuot,
    K_eq_expElt, Kinv_eq_expElt]

/-- `(v - v⁻¹) (E F ^ (m + 1) - F ^ (m + 1) E) = [m + 1] F ^ m (v ^ (-m) K - v ^ m K⁻¹)`. -/
theorem vDiff_smul_E_mul_F_pow (i : Fin n) (m : ℕ) :
    vDiff • (gen i .E * gen i .F ^ (m + 1) - gen i .F ^ (m + 1) * gen i .E : TensorPower n) =
      balancedInt vUnit ((m : ℤ) + 1) •
        (gen i .F ^ m * ((↑vUnit⁻¹ : ℚ⟦X⟧) ^ m • K i - (vUnit : ℚ⟦X⟧) ^ m • Kinv i)) := by
  induction m with
  | zero =>
    have h1 : balancedInt vUnit (((0 : ℕ) : ℤ) + 1) = (1 : ℚ⟦X⟧) := by simp [balancedInt]
    rw [h1, pow_one, vDiff_smul_E_mul_F]
    simp
  | succ m ih =>
    have hsplit : gen i .E * gen i .F ^ (m + 1 + 1) - gen i .F ^ (m + 1 + 1) * gen i .E =
        (gen i .E * gen i .F ^ (m + 1) - gen i .F ^ (m + 1) * gen i .E) * gen i .F +
          gen i .F ^ (m + 1) * (gen i .E * gen i .F - gen i .F * gen i .E : TensorPower n) := by
      rw [pow_succ _ (m + 1), sub_mul, mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc]
      abel
    have hab : (vUnit : ℚ⟦X⟧) * (↑vUnit⁻¹ : ℚ⟦X⟧) = 1 := Units.mul_inv vUnit
    have hm := vDiff_mul_balancedInt m
    have hm' := vDiff_mul_balancedInt (m + 1)
    have e1 : balancedInt vUnit ((m : ℤ) + 1) * ((↑vUnit⁻¹ : ℚ⟦X⟧) ^ m * (↑vUnit⁻¹ : ℚ⟦X⟧) ^ 2) +
      1 =
        balancedInt vUnit (((m + 1 : ℕ) : ℤ) + 1) * (↑vUnit⁻¹ : ℚ⟦X⟧) ^ (m + 1) := by
      refine mul_left_cancel₀ vDiff_ne_zero ?_
      have hp : (vUnit : ℚ⟦X⟧) ^ (m + 1) * (↑vUnit⁻¹ : ℚ⟦X⟧) ^ (m + 1) = 1 := by rw [← mul_pow,
        hab, one_pow]
      linear_combination ((↑vUnit⁻¹ : ℚ⟦X⟧) ^ m * (↑vUnit⁻¹ : ℚ⟦X⟧) ^ 2) * hm - (↑vUnit⁻¹ : ℚ⟦X⟧)
        ^ (m + 1) * hm' + vDiff_eq_sub + ((↑vUnit⁻¹ : ℚ⟦X⟧) - (vUnit : ℚ⟦X⟧)) * hp
    have e2 : balancedInt vUnit ((m : ℤ) + 1) * ((vUnit : ℚ⟦X⟧) ^ m * (vUnit : ℚ⟦X⟧) ^ 2) + 1 =
        balancedInt vUnit (((m + 1 : ℕ) : ℤ) + 1) * (vUnit : ℚ⟦X⟧) ^ (m + 1) := by
      refine mul_left_cancel₀ vDiff_ne_zero ?_
      have hp : (vUnit : ℚ⟦X⟧) ^ (m + 1) * (↑vUnit⁻¹ : ℚ⟦X⟧) ^ (m + 1) = 1 := by rw [← mul_pow,
        hab, one_pow]
      linear_combination ((vUnit : ℚ⟦X⟧) ^ m * (vUnit : ℚ⟦X⟧) ^ 2) * hm - (vUnit : ℚ⟦X⟧) ^ (m +
        1) * hm' + vDiff_eq_sub + ((↑vUnit⁻¹ : ℚ⟦X⟧) - (vUnit : ℚ⟦X⟧)) * hp
    rw [hsplit, smul_add, ← smul_mul_assoc, ih, ← mul_smul_comm vDiff, vDiff_smul_E_mul_F,
      smul_mul_assoc, mul_assoc, sub_mul, smul_mul_assoc, smul_mul_assoc, K_mul_F, Kinv_mul_F]
    simp only [smul_sub, mul_sub, smul_smul, mul_smul_comm, ← mul_assoc, ← pow_succ]
    rw [← e1, ← e2, add_smul, add_smul, one_smul, one_smul]
    simp only [mul_assoc]
    abel

/-- The reduced coefficients satisfy `(h c' (m + 1)) [m + 1] = v ^ m (v - v⁻¹) c' m`. -/
theorem thetaReduced_succ (m : ℕ) :
    X * thetaReduced (m + 1) * balancedInt vUnit ((m : ℤ) + 1) =
      (vUnit : ℚ⟦X⟧) ^ m * vDiff * thetaReduced m := by
  refine mul_left_cancel₀ (pow_ne_zero m (X_ne_zero (R := ℚ))) ?_
  have h := thetaCoeff_succ m
  rw [← X_pow_mul_thetaReduced, ← X_pow_mul_thetaReduced m] at h
  linear_combination h

/-- The step of the telescope: if `d [m + 1] = v ^ m (v - v⁻¹) c` then
`d (E F ^ (m + 1) - F ^ (m + 1) E) = c (F ^ m K - K⁻¹ F ^ m)`. -/
theorem smul_E_mul_F_pow (i : Fin n) (m : ℕ) {c d : ℚ⟦X⟧}
    (hd : d * balancedInt vUnit ((m : ℤ) + 1) = (vUnit : ℚ⟦X⟧) ^ m * vDiff * c) :
    d • (gen i .E * gen i .F ^ (m + 1) - gen i .F ^ (m + 1) * gen i .E : TensorPower n) =
      c • (gen i .F ^ m * K i - Kinv i * gen i .F ^ m) := by
  obtain ⟨u, hu⟩ := isUnit_balancedInt_succ m
  have hc : d = (↑u⁻¹ * ((vUnit : ℚ⟦X⟧) ^ m * c)) * vDiff := by
    rw [← mul_one d, ← u.mul_inv, ← mul_assoc, hu, hd]
    ring
  have hK : ∀ k, (Kinv i : TensorPower n) * gen i .F ^ k =
      ((vUnit : ℚ⟦X⟧) ^ 2) ^ k • (gen i .F ^ k * Kinv i) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, Kinv_mul_F, mul_smul_comm,
        smul_smul, ← mul_assoc, ← pow_succ]
  have hab : (vUnit : ℚ⟦X⟧) ^ m * (↑vUnit⁻¹ : ℚ⟦X⟧) ^ m = 1 := by rw [← mul_pow, Units.mul_inv,
    one_pow]
  rw [hc, mul_smul, vDiff_smul_E_mul_F_pow, smul_smul, ← hu, hK, mul_comm (↑u⁻¹ : ℚ⟦X⟧), mul_assoc,
    Units.inv_mul, mul_one, mul_comm ((vUnit : ℚ⟦X⟧) ^ m), mul_smul, ← mul_smul_comm]
  simp only [smul_sub, smul_smul, hab, one_smul, mul_sub, mul_smul_comm]
  congr 3
  ring

/-! ### The intertwining for `E` -/

/-- The terms of `Θ` are powers of `F_i E_j`. -/
theorem theta_eq {i j : Fin n} (hij : i ≠ j) : theta i j =
    Hadic.hsum (X : ℚ⟦X⟧) fun m =>
      thetaReduced m • (gen i .F * gen j .E : TensorPower n) ^ m :=
  Hadic.hsum_congr _ fun m => by rw [(commute_gen hij .F .E).mul_pow]

/-- `(K_i⁻¹ E_j + E_i) Θ = Θ (E_i + K_i E_j)`. -/
theorem theta_intertwine {i j : Fin n} (hij : i ≠ j) :
    (Kinv i * gen j .E + gen i .E) * theta i j = theta i j * (gen i .E + K i * gen j .E) := by
  let T : ℕ → TensorPower n := fun m => thetaReduced m •
    ((gen i .E * gen i .F ^ m - gen i .F ^ m * gen i .E) * gen j .E ^ m)
  have hc : Commute (gen i .E : TensorPower n) (gen j .E) := commute_gen hij _ _
  have hK : Commute (K i : TensorPower n) (gen j .E) := by
    rw [K_eq_expElt]; exact commute_expH hij _ _
  have hF : ∀ m, Commute (gen i .F ^ m : TensorPower n) (gen j .E) := fun m =>
    (commute_gen hij _ _).pow_left m
  have e1 : gen i .E * theta i j - theta i j * gen i .E =
      Hadic.hsum (X : ℚ⟦X⟧) T := by
    rw [theta, Hadic.mul_hsum, Hadic.hsum_mul, sub_eq_iff_eq_add, ← Hadic.hsum_add]
    refine Hadic.hsum_congr _ fun m => ?_
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add, sub_mul, mul_assoc (_ ^ m) (gen i .E),
      (hc.pow_right m).eq, ← mul_assoc (_ ^ m) (gen j .E ^ m), ← mul_assoc, sub_add_cancel]
  have e2 : theta i j * (K i * gen j .E) - Kinv i * gen j .E * theta i j =
      Hadic.hsum (X : ℚ⟦X⟧) fun m => thetaReduced m •
        ((gen i .F ^ m * K i - Kinv i * gen i .F ^ m) * gen j .E ^ (m + 1)) := by
    rw [theta, Hadic.mul_hsum, Hadic.hsum_mul, sub_eq_iff_eq_add, ← Hadic.hsum_add]
    refine Hadic.hsum_congr _ fun m => ?_
    have l : gen i .F ^ m * gen j .E ^ m * (K i * gen j .E) =
        gen i .F ^ m * K i * gen j .E ^ (m + 1) := by
      rw [mul_assoc, ← mul_assoc (gen j .E ^ m), ← (hK.pow_right m).eq, mul_assoc (K i),
        ← pow_succ, mul_assoc]
    have r : Kinv i * gen j .E * (gen i .F ^ m * gen j .E ^ m) =
        Kinv i * gen i .F ^ m * gen j .E ^ (m + 1) := by
      rw [← mul_assoc, mul_assoc (Kinv i), ← (hF m).eq, ← mul_assoc, mul_assoc, ← pow_succ']
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add, sub_mul, l, r, sub_add_cancel]
  have key : Hadic.hsum (X : ℚ⟦X⟧) T =
      Hadic.hsum (X : ℚ⟦X⟧) fun m => thetaReduced m •
        ((gen i .F ^ m * K i - Kinv i * gen i .F ^ m) * gen j .E ^ (m + 1)) := by
    rw [Hadic.hsum_succ, ← Hadic.hsum_smul,
      show T 0 = 0 by simp only [T, pow_zero, mul_one, one_mul, sub_self, smul_zero], zero_add]
    refine Hadic.hsum_congr _ fun m => ?_
    simp only [T]
    rw [smul_smul, ← smul_mul_assoc, smul_E_mul_F_pow i m (thetaReduced_succ m), smul_mul_assoc]
  rw [← e1, ← e2, sub_eq_sub_iff_add_eq_add] at key
  rw [add_mul, mul_add, add_comm (Kinv i * gen j .E * theta i j), key, add_comm]

/-- `R` intertwines the two coproducts of `E`. -/
theorem rMatrix_intertwine_E {i j : Fin n} (hij : i ≠ j) :
    (gen j .E + K j * gen i .E) * rMatrix i j =
      rMatrix i j * (gen i .E + K i * gen j .E) := by
  set D : TensorPower n := expElt (1 / 4) (gen i .H * gen j .H) with hD
  have cD : ∀ k : Fin n, Commute (Kinv k) D := fun k => by
    rw [Kinv_eq_expElt]
    exact (commute_expElt (commute_expElt
      ((commute_gen_H k i).mul_right (commute_gen_H k j)).symm _).symm _)
  have h₁ : D * gen i .E = K j * gen i .E * D := by
    have c : Commute (K j) D := by
      rw [K_eq_expElt]
      exact (commute_expElt (commute_expElt
        ((commute_gen_H j i).mul_right (commute_gen_H j j)).symm _).symm _)
    rw [hD, expHH_mul_E hij, show (2 : ℚ) * (1 / 4) = 1 / 2 by norm_num, ← K_eq_expElt,
      mul_assoc, ← c.eq, ← mul_assoc, K_eq_expElt, ← (commute_expH hij.symm _ _).eq]
  have h₂ : D * gen j .E = K i * gen j .E * D := by
    have c : Commute (K i) D := by
      rw [K_eq_expElt]
      exact (commute_expElt (commute_expElt
        ((commute_gen_H i i).mul_right (commute_gen_H i j)).symm _).symm _)
    rw [hD, (commute_gen_H i j).eq, expHH_mul_E hij.symm,
      show (2 : ℚ) * (1 / 4) = 1 / 2 by norm_num, ← K_eq_expElt, ← (commute_gen_H i j).eq,
      mul_assoc, ← c.eq, ← mul_assoc, K_eq_expElt, ← (commute_expH hij _ _).eq]
  have h₃ : D * (Kinv i * gen j .E + gen i .E) = (gen j .E + K j * gen i .E) * D := by
    rw [mul_add, add_mul, h₁, ← mul_assoc, ← (cD i).eq, mul_assoc, h₂, ← mul_assoc, ← mul_assoc,
      K_eq_expElt i, Kinv_eq_expElt i, show (-1 / 2 : ℚ) = -(1 / 2) by ring]
    rw [expElt_mul_expElt, neg_add_cancel, expElt_zero, one_mul]
  rw [rMatrix_eq, ← hD, ← mul_assoc, ← h₃, mul_assoc, theta_intertwine hij, mul_assoc]

/-! ### The exchange of `E` and `F` -/

/-- The values of the exchange `E ↦ F`, `F ↦ E`, `H ↦ -H` in every factor. -/
def flipGen : Fin n × Generator → TensorPower n
  | (i, .H) => -gen i .H
  | (i, .E) => gen i .F
  | (i, .F) => gen i .E

/-- The exchange respects the relations. -/
theorem evalSeries_flipGen : ∀ r ∈ relations n, TensorPower.evalSeries flipGen r = 0 := by
  refine evalSeries_relations_eq_zero _ (fun i => ?_) (fun i => ?_) (fun i => ?_)
    fun i j hij g g' => ?_
  · simp only [flipGen, neg_mul_t, mul_neg_t]
    rw [gen_H_mul_gen_F]
    abel
  · simp only [flipGen, neg_mul_t, mul_neg_t]
    rw [gen_H_mul_gen_E]
    abel
  · simp only [flipGen, sinhQuot_neg, smul_neg]
    rw [gen_E_mul_gen_F]
    abel
  · have c : ∀ p q : Generator, Commute (gen i p : TensorPower n) (gen j q) := commute_gen hij
    cases g <;> cases g' <;> simp only [flipGen] <;>
      first
      | exact c _ _
      | exact (c _ _).neg_left
      | exact (c _ _).neg_right
      | exact (c _ _).neg_left.neg_right

/-- The automorphism exchanging `E` and `F` and reversing `H` in every factor. -/
def flipHom : TensorPower n →ₐ[ℚ⟦X⟧] TensorPower n :=
  TensorPower.lift flipGen evalSeries_flipGen

/-- The exchange on a generator. -/
theorem flipHom_gen (i : Fin n) (g : Generator) :
    flipHom (gen i g : TensorPower n) = flipGen (i, g) :=
  TensorPower.lift_gen _ _ _ _

/-- The exchange sends `K` to `K⁻¹`. -/
theorem flipHom_K (i : Fin n) : flipHom (K i : TensorPower n) = Kinv i := by
  rw [K_eq_expElt, map_expElt, flipHom_gen, flipGen, expElt_neg, Kinv_eq_expElt, neg_div]

/-- The exchange sends `R_{ij}` to `R_{ji}`. -/
theorem flipHom_rMatrix {i j : Fin n} (hij : i ≠ j) :
    flipHom (rMatrix i j : TensorPower n) = rMatrix j i := by
  rw [rMatrix_eq, rMatrix_eq, map_mul, map_expElt, map_mul, flipHom_gen, flipHom_gen, flipGen,
    flipGen, neg_mul_neg_t, (commute_gen_H i j).eq, theta_eq hij, theta_eq hij.symm,
    ← AlgHom.toLinearMap_apply, Hadic.map_hsum]
  congr 1
  refine Hadic.hsum_congr _ fun m => ?_
  rw [AlgHom.toLinearMap_apply, map_smul, map_pow, map_mul, flipHom_gen, flipHom_gen, flipGen,
    flipGen, (commute_gen hij _ _).eq]

/-- `R` intertwines the two coproducts of `F`. -/
theorem rMatrix_intertwine_F {i j : Fin n} (hij : i ≠ j) :
    (gen i .F + Kinv i * gen j .F) * rMatrix i j =
      rMatrix i j * (gen j .F + Kinv j * gen i .F) := by
  have h := congrArg flipHom (rMatrix_intertwine_E (n := n) hij.symm)
  simp only [map_mul, map_add, flipHom_rMatrix hij.symm, flipHom_K, flipHom_gen, flipGen] at h
  exact h

/-- `R` commutes with `H_i + H_j`. -/
theorem commute_rMatrix_H {i j : Fin n} (hij : i ≠ j) :
    Commute (gen i .H + gen j .H : TensorPower n) (rMatrix i j) := by
  have hx : Commute (gen i .H + gen j .H : TensorPower n) (gen i .F * gen j .E) := by
    show (gen i .H + gen j .H : TensorPower n) * (gen i .F * gen j .E) = _
    rw [add_mul, ← mul_assoc, ← mul_assoc, gen_H_mul_gen_F, ← (commute_gen hij .F .H).eq,
      mul_assoc _ (gen j .H), gen_H_mul_gen_E, sub_mul, mul_add (gen i .F * gen j .E),
      mul_assoc _ (gen i .H), commute_gen hij .H .E, mul_add (gen i .F), mul_assoc 2,
      show gen i .F * (2 * gen j .E) = 2 * (gen i .F * gen j .E : TensorPower n) by
        rw [← mul_assoc, (Commute.ofNat_right _ 2).eq, mul_assoc]]
    simp only [mul_assoc]
    abel
  rw [rMatrix_eq, theta_eq hij]
  refine Commute.mul_right (commute_expElt ?_ _) ?_
  · exact ((commute_gen_H i i).add_left (commute_gen_H j i)).mul_right
      ((commute_gen_H i j).add_left (commute_gen_H j j))
  · show _ * _ = _ * _
    rw [Hadic.mul_hsum, Hadic.hsum_mul]
    exact Hadic.hsum_congr _ fun m => by rw [mul_smul_comm, smul_mul_assoc, (hx.pow_right m).eq]

/-! ### The antipode in all factors -/

/-- The embedding of `U_h` as the `i`-th factor. -/
def factorHom (i : Fin n) : Uh →ₐ[ℚ⟦X⟧] TensorPower n :=
  TensorPower.lift (fun x => gen i x.2) (evalSeries_relations_eq_zero _
    (fun _ => gen_H_mul_gen_E i) (fun _ => gen_H_mul_gen_F i) (fun _ => gen_E_mul_gen_F i)
    fun _ _ h => absurd (Subsingleton.elim _ _) h)

/-- The embedding on a generator. -/
theorem factorHom_gen (i : Fin n) (g : Generator) :
    factorHom i (gen 0 g : Uh) = gen i g :=
  TensorPower.lift_gen _ _ _ _

/-- The antipode of the `i`-th factor, into the opposite algebra. -/
def factorAntipode (S : HopfStructure) (i : Fin n) : Uh →ₐ[ℚ⟦X⟧] (TensorPower n)ᵐᵒᵖ :=
  (AlgHom.op (factorHom i)).comp S.antipode

/-- The values of the antipode in every factor respect the relations. -/
theorem evalSeries_antipodePow (S : HopfStructure) : ∀ r ∈ relations n, TensorPower.evalSeries
    (fun x : Fin n × Generator => factorAntipode S x.1 (gen 0 x.2)) r = 0 := by
  refine evalSeries_relations_eq_zero _ (fun i => ?_) (fun i => ?_) (fun i => ?_)
    fun i j hij g g' => ?_
  · simp only [← map_mul, ← map_ofNat (factorAntipode S i) 2, ← map_add, gen_H_mul_gen_E]
  · simp only [← map_mul, ← map_ofNat (factorAntipode S i) 2, gen_H_mul_gen_F]
    exact map_sub (factorAntipode S i) _ _
  · simp only [← map_mul, ← map_sinhQuot, ← map_smul, ← map_add, gen_E_mul_gen_F]
  · have e : ∀ k g, factorAntipode S k (gen 0 g) =
        MulOpposite.op (factorHom (n := n) k (S.antipode (gen 0 g)).unop) := fun _ _ => rfl
    rw [e, e]
    refine Commute.op ?_
    set y : Fin n → Generator → TensorPower n := fun k g =>
      factorHom k (S.antipode (gen 0 g)).unop
    have hy : ∀ k l, k ≠ l → ∀ g (z : TensorPower n),
        (∀ p, Commute (gen k p : TensorPower n) z) → Commute (y k g) z := by
      intro k l _ g z hz
      have hK : Commute (K k) z ∧ Commute (Kinv k) z := by
        rw [K_eq_expElt, Kinv_eq_expElt]
        exact ⟨(commute_expElt (hz .H).symm _).symm, (commute_expElt (hz .H).symm _).symm⟩
      have hKk : factorHom (n := n) k (K 0) = K k ∧ factorHom (n := n) k (Kinv 0) = Kinv k := by
        rw [K_eq_expElt, Kinv_eq_expElt, map_expElt, map_expElt, factorHom_gen, K_eq_expElt,
          Kinv_eq_expElt]
        exact ⟨rfl, rfl⟩
      cases g <;>
        simp only [y, S.antipode_H, S.antipode_E, S.antipode_F, MulOpposite.unop_op, map_neg,
          map_mul, hKk.1, hKk.2, factorHom_gen]
      · exact (hz .H).neg_left
      · exact (hK.2.mul_left (hz .E)).neg_left
      · exact ((hz .F).mul_left hK.1).neg_left
    exact hy i j hij g _ fun p => (hy j i hij.symm g' _ fun q => commute_gen hij.symm q p).symm

/-- The antipode in every factor. -/
def antipodePow (S : HopfStructure) : TensorPower n →ₐ[ℚ⟦X⟧] (TensorPower n)ᵐᵒᵖ :=
  TensorPower.lift _ (evalSeries_antipodePow S)

/-- `(S ⊗ S) R = R`. -/
theorem antipodePow_rMatrix (S : HopfStructure) {i j : Fin n} (hij : i ≠ j) :
    antipodePow S (rMatrix i j) = MulOpposite.op (rMatrix i j : TensorPower n) := by
  have e : ∀ k g, antipodePow S (gen k g : TensorPower n) =
      MulOpposite.op (factorHom k (S.antipode (gen 0 g)).unop) := fun k g =>
    TensorPower.lift_gen _ _ _ _
  set D : TensorPower n := expElt (1 / 4) (gen i .H * gen j .H) with hD
  set x : TensorPower n := (-(Kinv j * gen j .E)) * (-(gen i .F * K i)) with hx
  have eFE : antipodePow S (gen i .F * gen j .E : TensorPower n) = MulOpposite.op x := by
    rw [map_mul, e, e, S.antipode_F, S.antipode_E, ← MulOpposite.op_mul]
    simp only [MulOpposite.unop_op, map_neg, map_mul, K_eq_expElt, Kinv_eq_expElt, map_expElt,
      factorHom_gen, hx]
  have eD : antipodePow S D = MulOpposite.op D := by
    rw [hD, map_expElt, map_mul, e, e, S.antipode_H, ← MulOpposite.op_mul]
    simp only [MulOpposite.unop_op, map_neg, factorHom_gen, neg_mul_neg_t, (commute_gen_H j i).eq]
    rw [expElt, expElt, ← MulOpposite.coe_opLinearEquiv ℚ⟦X⟧, ← LinearEquiv.coe_coe,
      Hadic.map_hsum]
    exact Hadic.hsum_congr _ fun k => by simp
  have cDK : Commute D (Kinv j) := by
    rw [Kinv_eq_expElt]
    exact commute_expElt (commute_expElt
      ((commute_gen_H j i).mul_right (commute_gen_H j j)) _).symm _
  have hE : D * gen j .E = gen j .E * K i * D := by
    have c : Commute (K i) D := by
      rw [K_eq_expElt]
      exact (commute_expElt (commute_expElt
        ((commute_gen_H i i).mul_right (commute_gen_H i j)).symm _).symm _)
    rw [hD, (commute_gen_H i j).eq, expHH_mul_E hij.symm,
      show (2 : ℚ) * (1 / 4) = 1 / 2 by norm_num, ← K_eq_expElt, ← (commute_gen_H i j).eq,
      mul_assoc, ← c.eq, ← mul_assoc]
  have hF : D * gen i .F = gen i .F * Kinv j * D := by
    have h := congrArg flipHom (expHH_mul_E (n := n) hij (1 / 4))
    simp only [map_mul, map_expElt, flipHom_gen, flipGen, neg_mul_neg_t] at h
    rw [show (2 : ℚ) * (1 / 4) = 1 / 2 by norm_num, expElt_neg, ← neg_div, ← Kinv_eq_expElt,
      mul_assoc] at h
    rw [hD, h, cDK.eq, mul_assoc]
  have hxD : SemiconjBy D (gen i .F * gen j .E) x := by
    have cKE : Commute (K i : TensorPower n) (gen j .E) := by
      rw [K_eq_expElt]; exact commute_expH hij _ _
    have cKF : Commute (Kinv j : TensorPower n) (gen i .F) := by
      rw [Kinv_eq_expElt]; exact commute_expH hij.symm _ _
    rw [SemiconjBy, ← mul_assoc, hF, mul_assoc, hE, hx, neg_mul_neg_t]
    simp only [← mul_assoc]
    rw [← cKF.eq, mul_assoc (Kinv j) (gen j .E), ← (commute_gen hij .F .E).eq]
    simp only [mul_assoc]
  rw [rMatrix_eq, map_mul, ← hD, eD, theta_eq hij, ← AlgHom.toLinearMap_apply, Hadic.map_hsum,
    Hadic.mul_hsum, Hadic.mul_hsum, ← MulOpposite.coe_opLinearEquiv ℚ⟦X⟧, ← LinearEquiv.coe_coe,
    Hadic.map_hsum]
  refine Hadic.hsum_congr _ fun m => ?_
  rw [AlgHom.toLinearMap_apply, map_smul, map_pow, eFE, ← MulOpposite.op_pow]
  simp only [LinearEquiv.coe_coe, MulOpposite.coe_opLinearEquiv, mul_smul_comm,
    MulOpposite.op_smul]
  rw [(hxD.pow_right m).eq, MulOpposite.op_mul]

end QuantumSl2.UhRibbon

end
