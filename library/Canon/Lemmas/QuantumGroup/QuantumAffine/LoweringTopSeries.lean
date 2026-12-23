/-
The highest ℓ-weight of the lowering words attached to points.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.LoweringWord
import Canon.Lemmas.QuantumLoop.RatioSeries
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Int.Order.Units

/-!
# The highest ℓ-weight given by points

For points `x_j ≠ 0` at the node `i` take `h_{i,r} = r⁻¹ [r]_{q_i} ∑ (x_j q_i⁻¹) ^ r` and the
number of points as the weight on the empty word.  Then the `φ^±_i` act on it as the expansions of
`q_i ^ n ∏ (1 - q_i⁻² x_j u) / (1 - x_j u)`, and their difference satisfies the recurrence of the
denominator.

## Main declarations

* `LoweringWord.pointImag`, `LoweringWord.pointSeries`.
* `LoweringWord.cartan_point_nil`, `LoweringWord.sum_psi_point_nil`.
* `LoweringWord.pointSeries_mul`: the equations of a highest ℓ-weight vector.
-/

namespace QuantumGroup

namespace QuantumAffine

namespace LoweringWord

open Module

section points

variable {ι : Type*} [Fintype ι]

/-- The value of `h_r` attached to the points `x`. -/
noncomputable def pointImag (v : ℂˣ) (x : ι → ℂ) (r : ℤ) : ℂ :=
  (r : ℂ)⁻¹ * qInt v r * ∑ j, (x j / (v : ℂ)) ^ r

/-- The series of `φ^s` attached to the points `x`. -/
noncomputable def pointSeries (v : ℂˣ) (x : ι → ℂ) (s : ℤˣ) : PowerSeries ℂ :=
  PowerSeries.C ((v : ℂ) ^ ((s : ℤ) * Fintype.card ι)) *
    ∏ j, ((1 - PowerSeries.C ((v : ℂ) ^ (-2 * (s : ℤ)) * x j ^ (s : ℤ)) * PowerSeries.X) *
      PowerSeries.mk fun n => (x j ^ (s : ℤ)) ^ n)

/-- The polynomial attached to the points `x`. -/
noncomputable def pointPolynomial (v : ℂˣ) (x : ι → ℂ) : Polynomial ℂ :=
  ∏ j, (1 - Polynomial.C (x j / (v : ℂ)) * Polynomial.X)

/-- The logarithm of the series attached to points. -/
theorem natCast_mul_pointImag (v : ℂˣ) (x : ι → ℂ) (s : ℤˣ) {m : ℕ} (hm : m ≠ 0) :
    (m : ℂ) * (((s : ℤ) : ℂ) * ((v : ℂ) - ((v⁻¹ : ℂˣ) : ℂ)) * pointImag v x ((s : ℤ) * m)) =
      ∑ j, (x j ^ (s : ℤ)) ^ m * (1 - ((v : ℂ) ^ (-2 * (s : ℤ))) ^ m) := by
  have hs : (((s : ℤ) * m : ℤ) : ℂ)⁻¹ * ((s : ℤ) : ℂ) * (m : ℂ) = 1 := by
    push_cast
    rw [mul_assoc, inv_mul_cancel₀]
    exact mul_ne_zero (Int.cast_ne_zero.2 s.ne_zero) (Nat.cast_ne_zero.2 hm)
  calc _ = ((((s : ℤ) * m : ℤ) : ℂ)⁻¹ * ((s : ℤ) : ℂ) * (m : ℂ)) *
        (((v : ℂ) - ((v⁻¹ : ℂˣ) : ℂ)) * qInt v ((s : ℤ) * m)) *
          ∑ j, (x j / (v : ℂ)) ^ ((s : ℤ) * m) := by rw [pointImag]; ring
    _ = _ := by
      rw [hs, one_mul, sub_inv_mul_qInt, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hv : (v : ℂ) ≠ 0 := v.ne_zero
      simp only [Units.val_zpow_eq_zpow_val, ← zpow_natCast, ← zpow_mul, div_zpow]
      rw [show -2 * (s : ℤ) * m = -((s : ℤ) * m) + -((s : ℤ) * m) by ring, zpow_add₀ hv]
      simp only [zpow_neg]
      field_simp

/-- The polynomial attached to points has their number as degree and constant term one. -/
theorem pointPolynomial_natDegree (v : ℂˣ) {x : ι → ℂ} (hx : ∀ j, x j ≠ 0) :
    (pointPolynomial v x).natDegree = Fintype.card ι ∧ (pointPolynomial v x).coeff 0 = 1 := by
  refine ⟨?_, ?_⟩
  · have h1 : ∀ j, ((1 : Polynomial ℂ) - Polynomial.C (x j / (v : ℂ)) * Polynomial.X).natDegree = 1 :=
      fun j => by
        rw [Polynomial.natDegree_sub, Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;>
          simp [Polynomial.natDegree_C_mul_X _ (div_ne_zero (hx j) v.ne_zero)]
    rw [pointPolynomial, Polynomial.natDegree_prod _ _ fun j _ h => by simpa [h] using h1 j,
      Finset.sum_congr rfl fun j _ => h1 j]
    simp
  · rw [pointPolynomial, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    simp

/-- The reverse of a product of linear factors. -/
theorem reverse_prod_one_sub {α : Type*} (t : Finset α) (a : α → ℂ) (ha : ∀ j ∈ t, a j ≠ 0) :
    (∏ j ∈ t, ((1 : Polynomial ℂ) - Polynomial.C (a j) * Polynomial.X)).reverse =
      ∏ j ∈ t, (Polynomial.X - Polynomial.C (a j)) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, ← Polynomial.C_1, Polynomial.reverse_C]
  | insert b t hb ih =>
    rw [Finset.prod_insert hb, Finset.prod_insert hb, Polynomial.reverse_mul_of_domain,
      ih fun j hj => ha j (Finset.mem_insert_of_mem hj)]
    congr 1
    have hne := ha b (Finset.mem_insert_self b t)
    have hd : ((1 : Polynomial ℂ) - Polynomial.C (a b) * Polynomial.X).natDegree = 1 := by
      rw [Polynomial.natDegree_sub, Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;>
        simp [Polynomial.natDegree_C_mul_X _ hne]
    ext n
    rw [Polynomial.coeff_reverse, hd]
    rcases n with _ | _ | n
    · simp [Polynomial.revAt_le, Polynomial.coeff_one, Polynomial.coeff_X]
    · simp [Polynomial.revAt_le, Polynomial.coeff_one, Polynomial.coeff_X]
    · rw [Polynomial.revAt_eq_self_of_lt (by omega)]
      simp [Polynomial.coeff_one, Polynomial.coeff_X]

/-- The substitutions in the polynomial attached to points. -/
theorem pointPolynomial_comp (v : ℂˣ) (x : ι → ℂ) :
    (pointPolynomial v x).comp (Polynomial.C (v : ℂ) * Polynomial.X) =
        ∏ j, (1 - Polynomial.C (x j) * Polynomial.X) ∧
      (pointPolynomial v x).comp (Polynomial.C (((v⁻¹ : ℂˣ) : ℂ)) * Polynomial.X) =
        ∏ j, (1 - Polynomial.C ((v : ℂ) ^ (-2 : ℤ) * x j) * Polynomial.X) := by
  have hv : (v : ℂ) ≠ 0 := v.ne_zero
  refine ⟨?_, ?_⟩ <;> rw [pointPolynomial, Polynomial.prod_comp] <;>
    refine Finset.prod_congr rfl fun j _ => ?_ <;>
    simp only [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.X_comp, ← mul_assoc, ← Polynomial.C_mul] <;>
    congr 3
  · field_simp
  · simp only [Units.val_inv_eq_inv_val, zpow_neg, zpow_ofNat]
    field_simp

/-- **The equations of a highest ℓ-weight vector.** -/
theorem pointSeries_mul (v : ℂˣ) {x : ι → ℂ} (hx : ∀ j, x j ≠ 0) :
    pointSeries v x 1 *
        (((pointPolynomial v x).comp (Polynomial.C (v : ℂ) * Polynomial.X) : Polynomial ℂ) :
          PowerSeries ℂ) =
      ((Polynomial.C ((v : ℂ) ^ Fintype.card ι) *
        (pointPolynomial v x).comp (Polynomial.C (((v⁻¹ : ℂˣ) : ℂ)) * Polynomial.X) : Polynomial ℂ) :
          PowerSeries ℂ) ∧
    pointSeries v x (-1) *
        ((((pointPolynomial v x).comp (Polynomial.C (v : ℂ) * Polynomial.X)).reverse : Polynomial ℂ) :
          PowerSeries ℂ) =
      ((Polynomial.C ((v : ℂ) ^ Fintype.card ι) *
        ((pointPolynomial v x).comp (Polynomial.C (((v⁻¹ : ℂˣ) : ℂ)) * Polynomial.X)).reverse :
          Polynomial ℂ) : PowerSeries ℂ) := by
  have hv : (v : ℂ) ≠ 0 := v.ne_zero
  obtain ⟨h1, h2⟩ := pointPolynomial_comp v x
  rw [h1, h2, reverse_prod_one_sub _ _ fun j _ => hx j,
    reverse_prod_one_sub _ _ fun j _ => mul_ne_zero (zpow_ne_zero _ hv) (hx j)]
  simp only [← Polynomial.coeToPowerSeries.ringHom_apply, map_mul, map_prod, map_sub, map_one]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
  refine ⟨?_, ?_⟩
  · rw [pointSeries, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp only [Units.val_one, zpow_one, mul_one, map_mul]
      linear_combination (1 - PowerSeries.C ((v : ℂ) ^ (-2 : ℤ)) * PowerSeries.C (x j) * PowerSeries.X) *
        QuantumLoop.one_sub_C_mul_X_mul_mk_pow (x j)
  · rw [pointSeries, mul_assoc, ← Finset.prod_mul_distrib]
    have hfac : ∀ j, (1 - PowerSeries.C ((v : ℂ) ^ (-2 * ((-1 : ℤˣ) : ℤ)) * x j ^ ((-1 : ℤˣ) : ℤ)) *
          PowerSeries.X) * (PowerSeries.mk fun n => (x j ^ ((-1 : ℤˣ) : ℤ)) ^ n) *
          (PowerSeries.X - PowerSeries.C (x j)) =
        PowerSeries.C ((v : ℂ) ^ 2) *
          (PowerSeries.X - PowerSeries.C ((v : ℂ) ^ (-2 : ℤ) * x j)) := fun j => by
      have hg := QuantumLoop.one_sub_C_mul_X_mul_mk_pow (x j)⁻¹
      have h3 : PowerSeries.C (x j) * PowerSeries.C ((x j)⁻¹) = (1 : PowerSeries ℂ) := by
        rw [← map_mul, mul_inv_cancel₀ (hx j), map_one]
      have h4 : PowerSeries.C ((v : ℂ) ^ 2) * PowerSeries.C ((v : ℂ) ^ (-2 : ℤ)) =
          (1 : PowerSeries ℂ) := by
        rw [← map_mul, zpow_neg, zpow_ofNat, mul_inv_cancel₀ (pow_ne_zero 2 hv), map_one]
      simp only [Units.val_neg, Units.val_one, zpow_neg_one, map_mul,
        show (-2 : ℤ) * -1 = (2 : ℕ) from rfl, zpow_natCast]
      linear_combination
        (-(PowerSeries.C (x j)) * (1 - PowerSeries.C ((v : ℂ) ^ 2) * PowerSeries.C ((x j)⁻¹) *
            PowerSeries.X)) * hg +
          ((1 - PowerSeries.C ((v : ℂ) ^ 2) * PowerSeries.C ((x j)⁻¹) * PowerSeries.X) *
            (PowerSeries.mk fun n => (x j)⁻¹ ^ n) * -PowerSeries.X) * h3 +
          (PowerSeries.C ((v : ℂ) ^ 2) * PowerSeries.X) * h3 + PowerSeries.C (x j) * h4
    rw [Finset.prod_congr rfl fun j _ => hfac j, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, ← mul_assoc, ← map_pow, ← map_mul]
    simp only [map_mul]
    congr 1
    rw [Units.val_neg, Units.val_one, neg_one_mul, zpow_neg, zpow_natCast, ← pow_mul, mul_comm 2,
      pow_mul]
    rw [← map_mul]
    congr 1
    field_simp

end points

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ} {wt : I → ℤ} {η : I → ℤ → ℂ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {e : Basis (List (I × ℤ)) ℂ V}

/-- Exponential coefficients act on a common eigenvector by the coefficients of the exponential of
the eigenvalues. -/
theorem expCoeff_apply {G : PowerSeries (Module.End ℂ V)} (h0 : PowerSeries.coeff 0 G = 0)
    (hcomm : ∀ a b, Commute (PowerSeries.coeff a G) (PowerSeries.coeff b G)) {g : PowerSeries ℂ}
    {y : V} (hy : ∀ m, PowerSeries.coeff m G y = PowerSeries.coeff m g • y)
    (hg : PowerSeries.coeff 0 g = 0) (n : ℕ) :
    QuantumLoop.expCoeff ℂ G n y = QuantumLoop.expCoeff ℂ g n • y := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [QuantumLoop.expCoeff]
    · have h := LinearMap.congr_fun (QuantumLoop.natCast_smul_expCoeff (K := ℂ) h0 hcomm (n + 1)) y
      have h' := QuantumLoop.natCast_smul_expCoeff (K := ℂ) (A := ℂ) hg (fun _ _ => mul_comm _ _)
        (n + 1)
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, Module.End.mul_apply] at h
      refine smul_right_injective V (Nat.cast_ne_zero.2 n.succ_ne_zero :
        ((n + 1 : ℕ) : ℂ) ≠ 0) ?_
      simp only
      rw [h, smul_smul, ← smul_eq_mul ((n + 1 : ℕ) : ℂ), h', Finset.sum_smul]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_range] at ht
      rw [ih _ (by omega), map_smul, hy, smul_smul, smul_smul, smul_eq_mul]
      congr 1
      ring

variable {i : I} {ι : Type*} [Fintype ι] {x : ι → ℂ}

/-- The exponential of the scalars of the `h`'s is the product of the ratios. -/
theorem coeff_prod_ratio_nil (hη : η i = pointImag (qPow C q i) x) (s : ℤˣ) (n : ℕ) :
    PowerSeries.coeff n (∏ j, ((1 - PowerSeries.C ((qPow C q i : ℂ) ^ (-2 * (s : ℤ)) *
      x j ^ (s : ℤ)) * PowerSeries.X) * PowerSeries.mk fun n => (x j ^ (s : ℤ)) ^ n)) =
    QuantumLoop.expCoeff ℂ (PowerSeries.mk fun m => if m = 0 then 0 else
      ((s : ℤ) : ℂ) * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)) * η i ((s : ℤ) * m)) n := by
  refine QuantumLoop.coeff_prod_ratio (fun j => x j ^ (s : ℤ)) _ (by simp) (fun m => ?_) n
  by_cases hm : m = 0
  · subst hm; simp
  · rw [PowerSeries.coeff_mk, if_neg hm, hη, natCast_mul_pointImag _ _ _ hm]

/-- `φ^s_{i, s n}` on the empty word. -/
theorem cartan_point_nil (hη : η i = pointImag (qPow C q i) x) (hwt : wt i = Fintype.card ι)
    (s : ℤˣ) (n : ℕ) :
    cartan C q wt η e s i ((s : ℤ) * n) (e []) =
      PowerSeries.coeff n (pointSeries (qPow C q i) x s) • e [] := by
  have hsn : (s : ℤ) * ((s : ℤ) * n) = n := by
    rw [← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
  set g : PowerSeries ℂ := PowerSeries.mk fun m => if m = 0 then 0
    else ((s : ℤ) : ℂ) * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)) * η i ((s : ℤ) * m)
  have hexp := coeff_prod_ratio_nil (C := C) (q := q) (η := η) hη s n
  rw [cartan, if_pos (by rw [hsn]; exact Int.natCast_nonneg n), hsn, Int.toNat_natCast,
    Module.End.mul_apply, expCoeff_apply (g := g) (by simp [imagSeries]) (fun a b => ?_)
      (fun m => ?_) (by simp [g]), map_smul, kOp_basis, smul_smul, pointSeries,
    PowerSeries.coeff_C_mul]
  · congr 1
    rw [← hexp, mul_comm]
    congr 1
    simp [hwt]
  · simp only [imagSeries, PowerSeries.coeff_mk]
    split_ifs
    exacts [Commute.zero_left _, Commute.zero_left _, Commute.zero_right _,
      ((imag_comm i i _ _).smul_left _).smul_right _]
  · by_cases hm : m = 0 <;> simp [imagSeries, g, hm, imag, imagWord, smul_smul]

/-- The difference `φ^+_{i,n} - φ^-_{i,n}` on the empty word. -/
theorem psi_point_nil (hη : η i = pointImag (qPow C q i) x) (hwt : wt i = Fintype.card ι)
    (n : ℤ) :
    psi C q wt η e i n (e []) =
      ((if 0 ≤ n then PowerSeries.coeff n.toNat (pointSeries (qPow C q i) x 1) else 0) -
        if n ≤ 0 then PowerSeries.coeff (-n).toNat (pointSeries (qPow C q i) x (-1)) else 0) •
          e [] := by
  rw [psi, LinearMap.sub_apply, sub_smul, ite_smul, ite_smul, zero_smul]
  congr 1
  · split_ifs with h
    · rw [← cartan_point_nil hη hwt]; simp [Int.toNat_of_nonneg h]
    · simp [cartan, h]
  · split_ifs with h
    · rw [← cartan_point_nil hη hwt]
      rw [Int.toNat_of_nonneg (show 0 ≤ -n by omega)]; simp
    · rw [cartan, if_neg (by rw [Units.val_neg, Units.val_one]; omega)]; simp

/-- **The recurrence on the empty word.** -/
theorem sum_psi_point_nil (hη : η i = pointImag (qPow C q i) x) (hwt : wt i = Fintype.card ι)
    (hx : ∀ j, x j ≠ 0) (n : ℤ) :
    ∑ a ∈ Finset.range (Fintype.card ι + 1),
      (∏ j, ((1 : Polynomial ℂ) - Polynomial.C (x j) * Polynomial.X)).coeff a •
        psi C q wt η e i (n - a) (e []) = 0 := by
  set v := qPow C q i
  obtain ⟨h1, h2⟩ := pointPolynomial_comp v x
  obtain ⟨hp, hm⟩ := pointSeries_mul v hx
  have hd : ∀ c : ℂ, c ≠ 0 →
      ((pointPolynomial v x).comp (Polynomial.C c * Polynomial.X)).natDegree = Fintype.card ι :=
    fun c hc => by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X c hc, mul_one,
        (pointPolynomial_natDegree v hx).1]
  have hdQ := hd _ v.ne_zero
  have hvN : (v : ℂ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ v.ne_zero
  have h := QuantumLoop.sum_coeff_mul_sub_eq_zero
    (Q := (pointPolynomial v x).comp (Polynomial.C (v : ℂ) * Polynomial.X))
    (N := Polynomial.C ((v : ℂ) ^ Fintype.card ι) *
      (pointPolynomial v x).comp (Polynomial.C (((v⁻¹ : ℂˣ) : ℂ)) * Polynomial.X))
    (by rw [Polynomial.natDegree_C_mul hvN, hd _ (Units.ne_zero _), hdQ])
    hp (by rw [Polynomial.reverse_mul_of_domain, Polynomial.reverse_C]; exact hm) n
  rw [hdQ, h1] at h
  simp only [psi_point_nil hη hwt, smul_smul, ← Finset.sum_smul, sub_nonneg, sub_nonpos, neg_sub]
  rw [h, zero_smul]

end LoweringWord

end QuantumAffine

end QuantumGroup
