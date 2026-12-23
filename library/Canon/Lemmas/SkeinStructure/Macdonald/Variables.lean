/-
The stable Macdonald operator in a finite number of variables.
-/
import Canon.Lemmas.SkeinStructure.Macdonald.StableOperator
import Canon.Lemmas.SkeinStructure.Deformation.DifferenceFormula
import Canon.Lemmas.SkeinStructure.Deformation.ExpCoeff

/-!
# The stable operator in finitely many variables

In `N = n + 1` variables the sum of the `Y` acts on a polynomial in the power sums as the stable
operator at the inverse parameters, less `t^N`, times `v^(-n) / (1 - t)`, `t = v²`.

## Main definitions

* `SkeinStructure.Macdonald.powerVariables K n`: the power sums in `n + 1` variables.

## Main results

* `SkeinStructure.Macdonald.polynomialRep_yLaurent_powerVariables`: the formula.
-/

noncomputable section

open MvPolynomial SymmetricFunction DAHA.TypeA

namespace SkeinStructure.Macdonald

variable {K : Type*} [Field K] {n : ℕ} {q v : Kˣ}

variable (K n) in
/-- The map `p_(m+1) ↦ ∑ X_j^(m+1)` into the Laurent polynomials in `n + 1` variables. -/
def powerVariables : MvPolynomial ℕ K →ₐ[K] Laurent K n :=
  aeval fun m => ∑ j : Fin (n + 1), mon (eps j) ^ (m + 1)

/-- The values are symmetric. -/
theorem simpleSwap_powerVariables (i : Fin n) (f : MvPolynomial ℕ K) :
    simpleSwap i (powerVariables K n f) = powerVariables K n f := by
  refine AlgHom.congr_fun (φ₁ := (simpleSwap (K := K) i).toAlgHom.comp (powerVariables K n))
    (algHom_ext fun m => ?_) f
  simp only [powerVariables, AlgHom.comp_apply, aeval_X, map_sum, map_pow]
  refine (Finset.sum_congr rfl fun j _ => ?_).trans
    (Equiv.sum_comp (Equiv.swap i.castSucc i.succ) fun j => mon (eps j) ^ (m + 1))
  exact congrArg (· ^ (m + 1)) ((simpleSwap_mon _ _).trans (congrArg mon (swapExponent_eps _ _)))

/-- Scaling the first variable is the translation of the power sums at that variable. -/
theorem scaleVariable_powerVariables (a : Kˣ) (f : MvPolynomial ℕ K) :
    Deformation.scaleVariable a 0 (powerVariables K n f) =
      (translation (a : K) f).eval₂ (powerVariables K n).toRingHom (mon (eps 0)) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [translation_C, Polynomial.eval₂_C,
      show (C c : MvPolynomial ℕ K) = algebraMap K _ c from rfl,
      AlgHom.commutes, AlgHom.commutes]
    exact ((powerVariables K n).commutes c).symm
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, Polynomial.eval₂_add]
  | mul_X f m hf =>
    rw [map_mul, map_mul, hf, map_mul, Polynomial.eval₂_mul]
    congr 1
    simp only [translation, aeval_X, Polynomial.eval₂_add, Polynomial.eval₂_C,
      Polynomial.eval₂_monomial, powerVariables, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_sum, map_pow, Deformation.scaleVariable_mon, aeval_C]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0),
      ← Finset.add_sum_erase _ (fun j => (mon (eps j) : Laurent K n) ^ (m + 1))
        (Finset.mem_univ 0),
      Finset.sum_congr rfl fun j (hj : j ∈ Finset.univ.erase (0 : Fin (n + 1))) =>
        show ((((a ^ eps j 0 : Kˣ)) : K) • (mon (eps j) : Laurent K n)) ^ (m + 1) =
          mon (eps j) ^ (m + 1) by simp [eps, (Finset.ne_of_mem_erase hj).symm]]
    simp only [eps, Pi.single_eq_same, zpow_one, Algebra.smul_def, mul_pow, map_sub, map_one,
      map_pow]
    ring

variable [CharZero K]

/-- The series of the `h_l` through the elements `a_l`. -/
theorem coeff_symmetricSeries (v : Kˣ) (l : ℕ) :
    PowerSeries.coeff l (symmetricSeries n v) =
      powerVariables K n (multiplier ((v : K) ^ 2)⁻¹ l) := by
  rw [multiplier, show powerVariables K n (completeOfPowerSum _ l) =
    (powerVariables K n).toRingHom (completeOfPowerSum _ l) from rfl, ringHom_completeOfPowerSum,
    symmetricSeries]
  simp only [← Deformation.completeSeries_ratio, ← completeSeries_sum, coeff_completeSeries]
  refine completeOfPowerSum_congr (fun j hj => ?_) l
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, powerVariables, aeval_X, aeval_C,
    Nat.sub_add_cancel hj, inv_inv, mul_pow, Finset.mul_sum, map_sub, map_one, map_pow]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [CharZero K] in
/-- The geometric series in a variable weighted by the ratios of those before it. -/
theorem sum_ratio_geomSeries (v : Kˣ) (m : ℕ) :
    let t : Laurent K n := algebraMap K _ ((v : K) ^ 2)
    let t' : Laurent K n := algebraMap K _ ((v : K) ^ 2)⁻¹
    PowerSeries.C (1 - t) * ∑ k ∈ Finset.range (m + 1), PowerSeries.C (t' ^ k) *
        ((∏ j ∈ Finset.range k, ratioSeries t (laurentVar K n j)) *
          geomSeries (laurentVar K n k)) =
      PowerSeries.C (t' ^ m) * ∏ j ∈ Finset.range (m + 1), ratioSeries t (laurentVar K n j) -
        PowerSeries.C t := by
  intro t t'
  have ht : t' * t = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (pow_ne_zero _ v.ne_zero), map_one]
  have hR : ∀ y, PowerSeries.C (1 - t) * geomSeries y = ratioSeries t y - PowerSeries.C t :=
    fun y => by
      rw [ratioSeries, map_sub, map_one, map_mul]
      linear_combination -(PowerSeries.C t) * one_sub_mul_geomSeries y
  induction m with
  | zero =>
    simpa using hR _
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.prod_range_succ _ (m + 1),
      show PowerSeries.C (1 - t) * (PowerSeries.C (t' ^ (m + 1)) *
          ((∏ j ∈ Finset.range (m + 1), ratioSeries t (laurentVar K n j)) *
            geomSeries (laurentVar K n (m + 1)))) =
        PowerSeries.C (t' ^ (m + 1)) * (∏ j ∈ Finset.range (m + 1),
          ratioSeries t (laurentVar K n j)) *
            (PowerSeries.C (1 - t) * geomSeries (laurentVar K n (m + 1))) by ring, hR,
      pow_succ t' m, map_mul]
    have h : PowerSeries.C t' * PowerSeries.C t = 1 := by rw [← map_mul, ht, map_one]
    linear_combination -(PowerSeries.C (t' ^ m) * ∏ j ∈ Finset.range (m + 1),
      ratioSeries t (laurentVar K n j)) * h

/-- The sum of the symmetrisations of a power of the first variable. -/
theorem sum_upInv_pow (hv : (v : K) ^ 2 ≠ 1) (l : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (↑(v ^ k)⁻¹ : K) •
        ((Words.up (heckeUnit (n := n) v) k)⁻¹).val (laurentVar K n 0 ^ l) =
      (1 - (v : K) ^ 2)⁻¹ • powerVariables K n
        ((((v : K) ^ 2)⁻¹) ^ n • multiplier ((v : K) ^ 2)⁻¹ l -
          if l = 0 then C ((v : K) ^ 2) else 0) := by
  have h := congrArg (PowerSeries.coeff l) (sum_ratio_geomSeries (n := n) v n)
  rw [PowerSeries.coeff_C_mul, map_sum, map_sub, PowerSeries.coeff_C_mul] at h
  simp only [PowerSeries.coeff_C_mul] at h
  rw [← Fin.prod_univ_eq_prod_range (fun j => ratioSeries _ (laurentVar K n j))] at h
  simp only [laurentVar_val] at h
  rw [show ∏ j : Fin (n + 1), ratioSeries (algebraMap K (Laurent K n) ((v : K) ^ 2))
      (mon (eps j)) = symmetricSeries n v from rfl, coeff_symmetricSeries,
    PowerSeries.coeff_C] at h
  rw [eq_inv_smul_iff₀ (sub_ne_zero.2 hv.symm), map_sub, map_smul,
    apply_ite (powerVariables K n), map_zero,
    show powerVariables K n (C ((v : K) ^ 2)) = algebraMap K _ ((v : K) ^ 2) from
      (powerVariables K n).commutes _]
  simp only [Algebra.smul_def, map_sub, map_one, ← map_pow] at h ⊢
  rw [← h]
  refine congrArg _ (Finset.sum_congr rfl fun k hk => ?_)
  rw [Finset.mem_range] at hk
  rw [← smul_upInv_apply_pow v (Nat.le_of_lt_succ hk) l, Algebra.smul_def, ← mul_assoc,
    ← map_mul]
  congr 2
  rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, inv_pow, ← pow_mul]
  field_simp
  ring

omit [CharZero K] in
/-- The sum of the `Y` on a symmetric polynomial. -/
theorem polynomialRep_yLaurent_of_symmetric {f : Laurent K n}
    (hf : ∀ i, simpleSwap i f = f) :
    scaledRep n q 1 v (yLaurent (variableSum K n)) f =
      ((v ^ n : Kˣ) : K) • ∑ k ∈ Finset.range (n + 1), (↑(v ^ k)⁻¹ : K) •
        ((Words.up (heckeUnit (n := n) v) k)⁻¹).val (Deformation.scaleVariable q⁻¹ 0 f) := by
  obtain ⟨-, hp, ht⟩ := polynomialRep_units n q 1 v
  set ρ := (scaledRep n q 1 v : ScaledAlgebra n q 1 v →* Module.End K (Laurent K n))
  have hρ : ⇑(Units.map ρ) ∘ tUnit = heckeUnit v := funext ht
  rw [variableSum, map_sum, map_sum, LinearMap.sum_apply, Finset.smul_sum,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := Nat.le_of_lt_succ j.2
  rw [yLaurent_mon_eps]
  show (Units.map ρ (y j)).val f = _
  rw [y_eq (j : ℕ), y, map_mul, map_mul, map_mul, map_inv, map_inv, Words.map_up, Words.map_down,
    Words.map_down, hρ, hp]
  simp only [Units.val_mul, Module.End.mul_apply]
  rw [(Deformation.heckeUnit_down_inv_of_symmetric hf hj).2, map_smul,
    (Deformation.heckeUnit_down_inv_of_symmetric hf le_rfl).1, smul_smul, map_smul,
    shiftUnit_apply, Deformation.shift_of_symmetric hf, map_smul, smul_smul, mul_comm]

/-- **The sum of the `Y` on the power sums.** -/
theorem polynomialRep_yLaurent_powerVariables (hv : (v : K) ^ 2 ≠ 1) (f : MvPolynomial ℕ K) :
    scaledRep n q 1 v (yLaurent (variableSum K n)) (powerVariables K n f) =
      ((↑(v ^ n)⁻¹ : K) * (1 - (v : K) ^ 2)⁻¹) • powerVariables K n
        (stableOperator (q : K)⁻¹ ((v : K) ^ 2)⁻¹ f - ((v : K) ^ 2) ^ (n + 1) • f) := by
  have hq : ((q⁻¹ : Kˣ) : K) = (q : K)⁻¹ := Units.val_inv_eq_inv_val q
  set g := translation (q : K)⁻¹ f with hg
  set M := g.natDegree + 1 with hM
  rw [polynomialRep_yLaurent_of_symmetric fun i => simpleSwap_powerVariables i f,
    scaleVariable_powerVariables, hq, ← hg, Polynomial.eval₂_eq_sum_range' _ (n := M) (by omega),
    stableOperator_eq_sum (K := K) _ _ f (M := M) (by rw [← hg]; omega), ← hg]
  have h0 : g.coeff 0 = f := by
    rw [hg, Polynomial.coeff_zero_eq_aeval_zero]
    exact AlgHom.congr_fun (φ₁ := ((Polynomial.aeval (0 : MvPolynomial ℕ K)).restrictScalars K).comp
      (translation (q : K)⁻¹)) (φ₂ := AlgHom.id K _)
      (algHom_ext fun m => by simp [translation]) f
  have key : ∀ l, ∑ k ∈ Finset.range (n + 1), (↑(v ^ k)⁻¹ : K) •
        ((Words.up (heckeUnit (n := n) v) k)⁻¹).val
          (powerVariables K n (g.coeff l) * laurentVar K n 0 ^ l) =
      (1 - (v : K) ^ 2)⁻¹ • powerVariables K n ((((v : K) ^ 2)⁻¹) ^ n •
        (multiplier ((v : K) ^ 2)⁻¹ l * g.coeff l) -
          if l = 0 then ((v : K) ^ 2) • f else 0) := fun l => by
    refine (Finset.sum_congr rfl fun k hk => ?_).trans
      (((Finset.mul_sum ..).symm.trans (congrArg (powerVariables K n (g.coeff l) * ·)
        (sum_upInv_pow (n := n) hv l))).trans ?_)
    · rw [upInv_mul v (Nat.le_of_lt_succ (Finset.mem_range.1 hk))
        (fun i => simpleSwap_powerVariables i _), mul_smul_comm]
    · rw [mul_smul_comm, ← map_mul, mul_sub, mul_smul_comm, mul_comm (g.coeff l)]
      congr 3
      split_ifs with hl
      · rw [hl, h0, mul_comm, C_mul']
      · rw [mul_zero]
  rw [show (mon (eps 0) : Laurent K n) = laurentVar K n 0 from (laurentVar_val 0).symm]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum, key]
  rw [← map_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq' (Finset.range M) 0,
    if_pos (Finset.mem_range.2 (by omega)), ← Finset.smul_sum, smul_smul, map_sub, map_sub,
    map_smul, map_smul, map_smul, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul]
  simp only [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  have hv0 : (v : K) ≠ 0 := v.ne_zero
  have e1 : (v : K) ^ n * (((v : K) ^ 2)⁻¹) ^ n = ((v : K) ^ n)⁻¹ := by
    rw [inv_pow, ← pow_mul]
    field_simp
    ring
  have e2 : (v : K) ^ n * (v : K) ^ 2 = ((v : K) ^ n)⁻¹ * ((v : K) ^ 2) ^ (n + 1) := by
    field_simp
    ring
  congr 2
  · linear_combination (1 - (v : K) ^ 2)⁻¹ * e1
  · linear_combination (1 - (v : K) ^ 2)⁻¹ * e2

end SkeinStructure.Macdonald

end
