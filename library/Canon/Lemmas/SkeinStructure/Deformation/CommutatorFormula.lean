/-
The commutator of two opposite twisted Macdonald operators in the algebra.
-/
import Canon.EllipticHall.Basic
import Canon.Lemmas.SkeinStructure.Deformation.DifferenceFormula
import Canon.Lemmas.SkeinStructure.Deformation.DifferenceOperators
import Canon.Lemmas.SkeinStructure.Deformation.SymmetricImages

/-!
# The normal form of the commutator of opposite lines

On symmetric Laurent polynomials the image of `∑ Y⁻¹` under a power of `τ₊` and `∑ Y` are
difference operators; their commutator is the multiplication by a coefficient of a product of
ratios.

## Main results

* `SkeinStructure.Deformation.polynomialRep_commutator`: the normal form.
-/

noncomputable section

namespace SkeinStructure.Deformation

open DAHA.TypeA Finset

variable {K : Type*} [Field K] {n : ℕ}

/-- Scaling a variable as an automorphism of the Laurent polynomials. -/
def scaleEquiv (c : Kˣ) (i : Fin (n + 1)) : Laurent K n ≃ₐ[K] Laurent K n :=
  AlgEquiv.ofAlgHom (scaleVariable c i) (scaleVariable c⁻¹ i)
    (laurent_algHom_ext fun l => by
      simp [scaleVariable_mon, map_smul, smul_smul, zpow_ne_zero _ c.ne_zero])
    (laurent_algHom_ext fun l => by
      simp [scaleVariable_mon, map_smul, smul_smul, zpow_ne_zero _ c.ne_zero])

/-- The automorphism of the rational functions which scales `X_(i+1)`. -/
def rationalScale (c : Kˣ) (i : Fin (n + 1)) : Rational K n ≃ₐ[K] Rational K n :=
  IsFractionRing.fieldEquivOfAlgEquiv K (Rational K n) (Rational K n) (scaleEquiv c i)

/-- The scaling of rational functions extends that of the polynomials. -/
theorem rationalScale_incl (c : Kˣ) (i : Fin (n + 1)) (f : Laurent K n) :
    rationalScale c i (incl K n f) = incl K n (scaleVariable c i f) :=
  IsFractionRing.fieldEquivOfAlgEquiv_algebraMap K _ _ (scaleEquiv c i) f

/-- A scalar as a rational function is its image under the structure map. -/
theorem const_eq_algebraMap (a : K) : (const a : Rational K n) = algebraMap K (Rational K n) a :=
  (IsScalarTower.algebraMap_apply K (Laurent K n) (Rational K n) a).symm

/-- The scalings multiply their own variable. -/
theorem rationalScale_ratVar (c : Kˣ) (i j : Fin (n + 1)) :
    rationalScale c i (ratVar K n j) =
      algebraMap K (Rational K n) (if i = j then (c : K) else 1) * ratVar K n j := by
  rw [ratVar, rationalScale_incl, laurentVar_val, scaleVariable_mon, Algebra.smul_def, map_mul,
    ← IsScalarTower.algebraMap_apply]
  rcases eq_or_ne i j with h | h
  · subst h; simp [eps]
  · simp [eps, h]

/-- The scalings commute. -/
theorem rationalScale_comm (c d : Kˣ) (i j : Fin (n + 1)) (f : Rational K n) :
    rationalScale c i (rationalScale d j f) = rationalScale d j (rationalScale c i f) := by
  refine rational_ext (f := ((rationalScale c i).toRingEquiv.toRingHom.comp
      (rationalScale d j).toRingEquiv.toRingHom))
    (g := ((rationalScale d j).toRingEquiv.toRingHom.comp
      (rationalScale c i).toRingEquiv.toRingHom)) (fun a => ?_) f
  show rationalScale c i (rationalScale d j (incl K n a)) =
    rationalScale d j (rationalScale c i (incl K n a))
  simp only [rationalScale_incl, scaleVariable_comm]

/-- The inverse of a scaling. -/
theorem rationalScale_symm (c : Kˣ) (i : Fin (n + 1)) :
    (rationalScale c i).symm = rationalScale c⁻¹ i := by
  refine AlgEquiv.ext fun f => (rationalScale c i).injective ?_
  rw [AlgEquiv.apply_symm_apply]
  refine (rational_ext (f := (rationalScale c i).toRingEquiv.toRingHom.comp
      (rationalScale c⁻¹ i).toRingEquiv.toRingHom) (g := RingHom.id _) (fun a => ?_) f).symm
  show rationalScale c i (rationalScale c⁻¹ i (incl K n a)) = incl K n a
  rw [rationalScale_incl, rationalScale_incl]
  exact congrArg (incl K n) ((scaleEquiv c i).apply_symm_apply a)

/-- The variables differ, also after scaling by a number other than `1`. -/
theorem algebraMap_mul_ratVar_ne {c : K} (hc : c ≠ 1) (i j : Fin (n + 1)) :
    algebraMap K (Rational K n) c * ratVar K n i ≠ ratVar K n j := by
  rw [← const_eq_algebraMap, const, ratVar, ratVar, ← map_mul, ne_eq,
    (IsFractionRing.injective (Laurent K n) (Rational K n)).eq_iff,
    ← Algebra.smul_def, laurentVar_val, laurentVar_val, mon, mon, AddMonoidAlgebra.smul_single,
    smul_eq_mul, mul_one]
  intro h
  have h' := congrArg (fun g : Laurent K n => g.coeff (eps j)) h
  rcases eq_or_ne i j with rfl | hij
  · simp at h'
    exact hc h'
  · have : eps i ≠ eps j := fun e => by simpa [eps, hij] using congrFun e i
    simp [this] at h'

/-- The variables of different places differ. -/
theorem injective_ratVar : Function.Injective fun i : Fin (n + 1) => ratVar K n i := by
  intro i j h
  by_contra hij
  exact ratVar_sub_ne_zero (K := K) (Nat.le_of_lt_succ i.2) (Nat.le_of_lt_succ j.2)
    (fun e => hij (Fin.ext e)) (sub_eq_zero.2 h)

/-- The sum of the `Y` on symmetric polynomials as a difference operator. -/
theorem incl_ySum_eq_differenceOp (q v : Kˣ) {g : Laurent K n} (hg : ∀ i, simpleSwap i g = g) :
    incl K n (scaledRep n q 1 v (yLaurent (∑ j, mon (eps j))) g) =
      ((v : K) ^ n) • differenceOp (((v : K) ^ 2)⁻¹) (fun i : Fin (n + 1) => ratVar K n i)
        (rationalScale q⁻¹) 0 (incl K n g) := by
  have h := incl_tauPlus_ySum (q := q) (v := v) (c := 1) 0 hg
  simp only [zpow_zero, map_one, AlgEquiv.one_apply, variableSum, zero_smul, mon_zero, one_mul,
    one_zpow, mul_one, Units.val_pow_eq_pow_val] at h
  rw [h, Algebra.smul_def, const_eq_algebraMap, differenceOp_apply]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  simp [mixFactor_eq_prod, macdonaldWeight, const_eq_algebraMap, rationalScale_incl, inv_pow]

/-- The image of the sum of the `Y⁻¹` under `τ₊^(-k)` as a difference operator. -/
theorem incl_tauPlus_yInvSum_eq_differenceOp {r v : Kˣ} (k : ℕ) {g : Laurent K n}
    (hg : ∀ i, simpleSwap i g = g) :
    incl K n (scaledRep n (r ^ 2) 1 v (scalarTauWord n (r ^ 2) 1 v r
        (FreeGroup.of 0 ^ (-(k : ℤ))) (yLaurent (∑ j, mon (-eps j)))) g) =
      (((v : K) ^ n)⁻¹ * (r : K) ^ k) • differenceOp ((v : K) ^ 2)
        (fun i : Fin (n + 1) => ratVar K n i) (rationalScale (r ^ 2)) k (incl K n g) := by
  have h := incl_tauPlus_yInvSum (q := r ^ 2) (v := v) (c := r) (sq r).symm (-(k : ℤ)) hg
  rw [invertVars_variableSum] at h
  rw [h, Algebra.smul_def, differenceOp_apply, const_eq_algebraMap, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hv0 : (v : K) ≠ 0 := v.ne_zero
  have hprod : ∏ j ∈ univ.erase i, (ratVar K n i - const ((↑v⁻¹ : K) ^ 2) * ratVar K n j) /
      (ratVar K n i - ratVar K n j) = algebraMap K (Rational K n) (((v : K) ^ 2) ^ n)⁻¹ *
        macdonaldWeight (algebraMap K (Rational K n) ((v : K) ^ 2))
          (fun i : Fin (n + 1) => ratVar K n i) i := by
    rw [macdonaldWeight, show (((v : K) ^ 2) ^ n)⁻¹ =
      ∏ _j ∈ univ.erase i, ((↑v⁻¹ : K) ^ 2) by simp [inv_pow], map_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    simp only [const_eq_algebraMap, Units.val_inv_eq_inv_val, map_pow, map_inv₀]
    have : algebraMap K (Rational K n) (v : K) ≠ 0 := (map_ne_zero _).2 hv0
    field_simp
  rw [hprod, map_mul (incl K n), ← rationalScale_incl, neg_neg,
    show incl K n (mon ((k : ℤ) • eps i)) = ratVar K n i ^ (k : ℤ) by
      rw [natCast_zsmul, zpow_natCast, ratVar, laurentVar_val, ← map_pow]
      simp [mon, AddMonoidAlgebra.single_pow]]
  simp only [← mul_assoc, ← map_mul]
  refine congrArg (fun a => algebraMap K (Rational K n) a * _ * _ * _) ?_
  rw [zpow_natCast]
  push_cast
  field_simp
  ring

/-- The product of ratios is a series with simple poles. -/
theorem poleSeries_ratio {F : Type*} [Field F] {ι : Type*} [Fintype ι] (q t : F) (x : ι → F) :
    poleSeries (Sum.elim (fun i => q * x i) x) (Sum.elim (fun i => t * x i) fun i => q / t * x i) =
      ∏ i, ratioSeries t (x i) * ratioSeries t⁻¹ (q * x i) := by
  rw [poleSeries, Fintype.prod_sum_type, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, ratioSeries, geomSeries, div_eq_mul_inv]
  rw [show t⁻¹ * (q * x i) = q * t⁻¹ * x i by ring]
  ring

/-- **The normal form** of the commutator of `∑ Y` and the image of `∑ Y⁻¹` under `τ₊^(-k)` on
symmetric Laurent polynomials. -/
theorem polynomialRep_commutator {r v : Kˣ} (hr : ((r : K) ^ 2) ≠ 1) (ht : (v : K) ^ 2 ≠ 1)
    (htq : (v : K) ^ 2 ≠ (r : K) ^ 2) {k : ℕ} (hk : k ≠ 0) {f : Laurent K n}
    (hf : ∀ i, simpleSwap i f = f) :
    let A := scalarTauWord n (r ^ 2) 1 v r (FreeGroup.of 0 ^ (-(k : ℤ)))
      (yLaurent (∑ j, mon (-eps j)))
    let B := yLaurent (∑ j, mon (eps j))
    scaledRep n (r ^ 2) 1 v (B * A - A * B) f =
      (((r : K)⁻¹ - r) ^ 2 * (r : K) ^ k / EllipticHall.alpha ((r : K) ^ 2) ((v : K) ^ 2) 1) •
        (PowerSeries.coeff k (∏ j : Fin (n + 1),
            ratioSeries (algebraMap K _ ((v : K) ^ 2)⁻¹) (mon (eps j)) *
              ratioSeries (algebraMap K _ ((v : K) ^ 2))
                (algebraMap K (Laurent K n) ((r : K) ^ 2)⁻¹ * mon (eps j))) * f) := by
  intro A B
  have hr0 : (r : K) ≠ 0 := r.ne_zero
  have hv0 : (v : K) ≠ 0 := v.ne_zero
  set q : K := (r : K) ^ 2 with hq
  set t : K := (v : K) ^ 2 with htdef
  have hqi : q⁻¹ ≠ 1 := fun h => hr (inv_eq_one.1 h)
  have hA' : ∀ i, simpleSwap i (scaledRep n (r ^ 2) 1 v A f) =
      scaledRep n (r ^ 2) 1 v A f :=
    simpleSwap_polynomialRep_word_yLaurent _
      (by rw [← invertVars_variableSum]; exact simpleSwap_invertVars simpleSwap_variableSum) hf
  have hB' : ∀ i, simpleSwap i (scaledRep n (r ^ 2) 1 v B f) =
      scaledRep n (r ^ 2) 1 v B f :=
    simpleSwap_polynomialRep (fun j => commute_tUnit_yLaurent simpleSwap_variableSum j) hf
  rw [← (IsFractionRing.injective (Laurent K n) (Rational K n)).eq_iff, map_sub, map_mul, map_mul,
    LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    map_sub, incl_ySum_eq_differenceOp _ _ hA', incl_tauPlus_yInvSum_eq_differenceOp k hB',
    incl_tauPlus_yInvSum_eq_differenceOp k hf, incl_ySum_eq_differenceOp _ _ hf, map_smul,
    map_smul, smul_smul, smul_smul]
  have hσ : ∀ i j : Fin (n + 1), rationalScale (r ^ 2)⁻¹ i (ratVar K n j) =
      algebraMap K (Rational K n) (if i = j then q⁻¹ else 1) * ratVar K n j := fun i j => by
    rw [rationalScale_ratVar]
    simp [hq]
  have hsymm : (fun i : Fin (n + 1) => (rationalScale (r ^ 2)⁻¹ i).symm) =
      rationalScale (r ^ 2) := funext fun i => AlgEquiv.ext fun g => by
    rw [rationalScale_symm, inv_inv]
  have hcomm := differenceOp_commutator hσ (fun i j g => rationalScale_comm _ _ i j g)
    injective_ratVar (algebraMap_mul_ratVar_ne hqi) (inv_ne_zero (pow_ne_zero 2 hr0))
    (inv_ne_zero (pow_ne_zero 2 hv0)) k (incl K n f) (t := t⁻¹)
  rw [inv_inv, hsymm] at hcomm
  rw [mul_comm ((v : K) ^ n), ← smul_sub, ← neg_sub, hcomm, map_inv₀]
  have hser := smul_thetaValue (algebraMap K (Rational K n) q⁻¹) (algebraMap K _ t⁻¹)
    ((map_ne_zero _).2 (inv_ne_zero (pow_ne_zero 2 hr0)))
    ((map_ne_zero _).2 (inv_ne_zero (pow_ne_zero 2 hv0)))
    (x := fun i : Fin (n + 1) => ratVar K n i) (fun i => ratVar_ne_zero _)
    injective_ratVar (algebraMap_mul_ratVar_ne hqi) hk
  rw [poleSeries_ratio] at hser
  simp only [map_inv₀, inv_inv] at hser ⊢
  have hmap : incl K n (PowerSeries.coeff k (∏ j : Fin (n + 1),
      ratioSeries (algebraMap K _ t⁻¹) (mon (eps j)) *
        ratioSeries (algebraMap K _ t) (algebraMap K (Laurent K n) q⁻¹ * mon (eps j)))) =
      PowerSeries.coeff k (∏ j : Fin (n + 1),
        ratioSeries (algebraMap K (Rational K n) t)⁻¹ (ratVar K n j) *
        ratioSeries (algebraMap K (Rational K n) t)
          ((algebraMap K (Rational K n) q)⁻¹ * ratVar K n j)) := by
    rw [← PowerSeries.coeff_map, map_prod]
    simp only [map_mul, map_ratioSeries, ← IsScalarTower.algebraMap_apply, map_inv₀, ratVar,
      laurentVar_val]
  rw [Algebra.smul_def, Algebra.smul_def, map_mul (incl K n), map_mul (incl K n), hmap,
    ← neg_eq_iff_eq_neg.2 hser, ← IsScalarTower.algebraMap_apply]
  have h1 : q - 1 ≠ 0 := sub_ne_zero.2 hr
  have h2 : t - 1 ≠ 0 := sub_ne_zero.2 ht
  have h3 : t - q ≠ 0 := sub_ne_zero.2 htq
  have hc : (v : K) ^ n * ((v : K) ^ n)⁻¹ * (r : K) ^ k =
      ((r : K)⁻¹ - r) ^ 2 * (r : K) ^ k / EllipticHall.alpha q t 1 *
        ((t⁻¹ - 1) * (q⁻¹ - t⁻¹) / (t⁻¹ * (q⁻¹ - 1))) := by
    have hq0 : q ≠ 0 := pow_ne_zero 2 hr0
    have ht0 : t ≠ 0 := pow_ne_zero 2 hv0
    have hα : EllipticHall.alpha q t 1 = (1 - q) * (1 - t⁻¹) * (1 - q⁻¹ * t) := by
      simp [EllipticHall.alpha]
    have hrr : ((r : K)⁻¹ - r) ^ 2 = (1 - q) ^ 2 / q := by rw [hq]; field_simp
    rw [hα, hrr, mul_inv_cancel₀ (pow_ne_zero _ hv0), one_mul]
    have h4 : 1 - q ≠ 0 := sub_ne_zero.2 hr.symm
    have h5 : 1 - t ≠ 0 := sub_ne_zero.2 ht.symm
    have h6 : q - t ≠ 0 := sub_ne_zero.2 htq.symm
    field_simp
    ring
  have hc' := congrArg (algebraMap K (Rational K n)) hc
  simp only [map_mul, map_div₀, map_sub, map_one, map_inv₀] at hc' ⊢
  linear_combination
    -(thetaValue (algebraMap K (Rational K n) q)⁻¹ (algebraMap K _ t)⁻¹
        (fun i : Fin (n + 1) => ratVar K n i) k *
      incl K n f) * hc'

end SkeinStructure.Deformation
