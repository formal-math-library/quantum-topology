/-
The highest weight attached to the roots of Drinfeld polynomials.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.LoweringTopSeries
import Canon.Published3.QuantumAffine.CartanEigenvalue
import Canon.QuantumGroup.QuantumAffineQCharacter

/-!
# The eigenvalues of the points of a Drinfeld polynomial

Nonzero points `x i j`, the inverse roots of a tuple of Drinfeld polynomials, give the monomial with
the factors `Y_{i,a}`, `a = x i j q_i⁻¹`.  The eigenvalues of `h_{i,r}` and `φ^±_{i,n}` that the
construction of the modules attaches to the points are the official ones of this monomial.

## Main results

* `Published3.Links.LoweringWord.pointImag_eq`
* `Published3.Links.LoweringWord.pointSeries_eq`
-/

open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.LoweringWord
open _root_.QuantumAffine (monomialSeries monomialSeriesInfty variableSeries invertPoints)

namespace Published3.Links.LoweringWord

/-- The series of the points at the sign one is the product of the series of their variables. -/
theorem coe_prod_variableSeries {ι : Type*} [Fintype ι] (v : ℂˣ) (y : ι → ℂˣ) :
    ((∏ j, variableSeries v (y j * v⁻¹) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) =
      pointSeries v (fun j => (y j : ℂ)) 1 := by
  have h : ∀ a : ℂˣ, (((_root_.QuantumAffine.linearUnit a)⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) =
      PowerSeries.mk fun n => (a : ℂ) ^ n := fun a =>
    Units.inv_eq_of_mul_eq_one_right (by
      rw [_root_.QuantumAffine.coe_linearUnit]
      exact QuantumLoop.one_sub_C_mul_X_mul_mk_pow (a : ℂ))
  have h2 : ∀ j, ((variableSeries v (y j * v⁻¹) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) =
      PowerSeries.C (v : ℂ) * ((1 - PowerSeries.C ((v : ℂ) ^ (-2 * ((1 : ℤˣ) : ℤ)) *
        (y j : ℂ) ^ ((1 : ℤˣ) : ℤ)) * PowerSeries.X) *
          PowerSeries.mk fun n => ((y j : ℂ) ^ ((1 : ℤˣ) : ℤ)) ^ n) := fun j => by
    rw [variableSeries, Units.val_mul, Units.val_mul, h, inv_mul_cancel_right, mul_assoc]
    have hv : ((y j * v⁻¹ * v⁻¹ : ℂˣ) : ℂ) = (v : ℂ) ^ (-2 : ℤ) * y j := by
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, zpow_neg, zpow_ofNat]
      ring
    rw [_root_.QuantumAffine.coe_linearUnit, hv]
    simp
  rw [Units.coe_prod, Finset.prod_congr rfl fun j _ => h2 j, Finset.prod_mul_distrib, pointSeries,
    Finset.prod_const, Finset.card_univ, Units.val_one, one_mul, zpow_natCast, map_pow]

variable {I : Type*} [Fintype I] (C : CartanDatum I) (q : ℂˣ) {ι : I → Type*} [∀ i, Fintype (ι i)]
  (x : ∀ i, ι i → ℂˣ)

/-- **The eigenvalues of `h_{i,r}` agree**: the number attached to the points is the official
eigenvalue for the monomial of the points. -/
theorem pointImag_eq (i : I) (r : ℤ) :
    pointImag (qPow C q i) (fun j => (x i j : ℂ)) r = QuantumAffine.hEigenvalue C q
      (∑ i, ∑ j, Finsupp.single (i, x i j * (qPow C q i)⁻¹) 1) i r := by
  classical
  have hm : ∀ a : ℂˣ,
      (((∑ i, ∑ j, Finsupp.single (i, x i j * (qPow C q i)⁻¹) (1 : ℤ)) (i, a) : ℤ) : ℂ) *
        ((a ^ r : ℂˣ) : ℂ) =
      ∑ j, if a = x i j * (qPow C q i)⁻¹ then ((a ^ r : ℂˣ) : ℂ) else 0 := by
    intro a
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp), Int.cast_sum, Finset.sum_mul]
    simp [eq_comm]
  have hs : ∀ b : ℂˣ, Function.support (fun a : ℂˣ => if a = b then ((a ^ r : ℂˣ) : ℂ) else 0) ⊆
      {b} := fun b a ha => of_not_not fun h => ha (if_neg h)
  rw [QuantumAffine.hEigenvalue, finsum_congr hm,
    finsum_sum_comm _ _ fun j _ => (Set.finite_singleton _).subset (hs _), pointImag]
  simp only [finsum_eq_single _ _ fun a ha => if_neg ha, ↓reduceIte]
  refine congrArg₂ _ (by ring) (Finset.sum_congr rfl fun j _ => ?_)
  rw [Units.val_zpow_eq_zpow_val, Units.val_mul, Units.val_inv_eq_inv_val, ← div_eq_mul_inv]

/-- **The series of `φ^±_i` agree**: the series attached to the points has the official eigenvalues
for the monomial of the points as coefficients. -/
theorem pointSeries_eq (s : ℤˣ) (i : I) :
    pointSeries (qPow C q i) (fun j => (x i j : ℂ)) s = PowerSeries.mk fun n =>
      lWeightEigenvalue C q (∑ i, ∑ j, Finsupp.single (i, x i j * (qPow C q i)⁻¹) 1) s i n := by
  classical
  have hm : ∀ (r : I → ℂˣ) (y : ∀ i, ι i → ℂˣ), ((monomialSeries r i
      (∑ i, ∑ j, Finsupp.single (i, y i j * (r i)⁻¹) 1)).toMul : PowerSeries ℂ) =
        pointSeries (r i) (fun j => (y i j : ℂ)) 1 := fun r y => by
    rw [← coe_prod_variableSeries]
    simp only [map_sum, _root_.QuantumAffine.monomialSeries_single, one_zsmul]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), toMul_sum]
    simp
  rcases Int.units_eq_one_or s with rfl | rfl
  · refine PowerSeries.ext fun n => ?_
    rw [PowerSeries.coeff_mk, lWeightEigenvalue, if_pos rfl, hm]
  · refine PowerSeries.ext fun n => ?_
    rw [PowerSeries.coeff_mk, lWeightEigenvalue, if_neg (by decide), monomialSeriesInfty,
      AddMonoidHom.comp_apply]
    have hi : invertPoints (∑ i, ∑ j, Finsupp.single (i, x i j * (qPow C q i)⁻¹) 1) =
        ∑ i, ∑ j, Finsupp.single (i, (x i j)⁻¹ * ((qPow C q i)⁻¹)⁻¹) 1 := by
      simp only [map_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_inv]
      exact Finsupp.mapDomain_single
    rw [hi, hm (fun i => (qPow C q i)⁻¹) fun i j => (x i j)⁻¹]
    simp [pointSeries, Units.val_inv_eq_inv_val]

end Published3.Links.LoweringWord
