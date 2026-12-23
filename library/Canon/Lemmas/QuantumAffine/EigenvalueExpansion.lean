/-
The eigenvalues of a monomial are the coefficients of the expansions of one rational function.
-/
import Canon.QuantumGroup.QuantumAffineQCharacter
import Mathlib.RingTheory.LaurentSeries

/-!
# Expansions of the eigenvalues of a monomial

The monomial `∏ Y_{i,a_{i,r}} ∏ Y_{i,b_{i,t}}⁻¹` has for each node `i` the rational function
`q_i^{deg Q_i - deg R_i} Q_i(u / q_i) R_i(u q_i) / (Q_i(u q_i) R_i(u / q_i))`, where
`Q_i(u) = ∏ (1 - a_{i,r} u)` and `R_i(u) = ∏ (1 - b_{i,t} u)`.

## Main results

* `QuantumGroup.QuantumAffine.coe_mk_lWeightEigenvalue`: the eigenvalues attached to the monomial
  are the coefficients of the expansions of this function at `u = 0` and at `u = ∞`.
-/

open LaurentSeries

namespace QuantumGroup.QuantumAffine

variable {I : Type*}

/-- The series of a variable is the expansion at zero of its rational function. -/
private theorem coe_variableSeries (r x : ℂˣ) :
    (((_root_.QuantumAffine.variableSeries r x : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) : ℂ⸨X⸩) =
      ((algebraMap _ _ (Polynomial.C (r : ℂ) * (1 - Polynomial.C (x / r : ℂ) * Polynomial.X)) /
        algebraMap _ _ (1 - Polynomial.C (x * r : ℂ) * Polynomial.X) : RatFunc ℂ) : ℂ⸨X⸩) := by
  have h (P : Polynomial ℂ) : ((algebraMap _ (RatFunc ℂ) P : RatFunc ℂ) : ℂ⸨X⸩) =
      ((P : PowerSeries ℂ) : ℂ⸨X⸩) := (RatFunc.coe_coe P).symm
  rw [map_div₀, h, h, div_eq_mul_inv, _root_.QuantumAffine.variableSeries, Units.val_mul,
    Units.val_mul, map_mul, map_units_inv]
  simp [div_eq_mul_inv]

/-- The series of a variable is the expansion of its rational function at zero, or at infinity for
the inverted parameters. -/
private theorem coe_variableSeries_zpow (r x : ℂˣ) (s : ℤˣ) :
    (((_root_.QuantumAffine.variableSeries (r ^ (s : ℤ)) (x ^ (s : ℤ)) : (PowerSeries ℂ)ˣ) :
      PowerSeries ℂ) : ℂ⸨X⸩) =
      ((RatFunc.C (r : ℂ) * (1 - RatFunc.C (x : ℂ) * (RatFunc.X ^ (s : ℤ) / RatFunc.C (r : ℂ))) /
        (1 - RatFunc.C (x : ℂ) * (RatFunc.X ^ (s : ℤ) * RatFunc.C (r : ℂ))) : RatFunc ℂ) :
          ℂ⸨X⸩) := by
  have hr : RatFunc.C (r : ℂ) ≠ 0 := by simp
  have hx : RatFunc.C (x : ℂ) ≠ 0 := by simp
  have hX : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  rw [coe_variableSeries]
  congr 1
  obtain rfl | rfl := Int.units_eq_one_or s
  · simp only [Units.val_one, zpow_one, map_mul, map_sub, map_one, RatFunc.algebraMap_C,
      RatFunc.algebraMap_X, map_div₀]
    ring_nf
  · simp only [Units.val_neg, Units.val_one, zpow_neg, zpow_one, map_mul, map_sub, map_one,
      RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_div₀, Units.val_inv_eq_inv_val, map_inv₀]
    rw [← mul_div_mul_right _ _ (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hr hx) (inv_ne_zero hX)))]
    congr 1 <;> field_simp <;> ring

variable (C : CartanDatum I) (q : ℂˣ)

/-- The series of a monomial, expanded at zero or at infinity, as a Laurent series. -/
private noncomputable def laurent (s : ℤˣ) (i : I) : (I × ℂˣ →₀ ℤ) →+ Additive ℂ⸨X⸩ˣ :=
  (Units.map (HahnSeries.ofPowerSeries ℤ ℂ : PowerSeries ℂ →* ℂ⸨X⸩)).toAdditive.comp
    (if s = 1 then _root_.QuantumAffine.monomialSeries (qPow C q) i
      else _root_.QuantumAffine.monomialSeriesInfty (qPow C q) i)

/-- The series of one variable is the expansion of its rational function. -/
private theorem laurent_single [DecidableEq I] (s : ℤˣ) (i j : I) (x : ℂˣ) {u p : RatFunc ℂ}
    (hu : u = RatFunc.X ^ (s : ℤ)) (hp : p = RatFunc.C (qPow C q i : ℂ)) :
    ((laurent C q s i (Finsupp.single (j, x) 1)).toMul : ℂ⸨X⸩) =
      ((if j = i then p * (1 - RatFunc.C (x : ℂ) * (u / p)) / (1 - RatFunc.C (x : ℂ) * (u * p))
        else 1 : RatFunc ℂ) : ℂ⸨X⸩) := by
  have h : (if s = 1 then _root_.QuantumAffine.monomialSeries (qPow C q) i
      else _root_.QuantumAffine.monomialSeriesInfty (qPow C q) i) (Finsupp.single (j, x) 1) =
        Additive.ofMul (if j = i then _root_.QuantumAffine.variableSeries
          (qPow C q i ^ (s : ℤ)) (x ^ (s : ℤ)) else 1) := by
    obtain rfl | rfl := Int.units_eq_one_or s
    · rw [if_pos rfl, _root_.QuantumAffine.monomialSeries_single, one_zsmul]
      obtain rfl | hj := eq_or_ne j i <;> simp [*]
    · rw [if_neg (by decide), _root_.QuantumAffine.monomialSeriesInfty, AddMonoidHom.comp_apply,
        _root_.QuantumAffine.invertPoints, Finsupp.mapDomain.addMonoidHom_apply,
        Finsupp.mapDomain_single, _root_.QuantumAffine.monomialSeries_single, one_zsmul]
      obtain rfl | hj := eq_or_ne j i <;> simp [*]
  rw [laurent, AddMonoidHom.comp_apply, h]
  split_ifs with hj
  · subst hu hp
    exact coe_variableSeries_zpow _ x s
  · simp

/-- **The eigenvalues of a monomial** `∏ Y_{i,a i r} ∏ Y_{i,b i t}⁻¹` at the node `i` are the
coefficients of the expansions, at `u = 0` for the sign `1` and at `u = ∞` for `-1`, of the function
`p ^ (deg Q - deg R) Q(u / p) R(u p) / (Q(u p) R(u / p))`, where `p = q_i`,
`Q(u) = ∏ (1 - a i r u)` and `R(u) = ∏ (1 - b i t u)`. -/
theorem coe_mk_lWeightEigenvalue [Fintype I] {k l : I → ℕ} (a : ∀ i, Fin (k i) → ℂˣ)
    (b : ∀ i, Fin (l i) → ℂˣ) (s : ℤˣ) (i : I) {u p : RatFunc ℂ} (hu : u = RatFunc.X ^ (s : ℤ))
    (hp : p = RatFunc.C (qPow C q i : ℂ)) :
    ((PowerSeries.mk (lWeightEigenvalue C q (∑ i, ∑ r, Finsupp.single (i, a i r) 1 -
      ∑ i, ∑ t, Finsupp.single (i, b i t) 1) s i) : PowerSeries ℂ) : ℂ⸨X⸩) =
      ((p ^ ((k i : ℤ) - l i) * ((∏ r, (1 - RatFunc.C (a i r : ℂ) * (u / p))) *
          ∏ t, (1 - RatFunc.C (b i t : ℂ) * (u * p))) /
        ((∏ r, (1 - RatFunc.C (a i r : ℂ) * (u * p))) *
          ∏ t, (1 - RatFunc.C (b i t : ℂ) * (u / p))) : RatFunc ℂ) : ℂ⸨X⸩) := by
  classical
  have hp0 : p ≠ 0 := by simp [hp]
  have key (n : I → ℕ) (c : ∀ i, Fin (n i) → ℂˣ) :
      ((laurent C q s i (∑ i, ∑ r, Finsupp.single (i, c i r) 1)).toMul : ℂ⸨X⸩) =
        ((p ^ n i * (∏ r, (1 - RatFunc.C (c i r : ℂ) * (u / p))) /
          ∏ r, (1 - RatFunc.C (c i r : ℂ) * (u * p)) : RatFunc ℂ) : ℂ⸨X⸩) := by
    have h : ((laurent C q s i (∑ i, ∑ r, Finsupp.single (i, c i r) 1)).toMul : ℂ⸨X⸩) =
        ∏ j, ∏ r, ((laurent C q s i (Finsupp.single (j, c j r) 1)).toMul : ℂ⸨X⸩) := by
      simp only [map_sum, toMul_sum, Units.coe_prod]
    rw [h, Finset.prod_eq_single i (fun j _ hj => Finset.prod_eq_one fun r _ => by
      rw [laurent_single C q s i j _ hu hp, if_neg hj, map_one]) (by simp)]
    simp only [laurent_single C q s i i _ hu hp, if_true]
    rw [← map_prod, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have h : ((PowerSeries.mk (lWeightEigenvalue C q (∑ i, ∑ r, Finsupp.single (i, a i r) 1 -
      ∑ i, ∑ t, Finsupp.single (i, b i t) 1) s i) : PowerSeries ℂ) : ℂ⸨X⸩) =
      ((laurent C q s i (∑ i, ∑ r, Finsupp.single (i, a i r) 1 -
        ∑ i, ∑ t, Finsupp.single (i, b i t) 1)).toMul : ℂ⸨X⸩) := by
    refine congrArg _ (PowerSeries.ext fun n => ?_)
    rw [PowerSeries.coeff_mk, lWeightEigenvalue]
    split_ifs <;> rfl
  rw [h, map_sub, toMul_sub, Units.val_div_eq_div_val, key, key, ← map_div₀]
  congr 1
  rw [zpow_sub₀ hp0, zpow_natCast, zpow_natCast, div_div_div_eq]
  ring

end QuantumGroup.QuantumAffine
