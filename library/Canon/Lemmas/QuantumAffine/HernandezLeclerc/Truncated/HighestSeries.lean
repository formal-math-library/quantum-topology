/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumAffine.Action
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Monomials

/-!
# The eigenvalue series of a monomial of `C_1`

At a node `k` a monomial with `a` factors `Y (k, q ^ ξ)` and `b` factors `Y (k, q ^ (ξ + 2))` has
the series `q ^ (a + b) (1 - e u) ^ a (1 - c u) ^ b / ((1 - c u) ^ a (1 - e' u) ^ b)` with
`c = q ^ (ξ + 1)`, `e = c q⁻²` and `e' = c q²`.

## Main statements

* `QuantumGroup.QuantumAffine.monomialEigen_categoryVariables_series`.
* `QuantumGroup.QuantumAffine.monomialEigen_categoryVariables_zero`.
-/

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type*}

/-- A series of a node only sees the variables of the node. -/
theorem monomialSeries_eq_of_eq_at (r : I → ℂˣ) {k : I} {m m' : I × ℂˣ →₀ ℤ}
    (h : ∀ a, m (k, a) = m' (k, a)) : monomialSeries r k m = monomialSeries r k m' := by
  classical
  rw [← sub_eq_zero, ← map_sub, ← (m - m').sum_single, map_finsuppSum]
  refine Finset.sum_eq_zero fun x _ => ?_
  dsimp only
  by_cases hx : x.1 = k
  · rw [show (m - m') x = 0 by
      rw [Finsupp.sub_apply, sub_eq_zero]
      obtain ⟨k', a⟩ := x
      obtain rfl : k' = k := hx
      exact h a, Finsupp.single_zero, map_zero]
  · rw [monomialSeries_single, if_neg hx, ofMul_one, smul_zero]

variable {C : CartanDatum I} {q : ℂˣ}

/-- The values at a node of a monomial supported on the variables of `C_1`. -/
theorem eq_single_add_single_at [DecidableEq I] (hq : ¬ IsOfFinOrder q) {ξ : I → ℤ}
    {m : I × ℂˣ →₀ ℤ} (hsupp : ∀ x, m x ≠ 0 → x ∈ categoryVariables q ξ 1) {k : I} {a b : ℕ}
    (ha : m (k, q ^ ξ k) = a) (hb : m (k, q ^ (ξ k + 2)) = b) (x : ℂˣ) :
    m (k, x) = (Finsupp.single (k, q ^ ξ k) (a : ℤ) +
      Finsupp.single (k, q ^ (ξ k + 2)) (b : ℤ)) (k, x) := by
  have hne : q ^ ξ k ≠ q ^ (ξ k + 2) := fun he => by
    have := injective_zpow_iff_not_isOfFinOrder.mpr hq he
    omega
  classical
  rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  simp only [Prod.mk.injEq, true_and]
  by_cases h0 : q ^ ξ k = x
  · rw [if_pos h0, if_neg fun h => hne (h0.trans h.symm), add_zero, ← h0, ha]
  by_cases h2 : q ^ (ξ k + 2) = x
  · rw [if_neg h0, if_pos h2, zero_add, ← h2, hb]
  rw [if_neg h0, if_neg h2, add_zero]
  by_contra hm
  obtain ⟨l, hl, hlx⟩ := hsupp _ hm
  interval_cases l
  · exact h0 (by simpa using hlx.symm)
  · exact h2 (by simpa [add_comm] using hlx.symm)

/-- **The series at zero of a monomial of `C_1`.** -/
theorem monomialEigen_categoryVariables_series (hd : C.IsSymmetric) (hq : ¬ IsOfFinOrder q)
    {ξ : I → ℤ} {m : I × ℂˣ →₀ ℤ} (hsupp : ∀ x, m x ≠ 0 → x ∈ categoryVariables q ξ 1) {k : I}
    {a b : ℕ} (ha : m (k, q ^ ξ k) = a) (hb : m (k, q ^ (ξ k + 2)) = b) :
    PowerSeries.mk (fun n => monomialEigen C.d q m (.inl (k, n))) *
        ((1 - PowerSeries.C ((q ^ (ξ k + 1) : ℂˣ) : ℂ) * PowerSeries.X) ^ a *
          (1 - PowerSeries.C ((q ^ (ξ k + 3) : ℂˣ) : ℂ) * PowerSeries.X) ^ b) =
      PowerSeries.C ((q : ℂ) ^ (a + b)) *
        ((1 - PowerSeries.C ((q ^ (ξ k - 1) : ℂˣ) : ℂ) * PowerSeries.X) ^ a *
          (1 - PowerSeries.C ((q ^ (ξ k + 1) : ℂˣ) : ℂ) * PowerSeries.X) ^ b) := by
  classical
  have hr : q ^ C.d k = q := by rw [hd k, pow_one]
  have hmk : PowerSeries.mk (fun n => monomialEigen C.d q m (.inl (k, n))) =
      (((monomialSeries (fun i => q ^ C.d i) k m).toMul : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) :=
    PowerSeries.ext fun n => by rw [PowerSeries.coeff_mk]; rfl
  rw [hmk, monomialSeries_eq_of_eq_at _ (eq_single_add_single_at hq hsupp ha hb), map_add,
    monomialSeries_single, monomialSeries_single, if_pos rfl, if_pos rfl, natCast_zsmul,
    natCast_zsmul, toMul_add, toMul_nsmul, toMul_nsmul, toMul_ofMul, toMul_ofMul]
  simp only [hr, variableSeries]
  have e1 : q ^ ξ k * q⁻¹ = q ^ (ξ k - 1) := by rw [zpow_sub, zpow_one]
  have e2 : q ^ ξ k * q = q ^ (ξ k + 1) := by rw [zpow_add, zpow_one]
  have e3 : q ^ (ξ k + 2) * q⁻¹ = q ^ (ξ k + 1) := by
    rw [show ξ k + 1 = ξ k + 2 - 1 by ring, zpow_sub _ (ξ k + 2) 1, zpow_one]
  have e4 : q ^ (ξ k + 2) * q = q ^ (ξ k + 3) := by
    rw [show ξ k + 3 = ξ k + 2 + 1 by ring, zpow_add _ (ξ k + 2) 1, zpow_one]
  rw [e1, e2, e3, e4, ← coe_linearUnit, ← coe_linearUnit, ← coe_linearUnit, map_pow,
    ← coe_constUnit]
  simp only [← Units.val_pow_eq_pow_val, ← Units.val_mul]
  congr 1
  simp only [mul_pow, inv_pow, pow_add]
  set P := linearUnit (q ^ (ξ k + 1)) ^ a
  set S := linearUnit (q ^ (ξ k + 3)) ^ b
  rw [mul_mul_mul_comm _ P⁻¹, mul_assoc, mul_mul_mul_comm P⁻¹, inv_mul_cancel, inv_mul_cancel,
    one_mul, mul_one, mul_mul_mul_comm]

/-- **The zero mode at infinity of a monomial of `C_1`.** -/
theorem monomialEigen_categoryVariables_zero (hd : C.IsSymmetric) (hq : ¬ IsOfFinOrder q)
    {ξ : I → ℤ} {m : I × ℂˣ →₀ ℤ} (hsupp : ∀ x, m x ≠ 0 → x ∈ categoryVariables q ξ 1) {k : I}
    {a b : ℕ} (ha : m (k, q ^ ξ k) = a) (hb : m (k, q ^ (ξ k + 2)) = b) :
    monomialEigen C.d q m (.inr (k, 0)) = ((q : ℂ) ^ (a + b))⁻¹ := by
  classical
  have hr : q ^ C.d k = q := by rw [hd k, pow_one]
  have hm : invertPoints (K := ℂ) (I := I) (Finsupp.single (k, q ^ ξ k) (a : ℤ) +
      Finsupp.single (k, q ^ (ξ k + 2)) (b : ℤ)) = Finsupp.single (k, (q ^ ξ k)⁻¹) (a : ℤ) +
        Finsupp.single (k, (q ^ (ξ k + 2))⁻¹) (b : ℤ) := by
    simp only [invertPoints, map_add, Finsupp.mapDomain.addMonoidHom_apply,
      Finsupp.mapDomain_single]
  have hat : ∀ x, invertPoints (K := ℂ) (I := I) m (k, x) = invertPoints (K := ℂ) (I := I)
      (Finsupp.single (k, q ^ ξ k) (a : ℤ) + Finsupp.single (k, q ^ (ξ k + 2)) (b : ℤ)) (k, x) := by
    intro x
    have hinj : Function.Injective fun p : I × ℂˣ => (p.1, p.2⁻¹) := fun p p' h =>
      Prod.ext (congrArg Prod.fst h :) (inv_injective (congrArg Prod.snd h :))
    have hx : ∀ f : I × ℂˣ →₀ ℤ, invertPoints f (k, x) = f (k, x⁻¹) := fun f => by
      have := Finsupp.mapDomain_apply hinj f (k, x⁻¹)
      simpa [invertPoints] using this
    rw [hx, hx, eq_single_add_single_at hq hsupp ha hb]
  rw [monomialEigen, Sum.elim_inr, monomialSeriesInfty, AddMonoidHom.comp_apply,
    monomialSeries_eq_of_eq_at _ hat, hm, map_add, monomialSeries_single, monomialSeries_single,
    if_pos rfl, if_pos rfl, natCast_zsmul, natCast_zsmul, toMul_add, toMul_nsmul, toMul_nsmul,
    toMul_ofMul, toMul_ofMul]
  have h0 : ∀ x : ℂˣ, PowerSeries.constantCoeff
      ((variableSeries (q ^ C.d k)⁻¹ x : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = (q : ℂ)⁻¹ := by
    intro x
    rw [hr, variableSeries, Units.val_mul, Units.val_mul, map_mul, map_mul, coe_constUnit,
      coe_linearUnit]
    have hl : PowerSeries.constantCoeff
        ((linearUnit (x * q⁻¹) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) *
        PowerSeries.constantCoeff
        (((linearUnit (x * q⁻¹))⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    rw [coe_linearUnit] at hl
    simp only [map_sub, map_one, map_mul, PowerSeries.constantCoeff_X, mul_zero, sub_zero,
      one_mul] at hl
    simp [hl]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, map_mul, map_pow, map_pow, h0, h0, ← pow_add, inv_pow]

end QuantumGroup.QuantumAffine
