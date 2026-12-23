import Canon.RepresentationTheory.QuantumGroup.SlTwo.Braided
import Canon.Lemmas.QuantumGroup.Sl2RMatrix.Algebra

/-!
# The coefficients of `Θ` and of `Θ⁻¹` for `U_h(sl₂)` are inverse for the convolution

The coefficients `QuantumSl2.thetaCoeff m = v ^ (m (m - 1) / 2) (v - v⁻¹) ^ m / [m]!` of the
quasi-`R`-matrix of `U_h(sl₂)` and the coefficients
`QuantumSl2.thetaInvCoeff m = (-1) ^ m v ^ (-m (m - 1) / 2) (v - v⁻¹) ^ m / [m]!` of its inverse
are power series in `h`, with `v = exp (h / 2)`.  In the fraction field of `ℚ⟦h⟧` they are the
coefficients `QuantumGroup.Sl2RMatrix.coeff` at `v⁻¹` and at `v`, so the two sequences are inverse
to each other for the convolution product, in every degree.

## Main results

* `QuantumSl2.vDiff_eq_sub`: the series `QuantumSl2.vDiff` is `v - v⁻¹`.
* `QuantumSl2.constantCoeff_balancedFactorial`: `[m]!` has constant coefficient `m!`.
* `QuantumSl2.X_pow_dvd_thetaCoeff`, `QuantumSl2.X_pow_dvd_thetaInvCoeff`: the `m`-th
  coefficients are divisible by `h ^ m`.
* `QuantumSl2.thetaCoeff_succ`: the recursion `c (m + 1) [m + 1] = v ^ m (v - v⁻¹) c m`.
* `QuantumSl2.coeff_thetaCoeff_self`: the coefficient of `h ^ m` in `c m` is `1 / m!`.
* `QuantumSl2.sum_thetaInvCoeff_mul_thetaCoeff`, `QuantumSl2.sum_thetaCoeff_mul_thetaInvCoeff`:
  `∑ s ≤ m, c' s * c (m - s)` is `1` for `m = 0` and `0` otherwise, in both orders.
-/

noncomputable section

open PowerSeries

namespace QuantumSl2

/-- The series `QuantumSl2.vDiff` is `v - v⁻¹` for `v = exp (h / 2)`. -/
theorem vDiff_eq_sub : vDiff = (vUnit : ℚ⟦X⟧) - ((vUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) := by
  ext k
  show _ = coeff k (rescale (1 / 2 : ℚ) (exp ℚ) - rescale (-1 / 2 : ℚ) (exp ℚ))
  simp only [vDiff, coeff_mk, map_sub, coeff_rescale, coeff_exp]
  simp
  ring

/-- The constant coefficient of `v = exp (h / 2)` is `1`. -/
theorem constantCoeff_vUnit : constantCoeff (vUnit : ℚ⟦X⟧) = 1 := by
  show constantCoeff (rescale (1 / 2 : ℚ) (exp ℚ)) = 1
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_exp]
  simp

/-- The quantum factorial `[m]!` at `v = exp (h / 2)` has constant coefficient `m!`. -/
theorem constantCoeff_balancedFactorial (m : ℕ) :
    constantCoeff (balancedFactorial vUnit m) = (m.factorial : ℚ) := by
  have h1 : Units.map ((constantCoeff : ℚ⟦X⟧ →+* ℚ) : ℚ⟦X⟧ →* ℚ) vUnit = 1 :=
    Units.ext constantCoeff_vUnit
  have h := QuantumGroup.map_qFactorial vUnit (constantCoeff : ℚ⟦X⟧ →+* ℚ) m
  rw [h1, QuantumGroup.qFactorial_one_unit] at h
  exact h

/-- The quantum factorial `[m]!` at `v = exp (h / 2)` times its inverse series is `1`. -/
theorem balancedFactorial_mul_inv (m : ℕ) :
    balancedFactorial vUnit m * (balancedFactorial vUnit m)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by
    rw [constantCoeff_balancedFactorial]
    exact_mod_cast m.factorial_ne_zero)

/-- `h` divides `v - v⁻¹`. -/
theorem X_dvd_vDiff : (X : ℚ⟦X⟧) ∣ vDiff := by
  rw [X_dvd_iff, ← coeff_zero_eq_constantCoeff_apply, vDiff, coeff_mk]
  simp

/-- The `m`-th coefficient of `Θ` is divisible by `h ^ m`. -/
theorem X_pow_dvd_thetaCoeff (m : ℕ) : (X : ℚ⟦X⟧) ^ m ∣ thetaCoeff m :=
  Dvd.dvd.mul_right (Dvd.dvd.mul_left (pow_dvd_pow_of_dvd X_dvd_vDiff m) _) _

/-- The `m`-th coefficient of `Θ⁻¹` is divisible by `h ^ m`. -/
theorem X_pow_dvd_thetaInvCoeff (m : ℕ) : (X : ℚ⟦X⟧) ^ m ∣ thetaInvCoeff m :=
  Dvd.dvd.mul_right (Dvd.dvd.mul_left (pow_dvd_pow_of_dvd X_dvd_vDiff m) _) _

/-- The coefficient of `F ^ 0 ⊗ E ^ 0` in `Θ` is `1`. -/
theorem thetaCoeff_zero : thetaCoeff 0 = 1 := by
  have h := balancedFactorial_mul_inv 0
  have h0 : balancedFactorial vUnit 0 = 1 := by simp [balancedFactorial]
  rw [h0, one_mul] at h
  rw [thetaCoeff, h0, h]
  simp

/-- The recursion `c (m + 1) [m + 1] = v ^ m (v - v⁻¹) c m` for the coefficients of `Θ`. -/
theorem thetaCoeff_succ (m : ℕ) :
    thetaCoeff (m + 1) * balancedInt vUnit ((m : ℤ) + 1) =
      (vUnit : ℚ⟦X⟧) ^ m * vDiff * thetaCoeff m := by
  have h1 := balancedFactorial_mul_inv m
  have h2 := balancedFactorial_mul_inv (m + 1)
  have hs : balancedFactorial vUnit (m + 1) =
      balancedFactorial vUnit m * balancedInt vUnit ((m : ℤ) + 1) := by
    simp [balancedFactorial, Finset.prod_range_succ]
  have hc : (m + 1).choose 2 = m.choose 2 + m := QuantumGroup.Sl2RMatrix.choose_two_succ m
  unfold thetaCoeff
  rw [hc, pow_add, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  linear_combination (-((vUnit : ℚ⟦X⟧) ^ m.choose 2 * (vUnit : ℚ⟦X⟧) ^ m * vDiff ^ (m + 1) *
    (balancedFactorial vUnit (m + 1))⁻¹ * balancedInt vUnit ((m : ℤ) + 1))) * h1 +
    ((vUnit : ℚ⟦X⟧) ^ m.choose 2 * (vUnit : ℚ⟦X⟧) ^ m * vDiff ^ (m + 1) *
      (balancedFactorial vUnit m)⁻¹) * h2 -
    ((vUnit : ℚ⟦X⟧) ^ m.choose 2 * (vUnit : ℚ⟦X⟧) ^ m * vDiff ^ (m + 1) *
      (balancedFactorial vUnit m)⁻¹ * (balancedFactorial vUnit (m + 1))⁻¹) * hs

/-- The leading coefficient of the `m`-th coefficient of `Θ`: the coefficient of `h ^ m` is
`1 / m!`, as for `exp (h F ⊗ E)`. -/
theorem coeff_thetaCoeff_self (m : ℕ) : coeff m (thetaCoeff m) = 1 / (m.factorial : ℚ) := by
  obtain ⟨u, hu⟩ := X_dvd_vDiff
  have hu1 : constantCoeff u = 1 := by
    have h := congrArg (coeff 1) hu
    rw [vDiff, coeff_mk, show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul,
      coeff_zero_eq_constantCoeff_apply] at h
    rw [← h]
    norm_num
  have hform : thetaCoeff m =
      X ^ m * (((vUnit ^ m.choose 2 : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) * u ^ m * (balancedFactorial vUnit m)⁻¹) := by
    unfold thetaCoeff
    rw [hu, mul_pow]
    ring
  rw [hform, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    coeff_zero_eq_constantCoeff_apply, map_mul, map_mul, map_pow, hu1, one_pow, mul_one,
    constantCoeff_inv, constantCoeff_balancedFactorial, Units.val_pow_eq_pow_val, map_pow,
    constantCoeff_vUnit, one_pow, one_mul, one_div]

/-- The coefficients of `Θ⁻¹` and of `Θ` for `U_h(sl₂)` are inverse to each other for the
convolution product: `∑ s ≤ m, c' s * c (m - s)` is `1` for `m = 0` and `0` for `m ≥ 1`. -/
theorem sum_thetaInvCoeff_mul_thetaCoeff (m : ℕ) :
    ∑ s ∈ Finset.range (m + 1), thetaInvCoeff s * thetaCoeff (m - s) =
      if m = 0 then 1 else 0 := by
  let f : ℚ⟦X⟧ →+* FractionRing ℚ⟦X⟧ := algebraMap ℚ⟦X⟧ (FractionRing ℚ⟦X⟧)
  have hf : Function.Injective f := IsFractionRing.injective ℚ⟦X⟧ (FractionRing ℚ⟦X⟧)
  let w : (FractionRing ℚ⟦X⟧)ˣ := Units.map (f : ℚ⟦X⟧ →* FractionRing ℚ⟦X⟧) vUnit
  have hw : (w : FractionRing ℚ⟦X⟧) = f (vUnit : ℚ⟦X⟧) := rfl
  have hwi : ((w⁻¹ : (FractionRing ℚ⟦X⟧)ˣ) : FractionRing ℚ⟦X⟧) =
      f ((vUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) := by
    rw [← map_inv]
    rfl
  have hfacmap : ∀ s, f (balancedFactorial vUnit s) = QuantumGroup.qFactorial w s := fun s =>
    QuantumGroup.map_qFactorial vUnit f s
  have hfac : ∀ s, QuantumGroup.qFactorial w s ≠ 0 := by
    intro s h
    rw [← hfacmap, map_eq_zero_iff f hf] at h
    have h2 := constantCoeff_balancedFactorial s
    rw [h, map_zero] at h2
    exact (Nat.cast_ne_zero.mpr s.factorial_ne_zero) h2.symm
  have hinv : ∀ s, f (balancedFactorial vUnit s)⁻¹ = (QuantumGroup.qFactorial w s)⁻¹ := by
    intro s
    have h := congrArg f (balancedFactorial_mul_inv s)
    rw [map_mul, map_one, hfacmap] at h
    exact eq_inv_of_mul_eq_one_right h
  have hd : f vDiff = (w : FractionRing ℚ⟦X⟧) -
      ((w⁻¹ : (FractionRing ℚ⟦X⟧)ˣ) : FractionRing ℚ⟦X⟧) := by
    rw [vDiff_eq_sub, map_sub, hw, hwi]
  have hInv : ∀ s, f (thetaInvCoeff s) = QuantumGroup.Sl2RMatrix.coeff w s := by
    intro s
    unfold thetaInvCoeff QuantumGroup.Sl2RMatrix.coeff
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_neg, map_one, hinv, hd,
      Units.val_pow_eq_pow_val, map_pow, ← hwi, div_eq_mul_inv]
  have hTheta : ∀ s, f (thetaCoeff s) = QuantumGroup.Sl2RMatrix.coeff w⁻¹ s := by
    intro s
    unfold thetaCoeff QuantumGroup.Sl2RMatrix.coeff
    rw [map_mul, map_mul, map_pow, hinv, hd, Units.val_pow_eq_pow_val, map_pow, ← hw,
      QuantumGroup.qFactorial_inv, inv_inv, div_eq_mul_inv]
    have hneg : (((w⁻¹ : (FractionRing ℚ⟦X⟧)ˣ) : FractionRing ℚ⟦X⟧) - (w : FractionRing ℚ⟦X⟧)) ^ s =
        (-1) ^ s * ((w : FractionRing ℚ⟦X⟧) -
          ((w⁻¹ : (FractionRing ℚ⟦X⟧)ˣ) : FractionRing ℚ⟦X⟧)) ^ s := by
      rw [← mul_pow]
      congr 1
      ring
    have h11 : (-1 : FractionRing ℚ⟦X⟧) ^ s * (-1) ^ s = 1 := by
      rw [← mul_pow]
      simp
    rw [hneg]
    linear_combination (-((w : FractionRing ℚ⟦X⟧) ^ s.choose 2 *
      ((w : FractionRing ℚ⟦X⟧) - ((w⁻¹ : (FractionRing ℚ⟦X⟧)ˣ) : FractionRing ℚ⟦X⟧)) ^ s *
        (QuantumGroup.qFactorial w s)⁻¹)) * h11
  apply hf
  rw [map_sum]
  simp only [map_mul, hInv, hTheta]
  rw [QuantumGroup.Sl2RMatrix.sum_coeff_mul_coeff_inv w hfac m]
  split_ifs <;> simp

/-- The coefficients of `Θ` and of `Θ⁻¹` for `U_h(sl₂)` are inverse to each other for the
convolution product, in the other order. -/
theorem sum_thetaCoeff_mul_thetaInvCoeff (m : ℕ) :
    ∑ s ∈ Finset.range (m + 1), thetaCoeff s * thetaInvCoeff (m - s) =
      if m = 0 then 1 else 0 := by
  rw [← sum_thetaInvCoeff_mul_thetaCoeff m, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hs', mul_comm]

end QuantumSl2

end
