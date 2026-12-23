/-
Highest ℓ-weight vectors and the spectral shifts.
-/
import Canon.QuantumGroup.QuantumAffineModule

/-!
# Pull-back of highest ℓ-weights along a spectral shift

When the generators of mode `r` of one module act through a linear map as `a ^ r` times those of
another, as in the pull-back by the spectral shift `τ_a`, a highest ℓ-weight vector with the
polynomials `P i (u)` comes from one with the polynomials `P i (a u)`.

* `QuantumGroup.QuantumAffine.isHighestLWeightVector_of_spectralShift`
-/

noncomputable section

namespace QuantumGroup.QuantumAffine

open Polynomial

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ}

/-- The series of a rescaled polynomial. -/
theorem coe_comp_spectralScale (a : ℂ) (P : ℂ[X]) :
    ((P.comp (Polynomial.C a * X) : ℂ[X]) : PowerSeries ℂ) =
      PowerSeries.rescale a (P : PowerSeries ℂ) := by
  refine PowerSeries.ext fun n => ?_
  rw [Polynomial.coeff_coe, PowerSeries.coeff_rescale, Polynomial.coeff_coe, comp_C_mul_X_coeff,
    mul_comm]

/-- The reverse of a rescaled polynomial is a multiple of the rescaled reverse. -/
theorem reverse_comp_spectralScale (a : ℂˣ) (P : ℂ[X]) :
    (P.comp (Polynomial.C (a : ℂ) * X)).reverse =
      Polynomial.C ((a : ℂ) ^ P.natDegree) *
        P.reverse.comp (Polynomial.C ((a⁻¹ : ℂˣ) : ℂ) * X) := by
  ext n
  rw [coeff_C_mul, comp_C_mul_X_coeff, coeff_reverse, coeff_reverse, comp_C_mul_X_coeff,
    natDegree_comp, natDegree_C_mul_X _ a.ne_zero, mul_one]
  by_cases hn : n ≤ P.natDegree
  · rw [revAt_le hn, pow_sub₀ _ a.ne_zero hn, Units.val_inv_eq_inv_val, inv_pow]
    ring
  · rw [revAt_eq_self_of_lt (not_le.1 hn), coeff_eq_zero_of_natDegree_lt (not_le.1 hn)]
    ring

/-- Rescaling fixes the constants. -/
theorem rescale_C_spectralScale (a r : ℂ) : PowerSeries.rescale a (PowerSeries.C r) =
    PowerSeries.C r := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs with hn <;> simp [hn]

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V] [AddCommGroup W] [Module ℂ W]
  [Module (QuantumAffine C q) W] [IsScalarTower ℂ (QuantumAffine C q) W]

/-- **The spectral shift of a highest ℓ-weight.** If `g` carries the action on `W` of `c^{1/2}`,
`x^+_{i,r}` and `φ^±_{i,n}` to `1`, `a ^ r` and `a ^ n` times their action on `V`, then a vector
whose image has the polynomials `P i (u)` has the polynomials `P i (a u)`. -/
theorem isHighestLWeightVector_of_spectralShift (g : W →ₗ[ℂ] V) (hg : Function.Injective g)
    (a : ℂˣ) (hc : ∀ w, g (cHalf C q 1 • w) = cHalf C q 1 • g w)
    (hx : ∀ i r w, g (x C q 1 i r • w) = ((a ^ r : ℂˣ) : ℂ) • x C q 1 i r • g w)
    (hphi : ∀ s i n w, g (phi C q s i n • w) = ((a ^ n : ℂˣ) : ℂ) • phi C q s i n • g w)
    {P : I → ℂ[X]} {w : W} (h : IsHighestLWeightVector C q V P (g w)) :
    IsHighestLWeightVector C q W (fun i => (P i).comp (Polynomial.C (a : ℂ) * X)) w := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨fun e => h0 (by rw [e, map_zero]), hg (by rw [hc, h1]), fun i r => hg (by
    rw [hx, h2, smul_zero, map_zero]), fun i => ?_⟩
  obtain ⟨hP, Ψ, hΨ, hplus, hminus⟩ := h3 i
  refine ⟨by rw [comp_C_mul_X_coeff, hP, pow_zero, one_mul],
    fun s => PowerSeries.rescale ((a ^ (s : ℤ) : ℂˣ) : ℂ) (Ψ s), fun s n => hg ?_, ?_, ?_⟩
  · rw [hphi, hΨ s n, map_smul, ← mul_smul, PowerSeries.coeff_rescale, zpow_mul, zpow_natCast,
      Units.val_pow_eq_pow_val]
  · have hcomm : ∀ z : ℂ, (((P i).comp (Polynomial.C (a : ℂ) * X)).comp (Polynomial.C z * X)) =
        ((P i).comp (Polynomial.C z * X)).comp (Polynomial.C (a : ℂ) * X) := fun z => by
      simp [comp_assoc, mul_left_comm]
    rw [hcomm, hcomm, natDegree_comp, natDegree_C_mul_X _ a.ne_zero, mul_one]
    simp only [Units.val_one, zpow_one]
    have e := congrArg (PowerSeries.rescale (a : ℂ)) hplus
    simpa only [Polynomial.coe_mul, Polynomial.coe_C, coe_comp_spectralScale, map_mul,
      rescale_C_spectralScale] using e
  · have hcomm : ∀ z : ℂ, (((P i).comp (Polynomial.C (a : ℂ) * X)).comp (Polynomial.C z * X)) =
        ((P i).comp (Polynomial.C z * X)).comp (Polynomial.C (a : ℂ) * X) := fun z => by
      simp [comp_assoc, mul_left_comm]
    have e := congrArg (PowerSeries.rescale (((a⁻¹ : ℂˣ)) : ℂ)) hminus
    rw [hcomm, hcomm, natDegree_comp, natDegree_C_mul_X _ a.ne_zero, mul_one,
      reverse_comp_spectralScale a ((P i).comp (Polynomial.C (qPow C q i : ℂ) * X)),
      reverse_comp_spectralScale a ((P i).comp (Polynomial.C (((qPow C q i)⁻¹ : ℂˣ) : ℂ) * X))]
    have hd : ∀ z : ℂˣ, ((P i).comp (Polynomial.C (z : ℂ) * X)).natDegree = (P i).natDegree :=
      fun z => by rw [natDegree_comp, natDegree_C_mul_X _ z.ne_zero, mul_one]
    rw [hd, hd]
    simp only [Units.val_neg, Units.val_one, zpow_neg, zpow_one, Polynomial.coe_mul,
      Polynomial.coe_C, map_mul, coe_comp_spectralScale, rescale_C_spectralScale] at e ⊢
    rw [mul_left_comm, e]
    ring

end QuantumGroup.QuantumAffine
