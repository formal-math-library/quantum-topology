/-
The loop solution of the curve of one framed leg by triple Hodge integrals.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.DualHodgeProduct
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.MumfordNumbers
import Canon.Lemmas.TopologicalVertex.OneLeg.Curve

/-!
# The loop solution of one framed leg

The series `R` of the framed curve is the exponential of Mumford's formula for the product of the
dual Hodge classes at the weights `u = (-1, F, 1 - F) / D`, whose sum is zero, divided by their
top parts.  So the numbers `∫ ∏ Λ^∨(u) ψ^m / (∏ u)^g` solve its loop equations.

## Main definitions

* `TopologicalVertex.OneLeg.legWeights`, `TopologicalVertex.OneLeg.legNumber`.

## Main results

* `TopologicalVertex.OneLeg.isLoopSolution_legNumber`: the loop equations.
* `TopologicalVertex.OneLeg.hodgeNumber_legWeights`: the numbers are triple Hodge integrals.
-/

noncomputable section

open TopologicalRecursion.Local GromovWitten SplitProduct
open scoped Nat

namespace TopologicalVertex.OneLeg

/-- The weights of the leg. -/
def legWeights (F : ℂ) : Fin 3 → ℂ :=
  ![-1 / curveScale F, F / curveScale F, (1 - F) / curveScale F]

/-- The numbers of the leg. -/
def legNumber (F : ℂ) (g : ℕ) (m : Multiset ℕ) : ℂ :=
  taylorPart (fun p => ∑ i, (-(legWeights F i)⁻¹) ^ (2 * p + 1) * (((2 * p + 1)! : ℕ) : ℂ))
    (3 * g + Multiset.card m - m.sum - 3) fun c => chNumber g c m

/-- The exponential of Mumford's formula is that of the curve. -/
theorem flowCoeff_legWeights (F : ℂ) :
    flowCoeff (fun p => ∑ i, (-(legWeights F i)⁻¹) ^ (2 * p + 1) * (((2 * p + 1)! : ℕ) : ℂ))
      bernoulliFactor = expCoeff F := by
  funext l
  rcases Nat.even_or_odd l with hl | hl
  · rw [flowCoeff_even l hl]
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · simp [expCoeff]
    · simp [expCoeff, bernoulli_eq_zero_of_odd hl.add_one (by omega)]
  · obtain ⟨p, rfl⟩ := hl
    have h3 : (-(legWeights F 0)⁻¹) ^ (2 * p + 1) + (-(legWeights F 1)⁻¹) ^ (2 * p + 1) +
        (-(legWeights F 2)⁻¹) ^ (2 * p + 1) = curveScale F ^ (2 * p + 1) *
          (1 + (-F)⁻¹ ^ (2 * p + 1) - (1 - F)⁻¹ ^ (2 * p + 1)) := by
      have e0 : -(legWeights F 0)⁻¹ = curveScale F := by simp [legWeights, div_neg]
      have e1 : -(legWeights F 1)⁻¹ = curveScale F * (-F)⁻¹ := by
        simp [legWeights, inv_neg, div_eq_mul_inv]
      have e2 : -(legWeights F 2)⁻¹ = -(curveScale F * (1 - F)⁻¹) := by
        simp [legWeights, div_eq_mul_inv]
      rw [e0, e1, e2, (odd_two_mul_add_one p).neg_pow, mul_pow, mul_pow]
      ring
    have hfac : ((2 * p + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [flowCoeff, if_pos (odd_two_mul_add_one p), show (2 * p + 1) / 2 = p by omega,
      expCoeff, Fin.sum_univ_three, ← add_mul, ← add_mul, h3, bernoulliFactor,
      Nat.factorial_succ (2 * p + 1)]
    push_cast
    rw [show 2 * p + 1 + 1 = 2 * (p + 1) by ring, (even_two_mul (p + 1)).neg_one_pow]
    field_simp

/-- **The numbers of the leg solve the loop equations of the curve.** -/
theorem isLoopSolution_legNumber (F : ℂ) :
    IsLoopSolution (frameSeries F) (legNumber F) :=
  isLoopSolution_hodgeExp _ ((flowCoeff_legWeights F).symm ▸ isExpSeries_frameSeries F)

/-- **The numbers of the leg are triple Hodge integrals**, the classes above the genus
vanishing. -/
theorem hodgeNumber_legWeights
    (h : ∀ g i d, g < i → hodgeNumber g d (MvPolynomial.X i : MvPolynomial ℕ ℚ) = 0)
    {F : ℂ} (hF : F ≠ 0) (hF1 : F ≠ 1) (g : ℕ) (d : Multiset ℕ) :
    hodgeNumber g d (∏ i, dualHodgePolynomial g (legWeights F i)) =
      (∏ i, legWeights F i) ^ g * legNumber F g d := by
  have hD := curveScale_ne_zero hF hF1
  have hne : ∀ i, legWeights F i ≠ 0 := fun i => by
    fin_cases i <;> simp [legWeights, hD, hF, sub_ne_zero.2 hF1.symm]
  rcases le_or_gt (d.sum + 3) (3 * g + Multiset.card d) with hd | hd
  · rw [hodgeNumber_prod_dualHodgePolynomial_eq_taylorPart h Finset.univ
      (fun i _ => mul_inv_cancel₀ (hne i)) g d
      (M := 3 * g + Multiset.card d - d.sum - 3) (by omega), legNumber]
    simp [chNumber]
  · rw [← mul_one (∏ i, dualHodgePolynomial g (legWeights F i)), mul_comm _ (1 : MvPolynomial ℕ ℂ),
      hodgeNumber_mul_eq_zero g d (MvPolynomial.isWeightedHomogeneous_one ℂ (id : ℕ → ℕ))
        (by omega)]
    have h0 : legNumber F g d = 0 := by
      by_contra hne'
      have := (isLoopSolution_legNumber F).bound g d hne'
      omega
    rw [h0, mul_zero]

end TopologicalVertex.OneLeg
