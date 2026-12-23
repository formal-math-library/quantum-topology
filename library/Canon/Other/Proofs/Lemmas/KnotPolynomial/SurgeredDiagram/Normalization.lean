import Canon.Other.Proofs.KnotPolynomial.MelvinMorton
import Canon.Other.Proofs.Lemmas.KnotPolynomial.LaurentSpan
import Canon.Other.Proofs.Manifold.Casson.SecondDerivative

/-!
# The second derivative at one of a normalised Laurent polynomial

For a Laurent polynomial associated to a symmetric one with value one, the second derivative at
one of the latter is a function of the expansion of the former at one to second order, whichever
multiple is taken.

## Main results

* `Canon.secondDerivAtOne_eq_two_mul_coeff`
* `Canon.secondDerivAtOne_of_associated`
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (C T invert eval₂)
open PowerSeries (coeff constantCoeff)
open Canon.KnotPolynomial (qSubOneExpansion)

namespace Canon

/-- The expansion of a power of the variable to second order. -/
lemma coeff_qSubOneExpansion_T (z : ℤ) :
    coeff 0 (qSubOneExpansion (T z)) = 1 ∧ coeff 1 (qSubOneExpansion (T z)) = z ∧
      2 * coeff 2 (qSubOneExpansion (T z)) = z * (z - 1) := by
  have hT : qSubOneExpansion (T 1) = 1 + PowerSeries.X := by
    simp [qSubOneExpansion, KnotPolynomial.oneAddX]
  induction z with
  | zero => simp
  | succ n ih =>
    have e : qSubOneExpansion (T ((n : ℤ) + 1)) =
        qSubOneExpansion (T n) * (1 + PowerSeries.X) := by
      rw [LaurentPolynomial.T_add, map_mul, hT]
    rw [e, mul_add, mul_one]
    simp only [map_add, PowerSeries.coeff_zero_mul_X, PowerSeries.coeff_succ_mul_X]
    obtain ⟨h0, h1, h2⟩ := ih
    refine ⟨by linarith, by linarith, by linarith⟩
  | pred n ih =>
    have e : qSubOneExpansion (T (-(n : ℤ))) =
        qSubOneExpansion (T (-(n : ℤ) - 1)) * (1 + PowerSeries.X) := by
      rw [← hT, ← map_mul, ← LaurentPolynomial.T_add, sub_add_cancel]
    rw [e, mul_add, mul_one] at ih
    simp only [map_add, PowerSeries.coeff_zero_mul_X, PowerSeries.coeff_succ_mul_X] at ih
    obtain ⟨h0, h1, h2⟩ := ih
    refine ⟨by linarith, by linarith, by linarith⟩

/-- The constant term of the expansion at one is the value at one. -/
lemma coeff_zero_qSubOneExpansion (p : ℤ[T;T⁻¹]) :
    coeff 0 (qSubOneExpansion p) = eval₂ (RingHom.id ℤ) (1 : ℤˣ) p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n a =>
    rw [map_mul, eq_intCast C a, map_intCast, ← zsmul_eq_mul, map_zsmul,
      (coeff_qSubOneExpansion_T n).1]
    simp

/-- The second derivative at one is twice the second coefficient of the expansion at one. -/
theorem secondDerivAtOne_eq_two_mul_coeff (p : ℤ[T;T⁻¹]) :
    secondDerivAtOne p = 2 * coeff 2 (qSubOneExpansion p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, mul_add, ← hp, ← hq]
    simp only [secondDerivAtOne, AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index (fun _ _ => by simp) fun _ _ _ _ => by ring
  | C_mul_T n a =>
    rw [secondDerivAtOne, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.sum_single_index (by simp), LaurentPolynomial.single_eq_C_mul_T, map_mul,
      eq_intCast C a, map_intCast, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul,
      ← (coeff_qSubOneExpansion_T n).2.2]
    push_cast
    ring

/-- The inversion of the variable reverses the first coefficient of the expansion at one. -/
lemma coeff_one_qSubOneExpansion_invert (p : ℤ[T;T⁻¹]) :
    coeff 1 (qSubOneExpansion (invert p)) = -coeff 1 (qSubOneExpansion p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | C_mul_T n a =>
    simp only [LaurentPolynomial.invert_T, eq_intCast C a,
      ← zsmul_eq_mul, map_zsmul, (coeff_qSubOneExpansion_T _).2.1]
    simp

/-- A symmetric Laurent polynomial has no first order term at one. -/
lemma coeff_one_of_invert_eq {p : ℤ[T;T⁻¹]} (h : invert p = p) :
    coeff 1 (qSubOneExpansion p) = 0 := by
  have := coeff_one_qSubOneExpansion_invert p
  rw [h] at this
  linarith

/-- The second derivative at one of a symmetric associate with value one, from the expansion of any
Laurent polynomial at one to second order. -/
theorem secondDerivAtOne_of_associated {p Δ : ℤ[T;T⁻¹]} (h : Associated p Δ)
    (hsym : invert Δ = Δ) (hone : eval₂ (RingHom.id ℤ) (1 : ℤˣ) Δ = 1) :
    secondDerivAtOne Δ = 2 * coeff 0 (qSubOneExpansion p) * coeff 2 (qSubOneExpansion p) -
      coeff 1 (qSubOneExpansion p) ^ 2 +
        coeff 0 (qSubOneExpansion p) * coeff 1 (qSubOneExpansion p) := by
  obtain ⟨u, hu⟩ := h.symm
  obtain ⟨r, n, hr, hrn⟩ := exists_eq_C_mul_T_of_isUnit u.isUnit
  rw [hrn] at hu
  have hr2 : r * r = 1 := Int.isUnit_mul_self hr
  obtain ⟨hT0, hT1, hT2⟩ := coeff_qSubOneExpansion_T n
  have hc : ∀ k, coeff k (qSubOneExpansion p) =
      r * coeff k (qSubOneExpansion Δ * qSubOneExpansion (T n)) := fun k => by
    rw [← hu, mul_left_comm, map_mul, eq_intCast C r, map_intCast, ← zsmul_eq_mul, map_zsmul,
      zsmul_eq_mul, map_mul]
    simp
  have h0 : coeff 0 (qSubOneExpansion Δ) = 1 := (coeff_zero_qSubOneExpansion Δ).trans hone
  have h1 := coeff_one_of_invert_eq hsym
  rw [secondDerivAtOne_eq_two_mul_coeff, hc 0, hc 1, hc 2]
  simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton, h0, h1, hT0, hT1]
  linear_combination
    (2 * coeff 2 (qSubOneExpansion Δ) + 2 * coeff 2 (qSubOneExpansion (T n)) - n ^ 2 + n) *
      (-hr2) - hT2

end Canon

end
