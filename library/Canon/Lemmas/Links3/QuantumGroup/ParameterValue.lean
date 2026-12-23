import Canon.Lemmas.QuantumGroup.UhTensorRep
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Laurent polynomials in the parameter of the `h`-adic quantum group

* `QuantumGroup.UhB.laurentValue`: the value at `v = e^{t h}` of a Laurent polynomial over `ℤ`.
* `QuantumGroup.UhB.laurentValue_injective`: different Laurent polynomials have different values.
-/

open PowerSeries

namespace QuantumGroup.UhB

/-- The value at the parameter `v = e^{t h}` of a Laurent polynomial with integral
coefficients. -/
noncomputable def laurentValue (k : Type*) [CommRing k] [Algebra ℚ k] (t : k⟦X⟧) :
    LaurentPolynomial ℤ →+* k⟦X⟧ :=
  LaurentPolynomial.eval₂ (Int.castRingHom k⟦X⟧) (q k t)

/-- If the constant term of `t` is not zero, different Laurent polynomials over `ℤ` have different
values at `v = e^{t h}`. -/
theorem laurentValue_injective {K : Type*} [Field K] [Algebra ℚ K] {t : K⟦X⟧}
    (ht : constantCoeff t ≠ 0) : Function.Injective (laurentValue K t) := by
  have : CharZero K := algebraRat.charZero K
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  obtain ⟨n, P, hP⟩ := p.exists_T_pow
  by_contra hne
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [map_zero] at hP
    have h := congrArg (· * LaurentPolynomial.T (-n : ℤ)) hP
    simp only [zero_mul, mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel,
      LaurentPolynomial.T_zero, mul_one] at h
    exact hne h.symm
  have hv : Polynomial.aeval (q K t : K⟦X⟧) P = 0 := by
    have h := congrArg (laurentValue K t) hP
    rw [map_mul, hp, zero_mul] at h
    rw [← h, laurentValue, LaurentPolynomial.eval₂_toLaurent, Polynomial.aeval_def]
    congr 1
    exact Subsingleton.elim _ _
  obtain ⟨R, hR, hdvd⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP0 1
  rw [hR, map_mul, map_pow, mul_eq_zero] at hv
  rcases hv with hv | hv
  · have h := congrArg (coeff 1) (eq_zero_of_pow_eq_zero hv)
    have h1 : coeff 1 (q K t : K⟦X⟧) = constantCoeff t := by
      simpa using coeff_one_q_zpow t 1
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_one, map_sub, h1, coeff_one,
      if_neg one_ne_zero, sub_zero, map_zero] at h
    exact ht h
  · have h := congrArg constantCoeff hv
    have h1 : constantCoeff (q K t : K⟦X⟧) = 1 := by simpa using constantCoeff_q_zpow K t 1
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, h1] at h
    refine hdvd (Polynomial.dvd_iff_isRoot.2 ?_)
    rw [Polynomial.eval₂_at_one, eq_intCast, map_zero] at h
    exact_mod_cast h

end QuantumGroup.UhB
