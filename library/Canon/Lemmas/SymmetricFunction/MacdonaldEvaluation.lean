/-
The principal specialisation is determined by its values at the Macdonald functions.
-/
import Canon.Lemmas.FurtherTheory.EllipticHall.MacdonaldBasis
import Canon.Lemmas.FurtherTheory.EllipticHall.PrincipalValue
import Canon.Lemmas.SymmetricFunction.PrincipalSpecialization

/-!
# Macdonald's evaluation map

For independent parameters the Macdonald functions are a basis, so a linear map is given by its
values at them.  Morton and Samuelson define the evaluation map in this way; it is the principal
specialisation.

## Main results

* `SymmetricFunction.principalSpecialization_macdonald`: the value at a Macdonald function.
* `SymmetricFunction.eq_principalSpecialization_iff`: the only linear map with these values.
-/

noncomputable section

namespace SymmetricFunction

variable {K : Type*} [Field K] [CharZero K] {q t : K} {R : Type*} [CommRing R] [Algebra K R]

/-- The value of the principal specialisation at the Macdonald function of a diagram: the product
of `(t^l' - u q^a') / (1 - q^a t^(l + 1))` over the boxes, with the arm `a`, the leg `l`, the
coarm `a'` and the coleg `l'` of a box. -/
theorem principalSpecialization_macdonald (hqt : AlgebraicIndependent ℚ ![q, t])
    {μ : YoungDiagram} {P : MvPolynomial ℕ K} (hP : IsMacdonaldFunction q t μ P) (u : R) :
    principalSpecialization t u P =
      ∏ b ∈ μ.cells, (algebraMap K R (t ^ b.1) - u * algebraMap K R (q ^ b.2)) *
        algebraMap K R (1 - q ^ (μ.rowLen b.1 - b.2 - 1) * t ^ (μ.colLen b.2 - b.1))⁻¹ := by
  have hne := FurtherTheory.integralFormFactor_ne_zero hqt μ
  have h := congrArg (Polynomial.aeval u) (FurtherTheory.principalSpecialization_macdonald hqt hP)
  rw [map_mul, ← principalSpecialization_eq_aeval, Polynomial.aeval_C, map_prod] at h
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_inv_distrib]
  change _ = _ * algebraMap K R (integralFormFactor q t μ)⁻¹
  rw [← one_mul (principalSpecialization t u P), ← map_one (algebraMap K R),
    ← inv_mul_cancel₀ hne, map_mul, mul_assoc, h, mul_comm]
  refine congrArg (· * _) (Finset.prod_congr rfl fun b _ => ?_)
  simp [mul_comm]

/-- **The evaluation map of Morton and Samuelson is the principal specialisation**: for independent
parameters it is the only linear map with the value of
`SymmetricFunction.principalSpecialization_macdonald` at every Macdonald function. -/
theorem eq_principalSpecialization_iff (hqt : AlgebraicIndependent ℚ ![q, t]) (u : R)
    (ev : MvPolynomial ℕ K →ₗ[K] R) :
    ev = (principalSpecialization t u).toLinearMap ↔
      ∀ (μ : YoungDiagram) (P : MvPolynomial ℕ K), IsMacdonaldFunction q t μ P →
        ev P = ∏ b ∈ μ.cells, (algebraMap K R (t ^ b.1) - u * algebraMap K R (q ^ b.2)) *
          algebraMap K R (1 - q ^ (μ.rowLen b.1 - b.2 - 1) * t ^ (μ.colLen b.2 - b.1))⁻¹ := by
  refine ⟨?_, fun h => LinearMap.ext_on (FurtherTheory.span_isMacdonaldFunction hqt) ?_⟩
  · rintro rfl μ P hP
    exact principalSpecialization_macdonald hqt hP u
  · rintro P ⟨μ, hP⟩
    exact (h μ P hP).trans (principalSpecialization_macdonald hqt hP u).symm

end SymmetricFunction

end
