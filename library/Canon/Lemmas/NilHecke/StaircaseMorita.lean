import Canon.Lemmas.NilHecke.Staircase
import Canon.Lemmas.PDG.MatrixUnitsProjective

/-!
# Equivariant maps from the staircase span to polynomials

With `U` the span of the staircase monomials, the rank one idempotents take polynomials to
symmetric multiples of one monomial, so the equivariant maps from `U` to the polynomials are the
multiplications by symmetric polynomials (`MvPolynomial.exists_symmetric_of_equivariant`).
-/

noncomputable section

open Module

namespace MvPolynomial

variable (R : Type*) [CommRing R] [IsDomain R] (n : ℕ)

variable {R n} {ι : Type*} (b : Basis ι R (restrictSupport R (staircase n)))

/-- A rank one idempotent takes every polynomial to a symmetric multiple of its vector. -/
theorem exists_symmetric_rankOne (i₀ : ι) (P : MvPolynomial (Fin (n + 1)) R) :
    ∃ s ∈ symmetricSubalgebra (Fin (n + 1)) R,
      staircaseExtension R n ((b.coord i₀).smulRight (b i₀)) P =
        s * (b i₀ : MvPolynomial (Fin (n + 1)) R) := by
  rw [← (staircaseBasis R n).sum_repr P, map_sum]
  refine ⟨∑ c, ((staircaseBasis R n).repr P c : MvPolynomial (Fin (n + 1)) R) *
    C (b.coord i₀ ⟨_, monomial_staircaseExponent_mem n c⟩), sum_mem fun c _ => ?_, ?_⟩
  · rw [← algebraMap_eq]
    exact mul_mem (Subtype.coe_prop _) (Subalgebra.algebraMap_mem _ _)
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hc := staircaseExtension_apply n ((b.coord i₀).smulRight (b i₀))
      ⟨_, monomial_staircaseExponent_mem n c⟩
    rw [staircaseBasis_apply, Subalgebra.smul_def, smul_eq_mul,
      staircaseExtension_mul_symmetric n _ _ (Subtype.coe_prop _), hc, LinearMap.smulRight_apply,
      Submodule.coe_smul, smul_eq_C_mul, mul_assoc]

/-- The equivariant maps from the staircase span to the polynomials are the multiplications by
symmetric polynomials, if the basis contains `1`. -/
theorem exists_symmetric_of_equivariant {i₀ : ι}
    (h1 : (b i₀ : MvPolynomial (Fin (n + 1)) R) = 1)
    {f : restrictSupport R (staircase n) →ₗ[R] MvPolynomial (Fin (n + 1)) R}
    (hf : ∀ e w, f (e w) = staircaseExtension R n e (f w)) :
    ∃ s ∈ symmetricSubalgebra (Fin (n + 1)) R,
      ∀ w : restrictSupport R (staircase n), f w = s * w := by
  obtain ⟨s, hs, hP⟩ := exists_symmetric_rankOne b i₀ (f (b i₀))
  rw [← hf, LinearMap.smulRight_apply, Basis.coord_apply, Basis.repr_self,
    Finsupp.single_eq_same, one_smul, h1, mul_one] at hP
  refine ⟨s, hs, fun w => ?_⟩
  have h := hf ((b.coord i₀).smulRight w) (b i₀)
  rw [LinearMap.smulRight_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same,
    one_smul, hP, show (s : MvPolynomial (Fin (n + 1)) R) = s * b i₀ by rw [h1, mul_one],
    staircaseExtension_mul_symmetric n _ s hs, staircaseExtension_apply] at h
  simpa using h

end MvPolynomial
