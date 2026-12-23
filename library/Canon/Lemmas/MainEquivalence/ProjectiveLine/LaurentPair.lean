import Canon.Lemmas.MainEquivalence.AffineImages.PolynomialOperators
import Canon.Lemmas.MainEquivalence.ProjectiveLine.ChartGenerators
import Canon.Lemmas.MainEquivalence.ProjectiveLine.ExtendedOperators
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.SmoothPowers

/-!
# The operators on the charts of the projective line

The product of an affine scheme with the projective line has two charts, the products with lines
with inverse coordinates. On their intersection the operators of the charts are related as on the
projective line.

## Main definitions

* `DerivedGeometry.IsLaurentPair`: the functions on the charts and on their intersection.
* `DerivedGeometry.IsLaurentPair.lineOperators`: the operators.

## Main result

* `DerivedGeometry.isLaurentPair_toLaurentAlg`: Laurent polynomials.
-/

noncomputable section

open CategoryTheory Polynomial

universe u

namespace DerivedGeometry

section

variable {k R B : Type*} [CommRing k] [CommRing R] [Algebra k R] [CommRing B] [Algebra k B]

/-- An algebra as the Laurent polynomials over another one: it is the localisation of the
polynomials at the variable in two ways, with inverse images of the variable. -/
structure IsLaurentPair (f₀ f₁ : R[X] →ₐ[k] B) : Prop where
  apply_C : ∀ r, f₀ (C r) = f₁ (C r)
  apply_X : f₀ X * f₁ X = 1
  away₀ : letI := f₀.toRingHom.toAlgebra; IsLocalization.Away (X : R[X]) B
  away₁ : letI := f₁.toRingHom.toAlgebra; IsLocalization.Away (X : R[X]) B

/-- The two charts can be exchanged. -/
theorem IsLaurentPair.symm {f₀ f₁ : R[X] →ₐ[k] B} (h : IsLaurentPair f₀ f₁) :
    IsLaurentPair f₁ f₀ where
  apply_C r := (h.apply_C r).symm
  apply_X := by rw [mul_comm, h.apply_X]
  away₀ := h.away₁
  away₁ := h.away₀

open LaurentPolynomial in
/-- **Laurent polynomials** with the two ways to see polynomials in them. -/
theorem isLaurentPair_toLaurentAlg : IsLaurentPair (k := k) (toLaurentAlg.restrictScalars k)
    ((invert.toAlgHom.comp toLaurentAlg : R[X] →ₐ[R] R[T;T⁻¹]).restrictScalars k) where
  apply_C r := by simp
  apply_X := by
    change toLaurent X * invert (toLaurent X) = (1 : R[T;T⁻¹])
    rw [toLaurent_X, invert_T, ← T_add, add_neg_cancel, T_zero]
  away₀ := isLocalization
  away₁ := by
    let a := (invert.toAlgHom.comp toLaurentAlg : R[X] →ₐ[R] R[T;T⁻¹]).toRingHom.toAlgebra
    exact @IsLocalization.isLocalization_of_algEquiv _ _ _ _ _ (algebraPolynomial R) _ _ a
      isLocalization (@AlgEquiv.ofRingEquiv _ _ _ _ _ _ (algebraPolynomial R) a
        (invert (R := R)).toRingEquiv fun _ => rfl)

end

namespace IsLaurentPair

variable {k R B : Type u} [Field k] [CommRing R] [Algebra k R] [CommRing B] [Algebra k B]
  {f₀ f₁ : R[X] →ₐ[k] B} (h : IsLaurentPair f₀ f₁)

include h

theorem formallyEtale : f₀.toRingHom.FormallyEtale :=
  letI := f₀.toRingHom.toAlgebra
  haveI := h.away₀
  Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (X : R[X]))

theorem mulOperator_mul_mulOperator :
    (mulOperator (f₀ X) : differentialOperators k B) * mulOperator (f₁ X) = 1 := by
  rw [← map_mul, h.apply_X, map_one]

/-- **Operators on the base** have the same extension from both charts. -/
theorem extendAlong_coefficientOperator (P : differentialOperators k R) :
    extendAlong f₀ h.formallyEtale (coefficientOperator k R P) =
      extendAlong f₁ h.symm.formallyEtale (coefficientOperator k R P) := by
  let Q := extendAlong f₁ h.symm.formallyEtale (coefficientOperator k R P)
  have hQ : Q * mulOperator (f₁ X) = mulOperator (f₁ X) * Q := by
    rw [← extendAlong_mulOperator f₁ h.symm.formallyEtale, ← map_mul, ← map_mul]
    exact congrArg _ (commute_mulOperator_X P).eq.symm
  have hQ' : Q * mulOperator (f₀ X) = mulOperator (f₀ X) * Q :=
    calc Q * mulOperator (f₀ X) =
          mulOperator (f₀ X) * (mulOperator (f₁ X) * Q) * mulOperator (f₀ X) := by
          rw [← mul_assoc, h.mulOperator_mul_mulOperator, one_mul]
      _ = mulOperator (f₀ X) * Q := by
          rw [← hQ, mul_assoc, mul_assoc, h.symm.mulOperator_mul_mulOperator, mul_one]
  refine extendAlong_eq _ fun p => ?_
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | monomial n r =>
    rw [coefficientOperator_monomial]
    induction n with
    | zero =>
      change Q.1 (f₀ (C r)) = f₀ (C (P.1 r))
      rw [h.apply_C, h.apply_C, extendAlong_apply]
      exact congrArg f₁ (coefficientOperator_monomial P 0 r)
    | succ n ih =>
      have h1 (r : R) : f₀ (monomial (n + 1) r) = f₀ X * f₀ (monomial n r) := by
        rw [← map_mul, X_mul_monomial]
      rw [h1, h1, ← ih]
      exact LinearMap.congr_fun (congrArg Subtype.val hQ') _

/-- **The derivative by the inverse coordinate.** -/
theorem extendAlong_derivativeOperator :
    extendAlong f₁ h.symm.formallyEtale (derivativeOperator k R) =
      -(extendAlong f₀ h.formallyEtale (mulOperator X) *
        extendAlong f₀ h.formallyEtale (mulOperator X) *
          extendAlong f₀ h.formallyEtale (derivativeOperator k R)) := by
  obtain ⟨D, hD⟩ : ∃ D : Derivation k B B, ∀ p, D (f₀ p) = f₀ (derivative p) := by
    let := f₀.toRingHom.toAlgebra
    have : IsScalarTower k R[X] B := .of_algebraMap_eq fun c => (f₀.commutes c).symm
    have : Algebra.FormallyEtale R[X] B := h.formallyEtale
    let D : Derivation k R[X] R[X] := derivative'.restrictScalars k
    exact SatakeTheory.exists_derivation_algebraMap (B := B) D
  have h0 : extendAlong f₀ h.formallyEtale (derivativeOperator k R) =
      ⟨(D : B →ₗ[k] B), 1, Derivation.isDifferentialOperatorLE_one _⟩ := extendAlong_eq _ hD
  have hC (r : R) : D (f₁ (C r)) = 0 := by rw [← h.apply_C, hD, derivative_C, map_zero]
  have hX : f₀ X * f₀ X * D (f₁ X) = -1 := by
    have h1 := congrArg D h.apply_X
    rw [Derivation.leibniz, D.map_one_eq_zero, hD, derivative_X, map_one, smul_eq_mul, smul_eq_mul,
      mul_one, add_eq_zero_iff_eq_neg] at h1
    rw [mul_assoc, h1, mul_neg, h.apply_X]
  rw [h0, extendAlong_mulOperator]
  refine extendAlong_eq _ fun p => ?_
  change -(f₀ X * (f₀ X * D (f₁ p))) = f₁ (derivative p)
  rw [← mul_assoc]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, ← hp, ← hq, mul_add, neg_add]
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, Derivation.leibniz, hC, Derivation.leibniz_pow,
      smul_zero, add_zero, derivative_C_mul_X_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_pow, map_natCast]
    linear_combination (-(f₁ (C r)) * n * f₁ X ^ (n - 1)) * hX

/-- **The operators on the charts** of the product with the projective line. -/
def lineOperators : LineOperators (k := k) (D := differentialOperators k R)
    (E₀ := differentialOperators k R[X]) (E₁ := differentialOperators k R[X])
    (E := differentialOperators k B) (coefficientOperator k R) (coefficientOperator k R)
    (extendAlong f₀ h.formallyEtale) (extendAlong f₁ h.symm.formallyEtale) where
  t₀ := mulOperator X
  t₁ := mulOperator X
  d₀ := derivativeOperator k R
  d₁ := derivativeOperator k R
  ψ_φ := h.extendAlong_coefficientOperator
  φ_t₀ P := (commute_mulOperator_X P).eq.symm
  φ_t₁ P := (commute_mulOperator_X P).eq.symm
  φ_d₀ P := (commute_derivativeOperator P).eq.symm
  φ_d₁ P := (commute_derivativeOperator P).eq.symm
  d_t₀ := derivativeOperator_mul
  d_t₁ := derivativeOperator_mul
  t₀_t₁ := by
    rw [extendAlong_mulOperator, extendAlong_mulOperator, h.mulOperator_mul_mulOperator]
  t₁_t₀ := by
    rw [extendAlong_mulOperator, extendAlong_mulOperator, h.symm.mulOperator_mul_mulOperator]
  ψ_d₁ := h.extendAlong_derivativeOperator

end IsLaurentPair

end DerivedGeometry

end
