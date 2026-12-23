import Canon.Lemmas.StatementNotions.EtaleCohomology.Purity.Coordinate
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.FinitePresentation

/-!
# A criterion for smooth coordinates

## Main results

* `EtaleCohomology.IsSmoothCoordinate.of_lift`: a function with a lifting property up to units is a
  smooth coordinate.
-/

universe u

open Polynomial LaurentPolynomial

noncomputable section

namespace StatementNotions.EtaleCohomology

/-- Maps from Laurent polynomials agree, if they do on the constants and the variable. -/
theorem laurentPolynomial_ringHom_ext {R B : Type*} [CommRing R] [CommRing B]
    {φ ψ : R[T;T⁻¹] →+* B} (h : ∀ r, φ (LaurentPolynomial.C r) = ψ (LaurentPolynomial.C r))
    (h' : φ (T 1) = ψ (T 1)) : φ = ψ := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (X : R[X]))
    (Polynomial.ringHom_ext (fun r ↦ ?_) ?_)
  · simpa using h r
  · simpa using h'

/-- A function is a smooth coordinate, if it has a lifting property up to units. -/
theorem IsSmoothCoordinate.of_lift {F R : Type u} [Field F] [CommRing R] [Algebra F R]
    [Algebra.FiniteType F R] (c : R) (h : ∀ (B : Type u) [CommRing B] [Algebra F B] (I : Ideal B),
      I ^ 2 = ⊥ → ∀ (f : R →ₐ[F] B ⧸ I) (t : (B ⧸ I)ˣ) (b : B), t * f c = Ideal.Quotient.mk I b →
        ∃ (f' : R →ₐ[F] B) (t' : Bˣ), (Ideal.Quotient.mkₐ F I).comp f' = f ∧
          Ideal.Quotient.mk I t' = t ∧ t' * f' c = b) : IsSmoothCoordinate F c := by
  let u : F[X] →ₐ[F] R[T;T⁻¹] := Polynomial.aeval (T 1 * LaurentPolynomial.C c)
  let : Algebra F[X] R[T;T⁻¹] := u.toRingHom.toAlgebra
  have hu (a : F) : u (Polynomial.C a) = LaurentPolynomial.C (algebraMap F R a) :=
    u.commutes a
  have hX : u X = T 1 * LaurentPolynomial.C c := Polynomial.aeval_X _
  have : IsScalarTower F F[X] R[T;T⁻¹] := .of_algHom u
  have : IsScalarTower F R R[T;T⁻¹] := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.FiniteType F R[T;T⁻¹] := .trans (S := R) inferInstance
    (inferInstanceAs (Algebra.FiniteType R (AddMonoidAlgebra R ℤ)))
  have := Algebra.FiniteType.of_restrictScalars_finiteType F F[X] R[T;T⁻¹]
  let T' : R[T;T⁻¹]ˣ := ⟨T 1, T (-1), by rw [← T_add, add_neg_cancel, T_zero],
    by rw [← T_add, neg_add_cancel, T_zero]⟩
  refine ⟨R[T;T⁻¹], inferInstance, inferInstance, inferInstance,
    { LaurentPolynomial.eval₂ (RingHom.id R) 1 with
      commutes' r := LaurentPolynomial.eval₂_C _ _ r }, ⟨.of_comp_surjective ?_,
        Algebra.FinitePresentation.of_finiteType.1 inferInstance⟩, hu, ?_, ?_⟩
  · intro B _ _ I hI φ
    let : Algebra F B := Algebra.compHom B (algebraMap F F[X])
    let f : R →ₐ[F] B ⧸ I := ⟨φ.toRingHom.comp LaurentPolynomial.C, fun a ↦
      (congrArg φ (hu a)).symm.trans (φ.commutes (Polynomial.C a))⟩
    obtain ⟨f', t', h₁, h₂, h₃⟩ := h B I hI f (Units.map φ.toRingHom.toMonoidHom T')
      (algebraMap F[X] B X) ((map_mul φ _ _).symm.trans ((congrArg φ hX).symm.trans (φ.commutes X)))
    let e := LaurentPolynomial.eval₂ f'.toRingHom t'
    have h₄ : e.comp u.toRingHom = algebraMap F[X] B := by
      refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
      · exact (congrArg _ (hu a)).trans ((LaurentPolynomial.eval₂_C _ _ _).trans (f'.commutes a))
      · refine (congrArg e hX).trans ((map_mul e _ _).trans ?_)
        rw [eval₂_T, LaurentPolynomial.eval₂_C, zpow_one]
        exact h₃
    refine ⟨⟨e, fun p ↦ congr($h₄ p)⟩,
      AlgHom.coe_ringHom_injective (laurentPolynomial_ringHom_ext (fun r ↦ ?_) ?_)⟩
    · exact (congrArg (Ideal.Quotient.mk I) (LaurentPolynomial.eval₂_C _ _ _)).trans congr($h₁ r)
    · refine (congrArg (Ideal.Quotient.mk I) (eval₂_T _ _ _)).trans ?_
      rw [zpow_one]
      exact h₂
  · exact ⟨T', (mul_comm _ _).trans hX.symm⟩
  · refine (congrArg (LaurentPolynomial.eval₂ (RingHom.id R) 1) hX).trans ?_
    rw [map_mul, eval₂_T, LaurentPolynomial.eval₂_C]
    simp

end StatementNotions.EtaleCohomology
