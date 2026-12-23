import Canon.Lemmas.MainEquivalence.ProjectiveLine.ComplementPrimes
import Canon.Lemmas.MainEquivalence.ProjectiveLine.LaurentSections
import Canon.Lemmas.MainEquivalence.ProjectiveLine.Proofs.LinePresentation
import Canon.Lemmas.MainEquivalence.Punctured.Proofs.Homotopy

/-!
# Complements of inverse images along the projective line

Inverse image of crystals to a line is fully faithful. So the maps from the inverse image of the
free crystal along a projective line to a complement of the inverse image of a crystal have the
characteristic variety of this crystal, two degrees lower.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.bijective_inverse_specMap_C`: inverse images to lines.
* `SatakeTheory.CoarseFunctor.Joint.exists_isPuncturedPullback`: those to punctured lines.
* `SatakeTheory.CoarseFunctor.Joint.primes_eq_of_isComplement_inverse`: complements.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry LaurentPolynomial Polynomial
open scoped TensorProduct

namespace SatakeTheory.CoarseFunctor.Joint

attribute [local instance] commShiftHoPull

variable {k : Type u} [Field k] [CharZero k] {R : Type u} [CommRing R] [Algebra k R]

/-- **Inverse image to a line** is fully faithful. -/
theorem bijective_inverse_specMap_C (X Y : AffineCrystals k R) : Function.Bijective
    fun φ : X ⟶ Y => (inverse (pointsMap (specMap (CAlgHom (R := k) (A := R))))).map φ :=
  MainEquivalence.bijective_algHomPullback_polynomial X Y

variable {W : Over (Spec (CommRingCat.of k))} {p : W ⟶ spec k R} {i j : spec k R[X] ⟶ W}

/-- The same for the charts of a projective line. -/
theorem bijective_inverse_map_map (hi : i ≫ p = specMap CAlgHom) (X Y : AffineCrystals k R) :
    Function.Bijective fun φ : X ⟶ Y =>
      (inverse (pointsMap i)).map ((inverse (pointsMap p)).map φ) := by
  have h : inverse (pointsMap (specMap CAlgHom)) =
      inverse (pointsMap p) ⋙ inverse (pointsMap i) := by
    rw [← inverse_comp, ← Functor.map_comp, hi]
  have h1 := bijective_inverse_specMap_C X Y
  rw [h] at h1
  exact h1

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] [Algebra.Smooth k R]
  [Algebra.Smooth k R[T;T⁻¹]] {f₀ f₁ : R[X] →ₐ[k] R[T;T⁻¹]} (h : IsLaurentPair f₀ f₁)
  (hf : ∀ p, f₀ p = toLaurent p)

include h hf in
/-- **Inverse image to a punctured line** on sections. -/
theorem exists_isPuncturedPullback {Q : AffineCrystals k R ⥤ AffineCrystals k R[T;T⁻¹]}
    [Q.CommShift ℤ] [Q.Additive] [Q.Linear k]
    (hQ : Q = inverse (pointsMap (specMap (f₀.comp CAlgHom)))) :
    ∃ (u : ∀ M, (sectionModule k R).obj M →+ (sectionModule k R[T;T⁻¹]).obj (Q.obj M))
      (φ : differentialOperators k R →ₐ[k] differentialOperators k R[T;T⁻¹])
      (d s : differentialOperators k R[T;T⁻¹])
      (δ : Q.obj (freeCrystal k R) ⟶ (freeCrystal k R[T;T⁻¹])⟦(1 : ℤ)⟧)
      (_ : Pretriangulated.IsDerivationTriangle φ
        ((isFreeGenerator_crystalUnit k R[T;T⁻¹]).action (k := k))
        (Q.mapRight ((isFreeGenerator_crystalUnit k R).action (k := k))) d
        ((isFreeGenerator_crystalUnit k R[T;T⁻¹]).lift (u _ (crystalUnit k R))) δ),
      (∀ {M M' : AffineCrystals k R} (f : M ⟶ M') m,
        ((sectionModule k R[T;T⁻¹]).map (Q.map f)).hom (u M m) =
          u M' (((sectionModule k R).map f).hom m)) ∧
        (∀ P, φ P * s = s * φ P) ∧ ∀ M, IsPuncturedPullback d s (u M) := by
  let f : R →ₐ[k] R[T;T⁻¹] := f₀.comp CAlgHom
  have hfl : f.toRingHom.Flat := by
    have hC : (C : R →+* R[X]).Flat :=
      (RingHom.flat_algebraMap_iff (R := R) (S := R[X])).2 inferInstance
    have h₀ : f₀.toRingHom.Flat :=
      letI := f₀.toRingHom.toAlgebra
      haveI := h.away₀
      IsLocalization.flat R[T;T⁻¹] (Submonoid.powers (X : R[X]))
    exact hC.comp h₀
  have ε := nonempty_sectionModule_iso f hfl
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k R R[T;T⁻¹] := .of_algebraMap_eq fun a => (f.commutes a).symm
  change Nonempty (_ ≅ inverse (pointsMap (specMap f)) ⋙ _) at ε
  rw [← hQ] at ε
  obtain ⟨ε⟩ := ε
  let φ := (extendAlong f₀ h.formallyEtale).comp (coefficientOperator k R)
  have hφ (P : differentialOperators k R) (a : R) :
      (φ P).1 (algebraMap R R[T;T⁻¹] a) = algebraMap R R[T;T⁻¹] (P.1 a) :=
    (extendAlong_apply f₀ h.formallyEtale _ _).trans
      (congrArg f₀ (coefficientOperator_monomial P 0 a))
  have hz := isHorizontal_pullbackSection ε (isFreeGenerator_crystalUnit k R) hφ
    h.forall_apply_eq_zero_iff
  obtain ⟨δ, T⟩ := (isFreeGenerator_crystalUnit k R[T;T⁻¹]).exists_isDerivationTriangle hz
    (fun P => by
      have h1 := congrArg (extendAlong f₀ h.formallyEtale) (commute_derivativeOperator P).eq
      rw [map_mul, map_mul] at h1
      exact h1.symm) h.isGenerated_lineOperators.eq_zero_of_mul_right.2
  refine ⟨pullbackSection ε, φ, _, mulOperator (f₁ X), δ, T, map_pullbackSection ε, fun P => ?_,
    fun M => ?_⟩
  · have h1 := congrArg (extendAlong f₁ h.symm.formallyEtale) (commute_mulOperator_X P).eq
    rw [map_mul, map_mul, extendAlong_mulOperator, ← h.extendAlong_coefficientOperator] at h1
    exact h1.symm
  · exact (isPuncturedPullback_laurent h hf
      (fun r => (hf (C r)).trans (toLaurent_C r)) _).comp (bijective_hom_app ε M)

variable (hi : i ≫ p = specMap CAlgHom) (hj : j ≫ p = specMap CAlgHom)
  (P : Triangulated.GluedPair (inverse (pointsMap i)) (inverse (pointsMap j))
    (inverse (pointsMap (specMap f₀))) (inverse (pointsMap (specMap f₁))))
  [(inverse (pointsMap i)).IsLeftAdjoint] [(inverse (pointsMap j)).IsLeftAdjoint]
  {A : Type*} [Ring A] [Algebra k A] {G : Crystals ((Scheme.schemePoints (CommRingCat.of k)).obj W)}
  {N : AffineCrystals k R} {η : G ⟶ (inverse (pointsMap p)).obj N}
  (hη : (inverse (pointsMap p)).IsComplement η) {α : A →ₐ[k] End G} {β : A →ₐ[k] End N}
  (hα : ∀ a, α a ≫ η = η ≫ (inverse (pointsMap p)).map (β a))

include h hf hi hj P hη hα in
/-- **Covectors of a complement** of an inverse image along the projective line: they are those of
the crystal, two degrees lower. -/
theorem primes_eq_of_isComplement_inverse {B : Type*} [CommRing B] [IsNoetherianRing B] {m : ℕ}
    (Φ : DifferentialFrame B (A ⊗[k] differentialOperators k R) m) :
    ActionHom.primes (D := differentialOperators k R) Φ (isFreeGenerator_crystalUnit k R).action β =
      ActionHom.primes (D := differentialOperators k R) Φ
        ((inverse (pointsMap p)).mapRight (D := differentialOperators k R)
          (isFreeGenerator_crystalUnit k R).action) (translateAction (translateAction α 1) 1) := by
  let Q := inverse (pointsMap p) ⋙ inverse (pointsMap i) ⋙ inverse (pointsMap (specMap f₀))
  have hQ : Q = inverse (pointsMap (specMap (f₀.comp CAlgHom))) := by
    have h1 : Q = inverse (pointsMap (specMap f₀) ≫ pointsMap i ≫ pointsMap p) := by
      rw [inverse_comp, inverse_comp]
      rfl
    rw [h1, ← Functor.map_comp, ← Functor.map_comp, hi, specMap_comp]
  obtain ⟨u, φ, d, s, δ, T, hu, hs, hd⟩ := exists_isPuncturedPullback h hf hQ
  have : (inverse (pointsMap i)).IsTriangulated := isTriangulated_hoPull _
  have : (inverse (pointsMap j)).IsTriangulated := isTriangulated_hoPull _
  exact primes_eq_of_isComplement P (isFreeGenerator_crystalUnit k R)
    (isFreeGenerator_crystalUnit k R[T;T⁻¹]) u hu T hs hd
    (fun M => (bijective_inverse_map_map hi _ M).2) (fun M => (bijective_inverse_map_map hj _ M).2)
    hη hα Φ

end SatakeTheory.CoarseFunctor.Joint

end
