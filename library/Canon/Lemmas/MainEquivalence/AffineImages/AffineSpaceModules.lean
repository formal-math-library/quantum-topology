import Canon.Lemmas.MainEquivalence.AffineImages.ExactDimension
import Canon.Lemmas.MainEquivalence.AffineImages.NoetherianOperators
import Canon.Lemmas.MainEquivalence.AffineImages.PolynomialModules
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.InverseImageComp

/-!
# Inverse images of modules over the operators to an affine space

Let `S` be a polynomial ring in `d` variables over a smooth algebra `R` over a field of
characteristic zero.  The inverse image of a module over the operators of `R` to `S` has an
injective dimension larger by at most `d`.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.hasInjectiveDimensionLT_inverseImage`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.SmoothCrystals

namespace SatakeTheory.CoarseFunctor.Joint

attribute [local instance] functionsModule

section Equivalence

variable {k R S : Type u} [Field k] [CommRing R] [Algebra k R] [Algebra.Smooth k R] [CommRing S]
  [Algebra k S] [Algebra R S] [IsScalarTower k R S]

/-- The inverse image along an isomorphism of algebras is an equivalence. -/
theorem isEquivalence_inverseImage (h : Function.Bijective (algebraMap R S)) :
    (inverseImage k R S).IsEquivalence := by
  let e : R ≃ₐ[k] S := AlgEquiv.ofBijective (IsScalarTower.toAlgHom k R S) h
  have : Algebra.Smooth k S := .of_equiv e
  let := e.symm.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower k S R := IsScalarTower.of_algebraMap_eq fun r => (e.symm.commutes r).symm
  have : IsScalarTower R S R := IsScalarTower.of_algebraMap_eq fun r => (e.symm_apply_apply r).symm
  have : IsScalarTower S R S := IsScalarTower.of_algebraMap_eq fun r => (e.apply_symm_apply r).symm
  exact (CategoryTheory.Equivalence.mk (inverseImage k R S) (inverseImage k S R)
    (inverseImageCompIso k R S R ≪≫ inverseImageSelfIso k R).symm
    (inverseImageCompIso k S R S ≪≫ inverseImageSelfIso k S)).isEquivalence_functor

/-- The inverse image along an isomorphism keeps injective dimensions. -/
theorem hasInjectiveDimensionLT_inverseImage_of_bijective (h : Function.Bijective (algebraMap R S))
    (n : ℕ) (M : ModuleCat.{u} (differentialOperators k R)) [HasInjectiveDimensionLT M (n + 1)] :
    HasInjectiveDimensionLT ((inverseImage k R S).obj M) (n + 1) := by
  have := isEquivalence_inverseImage (k := k) h
  refine (inverseImage k R S).hasInjectiveDimensionLT_obj (d := 0) (fun I hI => ?_) n M
  have : Injective ((inverseImage k R S).obj I) :=
    ((inverseImage k R S).asEquivalence.map_injective_iff I).2 hI
  infer_instance

end Equivalence

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] [Algebra.Smooth k R]

/-- The injective dimension of the inverse image to a line grows by at most one. -/
theorem hasInjectiveDimensionLT_inverseImage_polynomial (n : ℕ)
    (M : ModuleCat.{u} (differentialOperators k R)) [HasInjectiveDimensionLT M (n + 1)] :
    HasInjectiveDimensionLT ((inverseImage k R (Polynomial R)).obj M) (n + 1 + 1) := by
  have : IsNoetherianRing (differentialOperators k R) :=
    Spencer.isNoetherianRing_differentialOperators
  obtain ⟨_, _⟩ := preservesFiniteLimits_colimits_inverseImage (k := k) (R := R)
    (S := Polynomial R)
  exact (inverseImage k R (Polynomial R)).hasInjectiveDimensionLT_obj (d := 1)
    (fun I hI => hasInjectiveDimensionLT_two_inverseImage I) n M

variable {S : Type u} [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S]

/-- **Injective dimension of inverse images to an affine space**: it grows by at most the number of
variables. -/
theorem hasInjectiveDimensionLT_inverseImage {d : ℕ} (e : MvPolynomial (Fin d) R ≃ₐ[R] S) (n : ℕ)
    (M : ModuleCat.{u} (differentialOperators k R)) [HasInjectiveDimensionLT M (n + 1)] :
    HasInjectiveDimensionLT ((inverseImage k R S).obj M) (n + d + 1) := by
  induction d generalizing S with
  | zero =>
    let f : R ≃ₐ[R] S := (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).symm.trans e
    have h : ⇑(algebraMap R S) = f := funext fun r => (f.commutes r).symm
    exact hasInjectiveDimensionLT_inverseImage_of_bijective (h ▸ f.bijective) n M
  | succ d ih =>
    let R' := MvPolynomial (Fin d) R
    have : Algebra.Smooth R R' := {}
    have : Algebra.Smooth k R' := .comp k R R'
    let T := Polynomial R'
    have : Algebra.Smooth R' T := {}
    have : Algebra.Smooth k T := .comp k R' T
    let f : T ≃ₐ[R] S := (MvPolynomial.finSuccEquiv R d).symm.trans e
    let := f.toAlgHom.toRingHom.toAlgebra
    have : IsScalarTower R T S := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
    have : IsScalarTower k T S := IsScalarTower.of_algebraMap_eq fun r => by
      rw [IsScalarTower.algebraMap_apply k R S, IsScalarTower.algebraMap_apply k R T,
        ← IsScalarTower.algebraMap_apply R T S]
    have h₁ : HasInjectiveDimensionLT ((inverseImage k R R').obj M) (n + d + 1) :=
      ih AlgEquiv.refl
    have h₂ : HasInjectiveDimensionLT ((inverseImage k R' T).obj ((inverseImage k R R').obj M))
        (n + d + 1 + 1) := hasInjectiveDimensionLT_inverseImage_polynomial (n + d) _
    have h₃ : HasInjectiveDimensionLT ((inverseImage k R T).obj M) (n + d + 1 + 1) :=
      have : HasInjectiveDimensionLT ((inverseImage k R R' ⋙ inverseImage k R' T).obj M)
        (n + d + 1 + 1) := h₂
      hasInjectiveDimensionLT_of_iso ((inverseImageCompIso k R R' T).app M) _
    have h₄ : HasInjectiveDimensionLT ((inverseImage k T S).obj ((inverseImage k R T).obj M))
        (n + d + 1 + 1) :=
      hasInjectiveDimensionLT_inverseImage_of_bijective f.bijective (n + d + 1) _
    have : HasInjectiveDimensionLT ((inverseImage k R T ⋙ inverseImage k T S).obj M)
      (n + (d + 1) + 1) := h₄
    exact hasInjectiveDimensionLT_of_iso ((inverseImageCompIso k R T S).app M) _

end SatakeTheory.CoarseFunctor.Joint
