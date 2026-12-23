import Canon.Lemmas.InfinityCat.MappingClassesPoint
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.DirectImage
import Canon.Lemmas.MainEquivalence.Punctured.Contraction
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.LineInvariance

/-!
# Inverse images of modules over the operators are invariant under homotopy

Inverse image of complexes of modules over the operators to one more variable is fully faithful, as
it is for crystals. So it is along every map of smooth affine schemes that contracts to its target.

## Main results

* `SatakeTheory.MainEquivalence.full_and_faithful_derivedPullback_polynomial`: one free variable.
* `SatakeTheory.MainEquivalence.full_and_faithful_derivedPullback_of_contraction`: contractions.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack SSet
open SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]

variable (k A) in
/-- Polynomials over a smooth algebra are smooth. -/
theorem smooth_polynomial [Algebra.Smooth k A] : Algebra.Smooth k (Polynomial A) :=
  have : Algebra.Smooth A (Polynomial A) := {}
  Algebra.Smooth.comp k A (Polynomial A)

section Composites

variable [Algebra.Smooth k A] {B B' C : Type u} [CommRing B] [Algebra k B] [Algebra.Smooth k B]
  [CommRing B'] [Algebra k B'] [Algebra.Smooth k B'] [CommRing C] [Algebra k C] [Algebra.Smooth k C]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- Inverse images along composites with the same value agree. -/
theorem nonempty_derivedPullback_square {f : A →ₐ[k] B} {g : B →ₐ[k] C} {f' : A →ₐ[k] B'}
    {g' : B' →ₐ[k] C} (h : g.comp f = g'.comp f') :
    Nonempty (derivedPullback f ⋙ derivedPullback g ≅ derivedPullback f' ⋙ derivedPullback g') :=
  ⟨derivedPullbackComp f g ≪≫ eqToIso (congrArg derivedPullback h) ≪≫
    (derivedPullbackComp f' g').symm⟩

/-- Inverse images along a section and a retraction. -/
theorem nonempty_derivedPullback_retraction {f : A →ₐ[k] B} {g : B →ₐ[k] A}
    (h : g.comp f = AlgHom.id k A) : Nonempty (derivedPullback f ⋙ derivedPullback g ≅ 𝟭 _) :=
  ⟨derivedPullbackComp f g ≪≫ eqToIso (congrArg derivedPullback h) ≪≫
    (isInverseImageAlong_derivedPullback (AlgHom.id k A)).nonempty_id_iso.some⟩

end Composites

variable [CharZero k]

/-- Pullback of crystals to one more variable is bijective on maps in homotopy categories. -/
theorem bijective_algHomPullback_polynomial (X Y : AlgSheaves (deRhamSpec k) A) :
    Function.Bijective fun φ : X ⟶ Y =>
      (algHomPullback (deRhamSpec k) (IsScalarTower.toAlgHom k A (Polynomial A))).map φ := by
  have (W : Prestack k) := (isStableCategory_qcoh W).quasicategory
  obtain ⟨⟨X⟩⟩ := X
  obtain ⟨⟨Y⟩⟩ := Y
  exact InfinityCat.MappingClass.bijective_map_of_isHomotopyEquivalence _
    (InfinityCat.isFullyFaithful_iff.1
      (isFullyFaithful_underlyingPullback_polynomial (CommAlgCat.of k A)) X Y)

variable [Algebra.Smooth k A] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

variable (k A) in
/-- **Inverse image to one more variable** is fully faithful. -/
theorem full_and_faithful_derivedPullback_polynomial :
    (derivedPullback (IsScalarTower.toAlgHom k A (Polynomial A))).Full ∧
      (derivedPullback (IsScalarTower.toAlgHom k A (Polynomial A))).Faithful := by
  have := smooth_polynomial k A
  let F := algHomPullback (deRhamSpec k) (IsScalarTower.toAlgHom k A (Polynomial A))
  have : F.Full := ⟨(bijective_algHomPullback_polynomial _ _).2⟩
  have : F.Faithful := ⟨@fun X Y _ _ h => (bijective_algHomPullback_polynomial X Y).1 h⟩
  let e := derivedPullbackCompCrystal (IsScalarTower.toAlgHom k A (Polynomial A))
  have : (derivedPullback (IsScalarTower.toAlgHom k A (Polynomial A)) ⋙ crystal k _).Full :=
    Functor.Full.of_iso e.symm
  exact ⟨Functor.Full.of_comp_faithful _ (crystal k (Polynomial A)), Functor.Faithful.of_comp_iso e⟩

/-- **Inverse image along a contraction** is fully faithful. -/
theorem full_and_faithful_derivedPullback_of_contraction {B : Type u} [CommRing B] [Algebra k B]
    [Algebra.Smooth k B] {g : A →ₐ[k] B} {s : B →ₐ[k] A} {h : B →ₐ[k] Polynomial B}
    (hs : s.comp g = AlgHom.id k A)
    (hg : h.comp g = (IsScalarTower.toAlgHom k B (Polynomial B)).comp g)
    (h₁ : ((Polynomial.aeval (1 : B)).restrictScalars k).comp h = AlgHom.id k B)
    (h₀ : ((Polynomial.aeval (0 : B)).restrictScalars k).comp h = g.comp s) :
    (derivedPullback g).Full ∧ (derivedPullback g).Faithful := by
  have := smooth_polynomial k B
  obtain ⟨_, -⟩ := full_and_faithful_derivedPullback_polynomial k B
  have hp (b : B) : ((Polynomial.aeval b).restrictScalars k).comp
      (IsScalarTower.toAlgHom k B (Polynomial B)) = AlgHom.id k B :=
    AlgHom.ext fun a => Polynomial.aeval_C b a
  exact Functor.full_and_faithful_of_homotopy (nonempty_derivedPullback_retraction hs).some
    (nonempty_derivedPullback_square hg).some (nonempty_derivedPullback_square h₀).some
    (nonempty_derivedPullback_retraction (hp 0)).some (nonempty_derivedPullback_retraction h₁).some
    (nonempty_derivedPullback_retraction (hp 1)).some

end SatakeTheory.MainEquivalence

end
