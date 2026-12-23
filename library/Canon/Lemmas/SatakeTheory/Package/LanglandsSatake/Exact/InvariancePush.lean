import Canon.Lemmas.ClassicalLanglands.SixOperations.SmoothRelativeShift
import Canon.Lemmas.LanglandsSatake.Exact.HomologyOfExact
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.Proper.HolonomicOperations
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.DualityInvariance
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme

/-!
# The invariance of a direct image

Let two cartesian squares over the same map lie over two maps smooth of one relative dimension.
If a holonomic complex has one inverse image along the two upper maps, base change makes the two
inverse images of its direct image agree, so each cohomology module of the direct image is
invariant.

## Main results

* `LanglandsSatake.nonempty_derivedInverseImage_push_iso`
* `LanglandsSatake.isInvariantAlong_homology_push`
* `LanglandsSatake.isInvariantAlong_of_iso_push`
-/

universe w u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison

namespace SatakePackage.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {X Y X' Y' : SmoothVariety k}

include I in
/-- Base change for one square along smooth maps of one relative dimension, without the shift. -/
theorem nonempty_derivedInverseImage_push_shift_iso (f : X ⟶ Y) (f' : X' ⟶ Y') (g : Y' ⟶ Y)
    (g' : X' ⟶ X) (d : ℕ) [SmoothOfRelativeDimension d (toSchemeHom g)]
    (h : IsPullback (toSchemeHom g') (toSchemeHom f') (toSchemeHom f) (toSchemeHom g))
    (K : Hol.{w} X) :
    Nonempty (((derivedInverseImage g.hom).obj ((directImage f.hom).obj K.obj))⟦(d : ℤ)⟧ ≅
      (directImage f'.hom).obj (((derivedInverseImage g'.hom).obj K.obj)⟦(d : ℤ)⟧)) := by
  have := Y.property.1
  have := Y'.property.1
  have := Y'.property.2.2
  have := X.property.1
  have := X'.property.1
  have := X'.property.2.2
  have : SmoothOfRelativeDimension d g'.hom.left :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := d)).of_isPullback h.flip
      ‹SmoothOfRelativeDimension d (toSchemeHom g)›
  obtain ⟨b⟩ := I.operations.baseChange g' f' f g h
  exact ⟨(shriekPullbackSmoothIso g.hom d).symm.app _ ≪≫
    (holonomicComplexes Y'.obj).ι.mapIso (b.app K) ≪≫
    (directImage f'.hom).mapIso ((shriekPullbackSmoothIso g'.hom d).app K.obj)⟩

include I in
/-- **The inverse images of a direct image agree.** If a complex has one inverse image along the
maps above `a` and `p`, its direct image has one along them. -/
theorem nonempty_derivedInverseImage_push_iso (f : X ⟶ Y) (f' : X' ⟶ Y') (a p : Y' ⟶ Y)
    (a' p' : X' ⟶ X) (d : ℕ) [SmoothOfRelativeDimension d (toSchemeHom a)]
    [SmoothOfRelativeDimension d (toSchemeHom p)]
    (ha : IsPullback (toSchemeHom a') (toSchemeHom f') (toSchemeHom f) (toSchemeHom a))
    (hp : IsPullback (toSchemeHom p') (toSchemeHom f') (toSchemeHom f) (toSchemeHom p))
    (K : Hol.{w} X)
    (hK : Nonempty ((derivedInverseImage a'.hom).obj K.obj ≅
      (derivedInverseImage p'.hom).obj K.obj)) :
    Nonempty ((derivedInverseImage a.hom).obj ((directImage f.hom).obj K.obj) ≅
      (derivedInverseImage p.hom).obj ((directImage f.hom).obj K.obj)) := by
  obtain ⟨α⟩ := nonempty_derivedInverseImage_push_shift_iso I f f' a a' d ha K
  obtain ⟨β⟩ := nonempty_derivedInverseImage_push_shift_iso I f f' p p' d hp K
  obtain ⟨γ⟩ := hK
  exact ⟨(shiftFunctor _ (d : ℤ)).preimageIso (α ≪≫
    (directImage f'.hom).mapIso ((shiftFunctor _ (d : ℤ)).mapIso γ) ≪≫ β.symm)⟩

omit [IsAlgClosed k] in
/-- Along a smooth map the inverse image commutes with cohomology. -/
theorem nonempty_homology_derivedInverseImage_iso (g : Y' ⟶ Y) [Smooth (toSchemeHom g)]
    {A : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y.obj))}
    (hA : holonomicComplexes Y.obj A) (n : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor _ n).obj ((derivedInverseImage g.hom).obj A) ≅
      transferPullback g.hom ((DerivedCategory.homologyFunctor _ n).obj A)) := by
  have := Y.property.1
  have := Y'.property.1
  have : Smooth g.hom.left := ‹Smooth (toSchemeHom g)›
  have h : ∀ M, Nonempty ((derivedInverseImage g.hom).obj
      ((DerivedCategory.singleFunctor _ 0).obj M) ≅
        (DerivedCategory.singleFunctor _ 0).obj (transferPullback g.hom M)) :=
    nonempty_derivedInverseImage_single_iso g.hom
  obtain ⟨a, ha⟩ := hA.1.1
  obtain ⟨b, hb⟩ := hA.1.2
  obtain ⟨e⟩ := DerivedCategory.nonempty_homology_obj_iso (derivedInverseImage g.hom)
    (S := IsHolonomicDModule)
    (fun M _ => DerivedCategory.TStructure.t.isGE_of_iso (h M).some.symm 0)
    (fun M _ => DerivedCategory.TStructure.t.isLE_of_iso (h M).some.symm 0)
    (fun M hM => ObjectProperty.prop_of_isZero _ hM) ha hb hA.2 n
  obtain ⟨i⟩ := h ((DerivedCategory.homologyFunctor _ n).obj A)
  exact ⟨e ≪≫ (DerivedCategory.homologyFunctor _ 0).mapIso i ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _⟩

omit [IsAlgClosed k] [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- Isomorphic inverse images along `a` and `p` make a module invariant along them. -/
theorem isInvariantAlong_of_iso_transferPullback (a p : Y' ⟶ Y)
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)}
    (hM : isQuasicoherentDModule Y.obj M)
    (i : transferPullback p.hom M ≅ transferPullback a.hom M) :
    IsInvariantAlong a.hom p.hom M := by
  have := Y.property.1
  have := Y'.property.1
  exact ⟨_, transferUnit a.hom M, DModuleMap.postHom (transferUnit p.hom M) i.hom,
    isUniversal_transferUnit a.hom hM, (isUniversal_transferUnit p.hom hM).postHom_iso i⟩

include I in
/-- **The invariance of the cohomology of a direct image.** The cohomology modules of the direct
image of a complex invariant along the maps above `a` and `p` are invariant along them. -/
theorem isInvariantAlong_homology_push (f : X ⟶ Y) (f' : X' ⟶ Y') (a p : Y' ⟶ Y)
    (a' p' : X' ⟶ X) (d : ℕ) [SmoothOfRelativeDimension d (toSchemeHom a)]
    [SmoothOfRelativeDimension d (toSchemeHom p)]
    (ha : IsPullback (toSchemeHom a') (toSchemeHom f') (toSchemeHom f) (toSchemeHom a))
    (hp : IsPullback (toSchemeHom p') (toSchemeHom f') (toSchemeHom f) (toSchemeHom p))
    (K : Hol.{w} X)
    (hK : Nonempty ((derivedInverseImage a'.hom).obj K.obj ≅
      (derivedInverseImage p'.hom).obj K.obj)) (n : ℤ) :
    IsInvariantAlong a.hom p.hom
      ((DerivedCategory.homologyFunctor _ n).obj ((directImage f.hom).obj K.obj)) := by
  have : Smooth (toSchemeHom a) := SmoothOfRelativeDimension.smooth d _
  have : Smooth (toSchemeHom p) := SmoothOfRelativeDimension.smooth d _
  have hK' : holonomicComplexes Y.obj ((directImage f.hom).obj K.obj) := P.push f _ K.property
  obtain ⟨e⟩ := nonempty_derivedInverseImage_push_iso I f f' a p a' p' d ha hp K hK
  obtain ⟨ea⟩ := nonempty_homology_derivedInverseImage_iso a hK' n
  obtain ⟨ep⟩ := nonempty_homology_derivedInverseImage_iso p hK' n
  exact isInvariantAlong_of_iso_transferPullback a p (hK'.2 n).isQuasicoherent
    (ep.symm ≪≫ (DerivedCategory.homologyFunctor _ n).mapIso e.symm ≪≫ ea)

include I in
/-- **The invariance of a direct image.** A module which is the direct image of a complex
invariant along the maps above `a` and `p` is invariant along them. -/
theorem isInvariantAlong_of_iso_push (f : X ⟶ Y) (f' : X' ⟶ Y') (a p : Y' ⟶ Y)
    (a' p' : X' ⟶ X)
    (d : ℕ) [SmoothOfRelativeDimension d (toSchemeHom a)]
    [SmoothOfRelativeDimension d (toSchemeHom p)]
    (ha : IsPullback (toSchemeHom a') (toSchemeHom f') (toSchemeHom f) (toSchemeHom a))
    (hp : IsPullback (toSchemeHom p') (toSchemeHom f') (toSchemeHom f) (toSchemeHom p))
    (K : Hol.{w} X)
    (hK : Nonempty ((derivedInverseImage a'.hom).obj K.obj ≅
      (derivedInverseImage p'.hom).obj K.obj))
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)} (hM : isQuasicoherentDModule Y.obj M)
    (e : ((P.holPush f).obj K).obj ≅ (DerivedCategory.singleFunctor _ 0).obj M) :
    IsInvariantAlong a.hom p.hom M := by
  have := Y.property.1
  have := Y'.property.1
  have : Smooth a.hom.left := SmoothOfRelativeDimension.smooth d (toSchemeHom a)
  have : Smooth p.hom.left := SmoothOfRelativeDimension.smooth d (toSchemeHom p)
  obtain ⟨γ⟩ := nonempty_derivedInverseImage_push_iso I f f' a p a' p' d ha hp K hK
  obtain ⟨ea⟩ := nonempty_derivedInverseImage_single_iso a.hom M
  obtain ⟨ep⟩ := nonempty_derivedInverseImage_single_iso p.hom M
  exact isInvariantAlong_of_iso_transferPullback a p hM
    ((DerivedCategory.singleFunctor _ 0).preimageIso (ep.symm ≪≫
      (derivedInverseImage p.hom).mapIso e.symm ≪≫ γ.symm ≪≫
        (derivedInverseImage a.hom).mapIso e ≪≫ ea))

end SatakePackage.LanglandsSatake

end
