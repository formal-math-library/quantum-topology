import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Canon.Lemmas.MainEquivalence.Contraction.HomologyElements
import Canon.Lemmas.MainEquivalence.Contraction.InverseImageTorsion
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.CrystalTStructure
import Canon.Lemmas.MainEquivalence.Truncation.Proofs.VanishingOn

/-!
# Crystals on a chart that vanish on an open part

Let an open part of a prestack be the complement of the common zeros of some functions on a smooth
chart. The crystals on the chart that vanish on the open part are those on whose cohomology these
functions are locally nilpotent.

## Main results

* `SatakeTheory.MainEquivalence.vanishingOn_iff_powerTorsion`
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedCategory DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open DerivedGeometry.SmoothCrystals (IsInverseImage inverseImage)
open LanglandsStatement (schemeDeRham)
open SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k}

/-- **Pullback of crystals along smooth maps is exact**: its cohomology is the inverse image. -/
theorem isInverseImage_homology_pullback {b c : X.obj} [Algebra.Smooth k (X.p.obj b)]
    [Algebra.Smooth k (X.p.obj c)] {g : b ⟶ c} (hg : smoothPointMaps X g)
    (M : StableHomotopy (isStableCategory_qcoh (schemeDeRham (pointSpec b)))) (n : ℤ) :
    IsInverseImage (X.p.map g).hom ((homologyFunctor _ n).obj ((toComplex b).obj M))
      ((homologyFunctor _ n).obj ((toComplex c).obj ((pointPullback g).obj M))) := by
  let := (X.p.map g).hom.toRingHom.toAlgebra
  have : IsScalarTower k (X.p.obj b) (X.p.obj c) :=
    IsScalarTower.of_algebraMap_eq fun r => ((X.p.map g).hom.commutes r).symm
  have : Algebra.Smooth (X.p.obj b) (X.p.obj c) := hg
  have : Module.Flat (X.p.obj b) (X.p.obj c) := inferInstance
  obtain ⟨_, _⟩ := SmoothCrystals.preservesFiniteLimits_colimits_inverseImage (k := k)
    (R := X.p.obj b) (S := X.p.obj c)
  obtain ⟨d⟩ := IsDerivedInverseImage.nonempty_iso_mapDerivedCategory
    (isInverseImageAlong_derivedPullback (X.p.map g).hom)
  obtain ⟨e⟩ := nonempty_toComplex_pullback_iso g
  exact ⟨((homologyFunctor _ n).mapIso ((e.app M).symm ≪≫ d.app ((toComplex b).obj M)) ≪≫
    ((inverseImage k (X.p.obj b) (X.p.obj c)).mapDerivedHomologyIso n).app _).symm⟩

/-- **Crystals that vanish on an open part** of a chart, in terms of functions. -/
theorem vanishingOn_iff_powerTorsion {w : X.obj} [Algebra.Smooth k (X.p.obj w)] {ι : Sort*}
    {x : ι → X.p.obj w} {U : ObjectProperty X.obj}
    (hU : ∀ (y : X.obj) (f : w ⟶ y), U y ↔
      (Ideal.span (Set.range x)).map (X.p.map f).hom = ⊤)
    {M : StableHomotopy (isStableCategory_qcoh (schemeDeRham (pointSpec w)))} :
    vanishingOn U w M ↔ ∀ j, powerTorsion (mulOperator (x j) : differentialOperators k (X.p.obj w))
      ((toComplex w).obj M) := by
  refine ⟨fun hM j => powerTorsion_iff.2 fun n m => ?_, fun hM c f hf hc => ?_⟩
  · obtain ⟨y, f, e, he⟩ := X.exists_lift_iso w (CommAlgCat.ofHom
      (IsScalarTower.toAlgHom k (X.p.obj w) (Localization.Away (x j))))
    let := (X.p.map f).hom.toRingHom.toAlgebra
    have : IsScalarTower k (X.p.obj w) (X.p.obj y) :=
      .of_algebraMap_eq fun r => ((X.p.map f).hom.commutes r).symm
    let E : Localization.Away (x j) ≃ₐ[X.p.obj w] X.p.obj y :=
      AlgEquiv.ofRingEquiv (f := (CommAlgCat.algEquivOfIso e).toRingEquiv) fun r =>
        (congrArg (fun g => g.hom r) he).symm
    have hf : IsLocalization.Away (x j) (X.p.obj y) :=
      IsLocalization.isLocalization_of_algEquiv (.powers (x j)) E
    have hs : Algebra.Smooth (X.p.obj w) (X.p.obj y) := .of_isLocalization_Away (x j)
    have : Algebra.Smooth k (X.p.obj y) := .comp k (X.p.obj w) _
    refine (isInverseImage_homology_pullback hs M n).exists_pow_smul_eq_zero hf
      ((homologyFunctor _ n).map_isZero ((toComplex y).map_isZero (hM y f hs ((hU y f).2 ?_)))) m
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, rfl⟩))
      (IsLocalization.Away.algebraMap_isUnit (S := X.p.obj y) (x j))
  · have : Algebra.Smooth k (X.p.obj c) :=
      let := (X.p.map f).hom.toRingHom.toAlgebra
      have : IsScalarTower k (X.p.obj w) (X.p.obj c) :=
        .of_algebraMap_eq fun r => ((X.p.map f).hom.commutes r).symm
      have : Algebra.Smooth (X.p.obj w) (X.p.obj c) := hf
      .comp k (X.p.obj w) _
    refine IsZero.of_full_of_faithful_of_isZero (toComplex c) _ (isZero_of_homology fun n => ?_)
    exact (isInverseImage_homology_pullback hf M n).isZero_of_forall_exists_pow ((hU c f).1 hc)
      fun j => powerTorsion_iff.1 (hM j) n

end SatakeTheory.MainEquivalence

end
