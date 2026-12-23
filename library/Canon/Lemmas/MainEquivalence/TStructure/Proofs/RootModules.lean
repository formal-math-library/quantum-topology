import Canon.Lemmas.LanglandsSpectral.HK.SquareRootLocalIso
import Canon.Lemmas.MainEquivalence.Punctured.Proofs.SmoothCovers
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.FramedCharts

/-!
# Modules of crystals at two square roots of one line

Smooth extensions of a chart that together cover it detect zero modules of crystals.  Two square
roots of a line at one point are isomorphic after such extensions, so a crystal on the gerbe of
square roots has zero modules at both or at none.

## Main results

* `SatakeTheory.MainEquivalence.isZero_homology_derivedPullback_iff`: smooth covers and cohomology.
* `SatakeTheory.MainEquivalence.isZero_chartModule_of_forall`: smooth extensions detect zero modules.
* `SatakeTheory.MainEquivalence.isZero_chartModule_iff_of_root`: two roots over one point.
-/

universe u

open CategoryTheory Limits DerivedGeometry LanglandsSpectral LanglandsStatement SSet
  SatakeTheory.CoarseFunctor
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor.Joint (chartModule derivedPullback nonempty_chartModule_iso)

namespace SatakeTheory.MainEquivalence

section Homology

variable {k : Type u} [Field k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

attribute [local instance] SmoothCrystals.functionsModule preservesFiniteLimits_inverseImage
  preservesFiniteColimits_inverseImage in
/-- Smooth covers keep and detect zero cohomology. -/
theorem isZero_homology_derivedPullback_iff {A B : CommAlgCat.{u} k} [Algebra.Smooth k A]
    [Algebra.Smooth k B] (g : A ⟶ B) (hg : g.hom.toRingHom.Smooth)
    (hs : Function.Surjective (PrimeSpectrum.comap g.hom.toRingHom))
    (K : DerivedCategory (ModuleCat.{u} (differentialOperators k A))) (n : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor _ n).obj ((derivedPullback g.hom).obj K)) ↔
      IsZero ((DerivedCategory.homologyFunctor _ n).obj K) := by
  let := g.hom.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun r => (g.hom.commutes r).symm
  have : Module.Flat A B := hg.flat
  have : Module.FaithfullyFlat A B := .of_comap_surjective hs
  obtain ⟨e⟩ := nonempty_derivedPullback_iso k A B
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} (differentialOperators k B)) n
  refine (H.mapIso (e.app K) ≪≫
    ((SmoothCrystals.inverseImage k A B).mapDerivedHomologyIso n).app K).isZero_iff.trans
      (isZero_inverseImage_iff.trans (Iff.trans ?_ ModuleCat.isZero_iff_subsingleton.symm))
  exact Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right A B

/-- Isomorphisms of algebras keep and detect zero cohomology. -/
theorem isZero_homology_derivedPullback_of_isIso {A B : CommAlgCat.{u} k} [Algebra.Smooth k A]
    [Algebra.Smooth k B] (g : A ⟶ B) [IsIso g]
    (K : DerivedCategory (ModuleCat.{u} (differentialOperators k A))) (n : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor _ n).obj ((derivedPullback g.hom).obj K)) ↔
      IsZero ((DerivedCategory.homologyFunctor _ n).obj K) :=
  have h : Function.Bijective g.hom.toRingHom := ConcreteCategory.bijective_of_isIso g
  isZero_homology_derivedPullback_iff g (.of_bijective h)
    (PrimeSpectrum.comapEquiv (.ofBijective g.hom.toRingHom h)).symm.surjective K n

end Homology

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {Z : ClassicalPrestack k}

section Extensions

variable {b : Z.obj} [Algebra.Smooth k (Z.p.obj b)]
  {F : StableHomotopy (isStableCategory_qcoh Z.deRham)}

/-- Zero modules of crystals stay zero after smooth extensions. -/
theorem isZero_chartModule_of_hom {c : Z.obj} [Algebra.Smooth k (Z.p.obj c)] (g : b ⟶ c)
    (hg : (Z.p.map g).hom.toRingHom.Smooth) (h : IsZero ((chartModule b).obj F)) :
    IsZero ((chartModule c).obj F) := by
  let := (Z.p.map g).hom.toRingHom.toAlgebra
  have : IsScalarTower k (Z.p.obj b) (Z.p.obj c) :=
    IsScalarTower.of_algebraMap_eq fun r => ((Z.p.map g).hom.commutes r).symm
  obtain ⟨i⟩ := nonempty_chartModule_iso g hg
  exact ((SmoothCrystals.inverseImage k _ _).map_isZero h).of_iso (i.app F).symm

attribute [local instance] SmoothCrystals.functionsModule in
/-- **Smooth extensions that cover** detect zero modules of crystals. -/
theorem isZero_chartModule_of_forall (h : ∀ p : PrimeSpectrum (Z.p.obj b), ∃ (c : Z.obj)
      (_ : Algebra.Smooth k (Z.p.obj c)) (g : b ⟶ c), (Z.p.map g).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (Z.p.map g).hom.toRingHom) ∧
          IsZero ((chartModule c).obj F)) : IsZero ((chartModule b).obj F) := by
  refine ModuleCat.isZero_iff_subsingleton.2 (subsingleton_of_forall_eq 0 fun x =>
    eq_zero_of_forall_flat (A := Z.p.obj b) fun p => ?_)
  obtain ⟨c, _, g, hg, hp, h⟩ := h p
  let := (Z.p.map g).hom.toRingHom.toAlgebra
  have : IsScalarTower k (Z.p.obj b) (Z.p.obj c) :=
    IsScalarTower.of_algebraMap_eq fun r => ((Z.p.map g).hom.commutes r).symm
  obtain ⟨i⟩ := nonempty_chartModule_iso g hg
  have := isZero_inverseImage_iff.1 (h.of_iso (i.app F))
  exact ⟨Z.p.obj c, _, _, hg.flat, hp, Subsingleton.elim _ _⟩

end Extensions

variable {L : StackLine Z} {F : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham)}

/-- Zero modules of a crystal stay zero at all roots over smooth extensions. -/
theorem isZero_chartModule_of_root {P Q : (squareRootGerbe L).obj}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj P)]
    [Algebra.Smooth k ((squareRootGerbe L).p.obj Q)]
    (m : (squareRootGerbeProj L).obj P ⟶ (squareRootGerbeProj L).obj Q)
    (hm : (Z.p.map m).hom.toRingHom.Smooth) (h : IsZero ((chartModule P).obj F)) :
    IsZero ((chartModule Q).obj F) := by
  refine isZero_chartModule_of_forall fun q => ?_
  obtain ⟨R, μ, n, hn, hμ, hq⟩ := exists_etale_hom_squareRootPoint
    (IsUnit.mk0 (2 : k) two_ne_zero) (P := P) (Q := Q) m q
  have hμ' : (Z.p.map μ.point).hom.toRingHom.Smooth :=
    ((RingHom.etale_iff_formallyUnramified_and_smooth _).1 hμ).2
  have hn' : (Z.p.map n.point).hom.toRingHom.Smooth := by
    rw [(congrArg Z.p.map hn).trans (Z.p.map_comp m μ.point)]
    exact hm.comp hμ'
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj R) := smooth_of_hom μ hμ'
  exact ⟨R, this, μ, hμ', hq, isZero_chartModule_of_hom n hn' h⟩

/-- **Two roots over one point** have zero modules of a crystal at the same time. -/
theorem isZero_chartModule_iff_of_root {P Q : (squareRootGerbe L).obj}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj P)]
    [Algebra.Smooth k ((squareRootGerbe L).p.obj Q)]
    (m : (squareRootGerbeProj L).obj P ⟶ (squareRootGerbeProj L).obj Q) [IsIso (Z.p.map m)] :
    IsZero ((chartModule P).obj F) ↔ IsZero ((chartModule Q).obj F) := by
  have := Z.isStronglyCocartesian m
  have : IsIso m := Functor.IsStronglyCocartesian.isIso_of_base_isIso Z.p (Z.p.map m) m
  exact ⟨isZero_chartModule_of_root m
      (.of_bijective (ConcreteCategory.bijective_of_isIso (Z.p.map m))),
    isZero_chartModule_of_root (inv m)
      (.of_bijective (ConcreteCategory.bijective_of_isIso (Z.p.map (inv m))))⟩

end SatakeTheory.MainEquivalence
