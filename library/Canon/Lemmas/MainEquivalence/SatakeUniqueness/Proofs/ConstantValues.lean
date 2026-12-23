import Canon.Lemmas.MainEquivalence.SatakeUniqueness.Proofs.IndependentChoices
import Canon.Lemmas.MainEquivalence.SatakeUniqueness.Proofs.LinesAtPoints
import Canon.Lemmas.MainEquivalence.SatakeUniqueness.Proofs.TwistedMaps

/-!
# Values of Satake functors that are constant along the curve

The value of a Satake functor on an irreducible representation is that of a Satake functor
constructed from the Satake category, up to a line bundle with connection on the curve.  If the
value is the half-twisted sheaf of a crystal on pairs of loops, then this line bundle is trivial.

## Main results

* `SatakeTheory.MainEquivalence.ConstructedSatake.exists_iso_of_stepSheaf`: such values are those of
  constructed Satake functors.
-/

universe w u

open CategoryTheory AlgebraicGeometry Simplicial DerivedGeometry InfinityCat SSet
  LanglandsStatement LanglandsSpectral LanglandsTheory SatakeTheory.OneLabel SatakeTheory.LocalHecke
  SatakeTheory.MainEquivalence SatakeTheory.CoarseFunctor
open DerivedGeometry.Prestack (sheafClass_eq_iff)
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.MainEquivalence.ConstructedSatake

attribute [local instance] CrystalPoint.smooth_of_fullSubcategory
  CrystalPoint.isSeparated_of_fullSubcategory

variable {k H A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing A] [HopfAlgebra k A]
  [ConnectedSpace (PrimeSpectrum A)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {hH : HopfAlgebra.IsReductive k H} {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : HopfAlgebra.Pinning k H Λ}
  {Pd : HopfAlgebra.Pinning k A (Module.Dual ℤ Λ)} {W : Prestack k}
  {η : classifyingPoints k A ⟶ W.obj}
  {S : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hA : HopfAlgebra.IsReductive k A) {𝒜 : HalfFormAtlas X} {F : AdjointForm k H}
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    HoCrystals (CrystalPoint.schemePrestack Y.obj)} (hdual : P.IsDual Pd)
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))] {V : FDComod.{u, u} k A} (hV : Simple V)

include hA hdual hV in
/-- **A value of a Satake functor** on an irreducible representation is that of a constructed Satake
functor if it is the half-twisted sheaf of some crystal on loops. -/
theorem exists_iso_of_stepSheaf [Algebra.FiniteType k A] (hη : IsClassifyingStack k A η)
    (T : ConstructedSatake hH 𝒜 F hL E P.toBorelTorus Pd.toBorelTorus η)
    (hE : HeckeSlices.AreComparisons E) (hext : TakesExternalFunctors E)
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S) {v}
    (hv : IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v)
    {N : Crystals (loopPrestack k H (Fin 2))} (i : (stepSheaf hH 𝒜 F hL).obj N ≅
      (mapHo (S ≫ (automorphicFamily k H X).ι)).obj (HomotopyCategory.mk v))
    (hi : (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom) :
    ∃ j : T.functor.toFunctor.obj V ≅
        (mapHo (S ≫ (automorphicFamily k H X).ι)).obj (HomotopyCategory.mk v),
      (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) j.hom := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have hA₀ : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily (isCoCartesianFibration_localHeckeSheaves hH)
      (isPushforwardClosed_isHalfTwisted hH)
  have := hA₀.1
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  have hQ := hasTuples_automorphicFamily hH hA₀
  have hι := preservesValuesAndColimits_automorphicInclusion (X := X) hH
  let J := indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))
  obtain ⟨R, hRe, _, hRl, hR⟩ := exists_representationLabels X hη
  -- The value differs from that of the constructed functor by an invertible crystal on the curve.
  obtain ⟨l, -, hl⟩ := T.hasLineFactors hA hRe hRl hR hE.nonempty_unit hE.isCrystalComparison
    hE.isLocalization hE.nonempty_pullback hext hη hS hA₀ hQ
  obtain ⟨w, hw, hw'⟩ := hR V
  obtain ⟨m, hm⟩ := exists_iso_of_isGivenByRepresentation hη hv hw'
  obtain ⟨a, ha⟩ := T.exists_iso_stepSheaf hA hRe hRl hR V
  let G := imageFunctor hA₀ hQ R T.isSatakeMap.1
  obtain ⟨b⟩ := OpenWindow.nonempty_stepCrystals_iso ⟨_, G.obj_eq V⟩ a ha
  have hy := twistedIndex_app_eq (R := R) hS.1.choose hw
  let n := (mapHo (S ≫ (automorphicFamily k H X).ι)).mapIso m
  have : J.IsHomLift (𝟙 (steps 1)) n.hom := Hecke.isHomLift_map
    ((mapHomotopyCategory_comp_indexFunctor _ _).trans (congrArg indexFunctor
      (preservesValuesAndColimits_comp hS.1 hι).choose)) hm
  have : J.IsHomLift (𝟙 (steps 1)) (i ≪≫ n).hom := IsHomLift.comp_of_lift_id _ _ i.hom n.hom
  obtain ⟨c⟩ := OpenWindow.nonempty_stepCrystals_iso ⟨HomotopyCategory.mk (S.app _ w), hy⟩
    (i ≪≫ n).symm (IsHomLift.lift_id_inv J (steps 1) (i ≪≫ n))
  have h := (sheafClass_eq_iff.2 ⟨c.symm⟩).trans (((stepClass_eq_mul_iff hL (y := ⟨_, hy⟩)
    (z := ⟨_, G.obj_eq V⟩)).1 (hl V hV w hw hy)).trans
      (congrArg (_ * ·) (sheafClass_eq_iff.2 ⟨b⟩)))
  -- This crystal is trivial.
  obtain ⟨μ, hμ⟩ := _root_.MainEquivalence.exists_isHighestWeight hA Pd.toBorelTorus V
  rw [eq_one_of_rootedCrystals_of_line (P.loopPoint μ.toAddMonoidHom) (l V)
    (pullbackClass_groundPairAt hA hdual hV T hE hμ ▸
      isUnit_toSkeleton_of_iso_shift ⟨Iso.refl _⟩) h] at h
  obtain ⟨e⟩ := sheafClass_eq_iff.1 (h.trans ((congrArg (· * _) (map_one _)).trans (one_mul _)))
  obtain ⟨f, hf⟩ := exists_stepSheaf_iso e.symm
  rw [T.toFunctor_eq]
  exact ⟨f ≪≫ i, IsHomLift.comp_of_lift_id _ _ f.hom i.hom⟩

end SatakeTheory.MainEquivalence.ConstructedSatake

end
