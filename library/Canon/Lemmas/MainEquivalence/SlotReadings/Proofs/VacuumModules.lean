import Canon.Lemmas.MainEquivalence.Families.Proofs.AutomorphicRead
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.BundleObjects

/-!
# Half-twisted crystals as modules without labels

Half-twisted crystals on bundles are modules without labels over the sources of a Satake map. They
are read as their pullbacks to bundles with the empty tuple of points, and at the start as their
pullbacks to bundles with any tuple.

## Main results

* `SatakeTheory.MainEquivalence.mapHo_fst_eq_module`: half-twisted crystals as modules.
* `SatakeTheory.MainEquivalence.crystalsAtStartFst`: their crystals on bundles with points.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry SSet InfinityCat ClassicalLanglands DerivedGeometry
  LanglandsStatement LanglandsTheory LanglandsTheory.Hecke SatakeTheory.CoarseFunctor
  SatakeTheory.ModuleFibre LanglandsSpectral
open InfinityCat.SegalFibration (mapHo mapHo_comp mapHo_comp_indexFunctor)

noncomputable section

namespace SatakeTheory.MainEquivalence

section

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S) (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)

include hi in
/-- Half-twisted crystals as modules without labels. -/
theorem eq_halfTwistedFst_labelledCrystals : i = halfTwistedFst L _ ≫ labelledCrystals hS hG 0 := by
  have := isIso_plainForget (hχ := hχ) hS 0
  refine (cancel_mono (plainForget hχ S (PlainOperator.moduleObject 0))).1
    ((cancel_mono (fibre _ _).ι).1 ?_)
  have h₁ : plainForget hχ S (PlainOperator.moduleObject.{u + 1} 0) ≫ (fibre _ _).ι =
      (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S := by
    rw [plainForget, Category.assoc, forgetSource_ι, plainFibreIso_hom_ι_assoc]
  have h₂ := (Category.assoc (halfTwistedFst L (pointsStack X (ULift.{u} (Fin 0)))) _ _).trans
    ((congrArg (_ ≫ ·) (labelledCrystals_plainForget (hχ := hχ) hS hG 0)).trans
      (halfTwistedFst_crystalsToFibre hG))
  exact (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) h₁).trans
    (hi.trans (congrArg (· ≫ (fibre _ _).ι) h₂.symm)))

end

/-- Pullbacks of half-twisted crystals are pullbacks of crystals. -/
theorem hoHalfTwistedFst_comp {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} {ι : Type u} {W : ClassicalPrestack k} (L : StackLine W) :
    hoHalfTwistedFst L (pointsStack X ι) ⋙ ofHalfTwistedProd L _ =
      ofHalfTwisted L ⋙ Prestack.sheafPullback (Tori.bundlePart X (squareRootGerbe L) ι) :=
  (mapHo_comp _ _).symm.trans ((congrArg mapHo (halfTwistedFst_ι L _)).trans (mapHo_comp _ _))

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  (hH : HopfAlgebra.IsReductive k H) {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  [SSet.Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  [Algebra.FiniteType k H] [SSet.Quasicategory (DGAlgebra k)] in
/-- Modules of half-twisted crystals are values of a map. -/
theorem crystalModules_comp_fiberInclusion [IsProper X.hom] {Q : SSet.{u + 1}}
    {q : Q ⟶ nerve HeckeActionOperad.{u + 1}} {n : ℕ}
    (c : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
      fibre q (nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} n))) :
    crystalModules c ⋙ Functor.Fiber.fiberInclusion = mapHo (c ≫ (fibre q _).ι) :=
  (mapHo_comp _ _).symm

/-- The modules of the reading of the targets of a Satake map. -/
theorem satakeRead_module (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) (n : ℕ) :
    (satakeRead (hχ := hχ) hH hm hS).module n = crystalModules (labelledCrystals hS hG n ≫
      (plainFibreIso _ (PlainOperator.moduleObject n)).hom) ⋙ Functor.Fiber.fiberInclusion :=
  rfl

include hi in
/-- Half-twisted crystals as modules without labels are read as themselves. -/
theorem mapHo_fst_eq_module : mapHo (i ≫ (fibre _ _).ι) ⋙ mapHo (pullback.fst _ _) =
    hoHalfTwistedFst L (pointsStack X (ULift.{u} (Fin 0))) ⋙
      (satakeRead (hχ := hχ) hH hm hS).module 0 := by
  have hG := (leftFibrations_chains (X := X) hH).2 L χ hχ
  have e : (i ≫ (fibre _ _).ι) ≫ pullback.fst _ _ = halfTwistedFst L _ ≫
      (labelledCrystals hS hG 0 ≫ (plainFibreIso _ (PlainOperator.moduleObject 0)).hom) ≫
        (fibre _ _).ι := by
    refine (congrArg (fun j => (j ≫ (fibre _ _).ι) ≫ pullback.fst _ _)
      (eq_halfTwistedFst_labelledCrystals hS hG hi)).trans ?_
    simp only [Category.assoc, plainFibreIso_hom_ι]
  refine (mapHo_comp _ _).symm.trans ((congrArg mapHo e).trans ((mapHo_comp _ _).trans ?_))
  exact congrArg (mapHo (halfTwistedFst L _) ⋙ ·) ((crystalModules_comp_fiberInclusion _).symm.trans
    (satakeRead_module hH hS hm hG 0).symm)

/-- Half-twisted crystals without points at the start are pullbacks of crystals on bundles. -/
def crystalsAtStartFst {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
    {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    (L : StackLine (bunStack X (hopfGroup k H))) (n : ℕ) (F : HoHalfTwisted L) :
    (crystalsAtStart L n).obj ((hoHalfTwistedFst L _).obj F) ≅
      (colourPullback (Tori.bundlePart X (squareRootGerbe L) (ULift.{u} (Fin n)))).obj
        ((toSheafColours _).obj ((ofHalfTwisted L).obj F)) :=
  let r := Tori.bundlePart X (squareRootGerbe L) (ULift.{u} (Fin n))
  (crystalsAtStartIso L n).symm.app ((hoHalfTwistedFst L _).obj F) ≪≫
    (toSheafColours ((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin n)))).deRham).mapIso
      (eqToIso (Functor.congr_obj (hoHalfTwistedFst_comp L) F)) ≪≫
        (InfinityCat.Operators.underlyingToColoursIso
          (isSymmetricMonoidalFunctor_pullback r)).symm.app ((ofHalfTwisted L).obj F)

end SatakeTheory.MainEquivalence
