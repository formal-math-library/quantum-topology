/-
External products and pushforward along a projection.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SndSystemExternal
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SndSystemFree
import Canon.Lemmas.StatementNotions.KernelCalculus.Homology.AlternatingCech.Bifunctor

/-!
# External products and pushforward along a projection

The external product of a derived pushforward along `X × Y ⟶ Y` with an object on `Z` is the
derived pushforward along `X × (Y × Z) ⟶ Y × Z` of the external product, reindexed, naturally in
both objects and without boundedness.

## Main definitions

* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.derivedPushforwardSndExternalIso`
-/

open CategoryTheory KernelCalculus.CategoryTheory CategoryTheory.Linear CategoryTheory.Limits
  ComplexShape HomologicalComplex

noncomputable section

namespace KernelCalculus

/-- A derived bifunctor induced by the total complexes of a bifunctor is induced by the bifunctor
on complexes. -/
@[implicit_reducible]
def CategoryTheory.Functor.liftingMap₂ {A B D : Type*} [Category* A] [Category* B] [Category* D]
    [Abelian A] [Abelian B] [Abelian D] [HasDerivedCategory A] [HasDerivedCategory B]
    [HasDerivedCategory D] (F : A ⥤ B ⥤ D) [F.Additive] [∀ M, (F.obj M).Additive]
    [∀ K : HomologicalComplex₂ D (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
    (F' : DerivedCategory A ⥤ DerivedCategory B ⥤ DerivedCategory D)
    (h : Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
      (quasiIso A (up ℤ)) (quasiIso B (up ℤ))
      ((F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙ (Functor.whiskeringRight _ _ _).obj
          (HomologicalComplex₂.totalFunctor D (up ℤ) (up ℤ) (up ℤ))) ⋙
        (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q) F') :
    Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
      (quasiIso A (up ℤ)) (quasiIso B (up ℤ))
      (F.map₂CochainComplex ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q) F' :=
  ⟨h.iso ≪≫ Functor.isoWhiskerRight F.map₂CochainComplexIsoTotal _⟩

end KernelCalculus

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q R : Type} [Preorder Q]
  [Preorder R] (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram Q)
  (Z : GradedRingDiagram R)

/-- **External products commute with derived pushforward along a projection.** -/
def derivedPushforwardSndExternalIso :
    derivedPushforwardSnd X Y ⋙ derivedExternalProduct Y Z ≅
      (derivedExternalProduct (X.prod Y) Z ⋙
          (Functor.whiskeringRight _ _ _).obj (derivedPullback (Map.prodReassoc X Y Z))) ⋙
        (Functor.whiskeringRight _ _ _).obj (derivedPushforwardSnd X (Y.prod Z)) :=
  letI := Functor.liftingMap₂ (externalProduct Y Z) (derivedExternalProduct Y Z)
    (Localization.instLifting₂Lift₂ _ (isInvertedBy₂_externalTotal Y Z)
      DerivedCategory.Q DerivedCategory.Q)
  letI := Functor.liftingMap₂ (externalProduct (X.prod Y) Z) (derivedExternalProduct (X.prod Y) Z)
    (Localization.instLifting₂Lift₂ _ (isInvertedBy₂_externalTotal (X.prod Y) Z)
      DerivedCategory.Q DerivedCategory.Q)
  AlternatingCech.descendTotalOnMap₂Iso (AlternatingCech.isUpperFamily_nonemptyFamily ι)
    (sndSystemExternalIso X Y Z chartPos fun hS h => chartPos_mono hS h)
    (derivedExternalProduct Y Z) (derivedExternalProduct (X.prod Y) Z)
    (Functor.isoWhiskerLeft DerivedCategory.Q
        (derivedPullbackIsoRestrict (Map.prodReassoc X Y Z) Map.bijective_prodReassoc_app) ≪≫
      (reassocModules X Y Z).mapDerivedCategoryFactors)

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
