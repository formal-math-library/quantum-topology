import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.Derived
import Canon.Lemmas.StatementNotions.WebsterWilliamson.OpenExtension
import Canon.Lemmas.StatementNotions.WebsterWilliamson.OpenSubsite
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.AwayChart
import Canon.StatementNotions.WebsterWilliamson.Charts.Site

/-!
# Changes of coefficients and extensions from open substacks

A functor between sheaves with different coefficients that commutes with the sections on open
substacks, and has an adjoint on both sides that does so too, commutes with the derived direct image
and with the extension by zero from an open substack.

## Main results

* `WebsterWilliamson.QuotientStack.nonempty_extension_mapDerivedPlus_iso`
-/

open CategoryTheory Limits StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (c : SemiInvariant S) {R R' : Type} [CommRing R] [CommRing R']
  {T : WeilSheaf S F R ⥤ WeilSheaf S F R'} {U : WeilSheaf S F R' ⥤ WeilSheaf S F R} [T.Additive]
  [PreservesFiniteLimits T] [PreservesFiniteColimits T]

theorem nonempty_extension_mapDerivedPlus_iso (adj : T ⊣ U) (adj' : U ⊣ T)
    (e : (restriction F R c.openPart ⋙ awaySections F c R) ⋙ T ≅
      T ⋙ restriction F R' c.openPart ⋙ awaySections F c R')
    (e' : U ⋙ restriction F R c.openPart ⋙ awaySections F c R ≅
      (restriction F R' c.openPart ⋙ awaySections F c R') ⋙ U) (b : Bool) :
    Nonempty (extension F R c.openPart b ⋙ T.mapDerivedPlus ≅
      T.mapDerivedPlus ⋙ extension F R' c.openPart b) := by
  have := adj.rightAdjoint_preservesLimits
  have hT (X : WeilSheaf S F R) [Injective X] : Injective (T.obj X) := adj'.map_injective X ‹_›
  let i (Q : Type) [CommRing Q] :
      restriction F Q c.openPart ⋙ directImage F Q c.openPart ≅
        restriction F Q c.openPart ⋙ awaySections F c Q :=
    Functor.isoWhiskerLeft _
      ((restrictionAdjunction F Q c.openPart).rightAdjointUniq (awaySectionsAdjunction F c Q))
  have : PreservesLimits (restriction F R' c.openPart) :=
    (extensionByZeroAdjunction F R' c.openPart).rightAdjoint_preservesLimits
  cases b
  · have : IsIso (restrictionAdjunction F R' c.openPart).counit := isIso_counit
    have (E : WeilSheaf S F R') : Mono ((extensionByZeroAdjunction F R' c.openPart).counit.app E) :=
      mono_counit_app (openSubstack_of_hom F c.openPart) E
    obtain ⟨_, _⟩ := exact_comp_extension (extensionByZeroAdjunction F R' c.openPart)
      (restrictionAdjunction F R' c.openPart)
    let a (Q : Type) [CommRing Q] :
        restriction F Q c.openPart ⋙ extensionByZero F Q c.openPart ⊣
          restriction F Q c.openPart ⋙ awaySections F c Q :=
      ((restrictionAdjunction F Q c.openPart).comp
        (extensionByZeroAdjunction F Q c.openPart)).ofNatIsoRight (i Q)
    exact nonempty_rightDerived_mapDerivedPlus_iso
      ((((a R).comp adj).ofNatIsoRight e').leftAdjointUniq (adj.comp (a R'))) hT
  · have : PreservesLimits (directImage F R' c.openPart) :=
      (restrictionAdjunction F R' c.openPart).rightAdjoint_preservesLimits
    exact nonempty_rightDerived_mapDerivedPlus_iso
      (Functor.isoWhiskerRight (i R) T ≪≫ e ≪≫ Functor.isoWhiskerLeft T (i R').symm) hT

end WebsterWilliamson.QuotientStack
