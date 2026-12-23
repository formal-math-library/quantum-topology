import Canon.Lemmas.StatementNotions.WebsterWilliamson.OpenLocalisation
import Canon.Lemmas.StatementNotions.WebsterWilliamson.OpenSubsite
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Adjunction
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Restriction
import Canon.StatementNotions.WebsterWilliamson.WeilSheaf
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# The direct image and the extension by zero from an open substack

The restriction of the direct image of a Weil sheaf on an open substack is the sheaf, and the
extension by zero of the restriction of a sheaf is a subsheaf.
-/

open CategoryTheory Functor Limits StatementNotions.WebsterWilliamson

namespace StatementNotions.WebsterWilliamson

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B'] {T : A ⥤ B}
  {U : A' ⥤ B'} {L : A ⥤ A'} {L' : B ⥤ B'} (α : L ⋙ U ≅ T ⋙ L') [T.IsEquivalence]

include α

/-- If the counit of an adjunction is an isomorphism, then so is the counit of an adjunction that
corresponds to it under equivalences. -/
theorem isIso_counit_of_isEquivalence [U.IsEquivalence] {R : A' ⥤ A} {R' : B' ⥤ B} (adj : L ⊣ R)
    (adj' : L' ⊣ R') [IsIso adj.counit] : IsIso adj'.counit := by
  have : R.Faithful := adj.faithful_R_of_epi_counit_app
  have : R.Full := adj.full_R_of_isSplitMono_counit_app
  let e : R ⋙ T ≅ U ⋙ R' := asIso (mateEquiv adj adj' (.mk _ _ _ _ α.inv)).natTrans
  have : (U.asEquivalence.inverse ⋙ U.asEquivalence.functor ⋙ R').Full :=
    have : (U ⋙ R').Full := .of_iso e
    Full.comp _ (U ⋙ R')
  have : (U.asEquivalence.inverse ⋙ U.asEquivalence.functor ⋙ R').Faithful :=
    have : (U ⋙ R').Faithful := .of_iso e
    Faithful.comp _ (U ⋙ R')
  have : R'.Full := .of_iso (U.asEquivalence.invFunIdAssoc R')
  have : R'.Faithful := .of_iso (U.asEquivalence.invFunIdAssoc R')
  infer_instance

/-- If the counit of an adjunction is a monomorphism, then so is the counit of an adjunction that
corresponds to it under equivalences. -/
theorem mono_counit_app_of_isEquivalence [U.Full] [U.Faithful] {E : A' ⥤ A} {E' : B' ⥤ B}
    (adj : E ⊣ L) (adj' : E' ⊣ L') [∀ X, Mono (adj.counit.app X)] (Y : B) :
    Mono (adj'.counit.app Y) := by
  let e := T.objObjPreimageIso Y
  have h : Mono ((counitSquare α adj adj').hom.app (T.objPreimage Y) ≫
      adj'.counit.app (T.obj (T.objPreimage Y))) := by
    rw [counitSquare_hom_app]
    infer_instance
  have : Mono (adj'.counit.app (T.obj (T.objPreimage Y))) := by
    rw [← Iso.inv_hom_id_app_assoc (counitSquare α adj adj') (T.objPreimage Y)
      (adj'.counit.app (T.obj (T.objPreimage Y)))]
    exact mono_comp' inferInstance h
  have h : Mono (adj'.counit.app Y ≫ e.inv) := by
    have h' := adj'.counit.naturality e.inv
    exact h' ▸ mono_comp ((L' ⋙ E').map e.inv) _
  exact mono_of_mono _ e.inv

end StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

open Charts QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R] (U : OpenPart S)

instance : IsIso (restrictionAdjunction F R U).counit := isIso_counit

instance (E : WeilSheaf S F R) : Mono ((extensionByZeroAdjunction F R U).counit.app E) :=
  mono_counit_app (openSubstack_of_hom F U) E

instance : (Weil.restriction F U R).Additive where

instance : (Weil.restriction F U R).rightAdjoint.Additive :=
  (Adjunction.ofIsLeftAdjoint (Weil.restriction F U R)).right_adjoint_additive

instance : (Weil.restriction F U R).leftAdjoint.Additive :=
  (Adjunction.ofIsRightAdjoint (Weil.restriction F U R)).left_adjoint_additive

/-- The restriction of the direct image of a sheaf is the sheaf. -/
instance : IsIso (Adjunction.ofIsLeftAdjoint (Weil.restriction F U R)).counit :=
  isIso_counit_of_isEquivalence (restrictionIso F R U) (restrictionAdjunction F R U) _

/-- The extension by zero of the restriction of a sheaf is a subsheaf. -/
instance (K : WeilSystem S F R) :
    Mono ((Adjunction.ofIsRightAdjoint (Weil.restriction F U R)).counit.app K) :=
  mono_counit_app_of_isEquivalence (restrictionIso F R U) (extensionByZeroAdjunction F R U) _ K

instance : PreservesFiniteLimits (Weil.restriction F U R) :=
  have := (Adjunction.ofIsRightAdjoint (Weil.restriction F U R)).rightAdjoint_preservesLimits
  inferInstance

instance : PreservesFiniteColimits (Weil.restriction F U R) :=
  have := (Adjunction.ofIsLeftAdjoint (Weil.restriction F U R)).leftAdjoint_preservesColimits
  inferInstance

/-- The extension by zero is exact. -/
instance : PreservesFiniteLimits (Weil.restriction F U R).leftAdjoint :=
  preservesFiniteLimits_extension (.ofIsRightAdjoint (Weil.restriction F U R)) (.ofIsLeftAdjoint _)

instance : PreservesFiniteColimits (Weil.restriction F U R).leftAdjoint :=
  have := (Adjunction.ofIsRightAdjoint (Weil.restriction F U R)).leftAdjoint_preservesColimits
  inferInstance

end WebsterWilliamson
