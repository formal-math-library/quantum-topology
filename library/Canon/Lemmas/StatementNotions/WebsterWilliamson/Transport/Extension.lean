import Canon.Lemmas.StatementNotions.WebsterWilliamson.OpenExtension
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Derived
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.OpenUnits
import Canon.StatementNotions.WebsterWilliamson.Charts.ClosedSubstack
import Canon.StatementNotions.WebsterWilliamson.ClosedPart

/-!
# Extensions and restrictions of Weil sheaves, on charts and as systems

The extensions of a complex from an open substack, and its restrictions to the closed complement, do
not depend on whether Weil sheaves are sheaves on the charts or projective systems with a Frobenius
isomorphism.

## Main results

* `WebsterWilliamson.nonempty_extension_toSystem_iso`
* `WebsterWilliamson.nonempty_closedPart_toSystem_iso`
-/

open CategoryTheory Functor Limits StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R] (U : OpenPart S) (b : Bool)

/-- The extension by zero of the restriction of a complex. -/
theorem nonempty_extension_false_iso :
    Nonempty ((Weil.restriction F U R).mapDerivedPlus ⋙ Weil.extension F R U false ≅
      (Weil.restriction F U R ⋙ (Weil.restriction F U R).leftAdjoint).rightDerivedFunctorPlus) :=
  ⟨((Weil.restriction F U R).mapDerivedPlusComp _).symm ≪≫ (rightDerivedExactIso _).symm⟩

/-- The cohomology of the extension by zero of the restriction of a complex. -/
def homologyExtensionIso (K : DerivedCategory.Plus (WeilSystem S F R)) (j : ℤ) :
    (DerivedCategory.Plus.homologyFunctor _ j).obj
        (((Weil.restriction F U R).mapDerivedPlus ⋙ Weil.extension F R U false).obj K) ≅
      (Weil.restriction F U R ⋙ (Weil.restriction F U R).leftAdjoint).obj
        ((DerivedCategory.Plus.homologyFunctor _ j).obj K) :=
  ((Weil.restriction F U R).leftAdjoint.mapDerivedPlusHomologyIso j).app _ ≪≫
    (Weil.restriction F U R).leftAdjoint.mapIso
      (((Weil.restriction F U R).mapDerivedPlusHomologyIso j).app K)

/-- The derived direct image of the restriction of a complex. -/
theorem nonempty_extension_true_iso :
    Nonempty ((Weil.restriction F U R).mapDerivedPlus ⋙ Weil.extension F R U true ≅
      (Weil.restriction F U R ⋙
        (Weil.restriction F U R).rightAdjoint).rightDerivedFunctorPlus) := by
  have := (Adjunction.ofIsLeftAdjoint (Weil.restriction F U R)).rightAdjoint_preservesLimits
  obtain ⟨e⟩ := nonempty_rightDerived_mapDerivedPlus_iso (T' := 𝟭 _)
    (Functor.rightUnitor (Weil.restriction F U R ⋙ (Weil.restriction F U R).rightAdjoint))
    fun X _ ↦ (Adjunction.ofIsRightAdjoint (Weil.restriction F U R)).map_injective X ‹_›
  exact ⟨e.symm ≪≫ isoWhiskerLeft _ (mapDerivedPlusId _) ≪≫ Functor.rightUnitor _⟩

/-- The restriction of an extension of a complex is the complex. -/
theorem nonempty_extension_restriction_iso :
    Nonempty (Weil.extension F R U b ⋙ (Weil.restriction F U R).mapDerivedPlus ≅ 𝟭 _) := by
  let L := Weil.restriction F U R
  cases b
  · have : IsIso (Adjunction.ofIsRightAdjoint L).unit :=
      (Adjunction.Triple.mk (.ofIsRightAdjoint L)
        (.ofIsLeftAdjoint L)).isIso_unit_iff_isIso_counit.2 inferInstance
    exact ⟨(L.leftAdjoint.mapDerivedPlusComp L).symm ≪≫
      NatIso.mapDerivedPlus (asIso (Adjunction.ofIsRightAdjoint L).unit).symm ≪≫
        mapDerivedPlusId _⟩
  · obtain ⟨e⟩ := nonempty_rightDerived_mapDerivedPlus_iso (T := 𝟭 _) (G' := 𝟭 _)
      (asIso (Adjunction.ofIsLeftAdjoint L).counit) fun _ _ ↦ ‹_›
    exact ⟨e ≪≫ isoWhiskerRight (mapDerivedPlusId _) _ ≪≫ leftUnitor _ ≪≫ rightDerivedIdIso _⟩

/-- The extensions of a complex from an open substack as a complex of systems. -/
theorem nonempty_extension_toSystem_iso :
    Nonempty (extension F R U b ⋙ (toSystem S F R).mapDerivedPlus ≅
      (toSystem S F R).mapDerivedPlus ⋙ (Weil.restriction F U R).mapDerivedPlus ⋙
        Weil.extension F R U b) := by
  cases b
  · have := (exact_comp_extension (extensionByZeroAdjunction F R U) (restrictionAdjunction F R U)).1
    obtain ⟨e⟩ := nonempty_rightDerivedFunctorPlus_comp_iso _
      (counitSquare (restrictionIso F R U) (extensionByZeroAdjunction F R U) (.ofIsRightAdjoint _))
    exact ⟨e ≪≫ isoWhiskerLeft _ (nonempty_extension_false_iso F R U).some.symm⟩
  · have := (extensionByZeroAdjunction F R U).rightAdjoint_preservesLimits
    have := (restrictionAdjunction F R U).rightAdjoint_preservesLimits
    obtain ⟨e⟩ := nonempty_rightDerivedFunctorPlus_comp_iso _
      (unitSquare (restrictionIso F R U) (restrictionAdjunction F R U) (.ofIsLeftAdjoint _))
    exact ⟨e ≪≫ isoWhiskerLeft _ (nonempty_extension_true_iso F R U).some.symm⟩

/-- The restrictions of a complex to a closed substack as a complex of systems. -/
theorem nonempty_closedPart_toSystem_iso :
    Nonempty (closedPart F R U b ⋙ (toSystem S F R).mapDerivedPlus ≅
      (toSystem S F R).mapDerivedPlus ⋙ Weil.closedPart F R U b ⋙
        (Weil.closedImage F R U).mapDerivedPlus) := by
  let L := Weil.restriction F U R
  cases b
  · have := exact_comp_extension (extensionByZeroAdjunction F R U) (restrictionAdjunction F R U)
    obtain ⟨_, _⟩ := this
    have := (exact_cokernel (extensionByZeroAdjunction F R U).counit).1
    obtain ⟨_, _⟩ := exact_comp_extension (.ofIsRightAdjoint L) (.ofIsLeftAdjoint L)
    have := (exact_cokernel (Adjunction.ofIsRightAdjoint L).counit).1
    obtain ⟨e⟩ := nonempty_rightDerivedFunctorPlus_comp_iso _ (cokernelCounitSquare
      (restrictionIso F R U) (extensionByZeroAdjunction F R U) (.ofIsRightAdjoint L))
    obtain ⟨e'⟩ := nonempty_leftAdjoint_rightDerived_iso (.ofIsRightAdjoint L)
    exact ⟨e ≪≫ isoWhiskerLeft _ e'.symm⟩
  · have := (closedAdjunction (extensionByZeroAdjunction F R U)
      (restrictionAdjunction F R U)).rightAdjoint_preservesLimits
    obtain ⟨e⟩ := nonempty_rightDerivedFunctorPlus_comp_iso _ (kernelUnitSquare
      (restrictionIso F R U) (restrictionAdjunction F R U) (.ofIsLeftAdjoint L))
    obtain ⟨e'⟩ := nonempty_rightAdjoint_rightDerived_iso (.ofIsLeftAdjoint L)
    exact ⟨e ≪≫ isoWhiskerLeft _ e'.symm⟩

end WebsterWilliamson
