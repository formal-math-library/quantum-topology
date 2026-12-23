import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.IteratedExtension
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StratumStalks

/-!
# Sections with support and their stalks

Let `U` and `V` be open parts of a quotient stack. The sections with support in the complement of
`U` have a restriction to `V`, extended by zero to the whole stack. This is a triangulated functor,
and it does not change the stalks at the points of `V`.

## Main results

* `WebsterWilliamson.exists_isTriangulated_support`
* `WebsterWilliamson.nonempty_homology_support_shift_iso`
* `WebsterWilliamson.nonempty_systemStalk_support_iso`
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open QuotientStack Weil

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  {R : Type} [CommRing R]

/-- The restriction to `V` of the sections with support outside `U` is triangulated. -/
theorem exists_isTriangulated_support [Algebra.IsAlgebraic k F] (U V : OpenPart S) :
    ∃ _ : (closedPart F R U true ⋙ (closedImage F R U ⋙ restriction F V R).mapDerivedPlus ⋙
      extension F R V false).CommShift ℤ, (closedPart F R U true ⋙ (closedImage F R U ⋙
        restriction F V R).mapDerivedPlus ⋙ extension F R V false).IsTriangulated := by
  let _ := (closedImage F R U).rightAdjoint.rightDerivedPlusCommShift
  have := (closedImage F R U).rightAdjoint.isTriangulated_rightDerivedFunctorPlus
  exact ⟨inferInstanceAs (((closedImage F R U).rightAdjoint.rightDerivedFunctorPlus ⋙
    (closedImage F R U ⋙ restriction F V R).mapDerivedPlus ⋙
      (restriction F V R).leftAdjoint.mapDerivedPlus).CommShift ℤ),
    inferInstanceAs ((closedImage F R U).rightAdjoint.rightDerivedFunctorPlus ⋙
      (closedImage F R U ⋙ restriction F V R).mapDerivedPlus ⋙
        (restriction F V R).leftAdjoint.mapDerivedPlus).IsTriangulated⟩

/-- The cohomology of the sections of a shifted complex with support outside `U`. -/
theorem nonempty_homology_support_shift_iso [Algebra.IsAlgebraic k F] (U V : OpenPart S)
    (K : Plus (WeilSystem S F R)) (a j : ℤ) :
    let G := closedPart F R U true ⋙ (closedImage F R U ⋙ restriction F V R).mapDerivedPlus ⋙
      extension F R V false
    Nonempty ((Plus.homologyFunctor _ j).obj (G.obj (K⟦a⟧)) ≅
      (Plus.homologyFunctor _ (a + j)).obj (G.obj K)) := by
  intro G
  obtain ⟨_, _⟩ : ∃ _ : G.CommShift ℤ, G.IsTriangulated := exists_isTriangulated_support U V
  exact ⟨(Plus.homologyFunctor _ j).mapIso ((G.commShiftIso a).app K) ≪≫
    (homologyShiftIso _ a j).app _⟩

/-- At the points of `V`, the restriction to `V` does not change the stalks of the sections with
support outside `U`. -/
theorem nonempty_systemStalk_support_iso [IsAlgClosure k F] {P : GeometricPoint S F}
    {U V : OpenPart S} (K : Plus (WeilSystem S F R)) (j : ℤ) {n : ℕ}
    (f : frobeniusPoint^[n] P.toPoint ≅ P.toPoint) (hP : P.point ∈ V.1 F) :
    Nonempty ((systemStalk f).obj ((Plus.homologyFunctor _ j).obj ((closedPart F R U true ⋙
      (closedImage F R U ⋙ restriction F V R).mapDerivedPlus ⋙ extension F R V false).obj K)) ≅
        (systemStalk f).obj ((Plus.homologyFunctor _ j).obj ((kernel (Adjunction.ofIsLeftAdjoint
          (restriction F U R)).unit).rightDerivedFunctorPlus.obj K))) := by
  let G := (kernel (Adjunction.ofIsLeftAdjoint (restriction F U R)).unit).rightDerivedFunctorPlus
  obtain ⟨e⟩ := nonempty_rightAdjoint_rightDerived_iso (.ofIsLeftAdjoint (restriction F U R))
  obtain ⟨e'⟩ := nonempty_systemStalk_extension_iso (G.obj K) j f hP
  exact ⟨(systemStalk f).mapIso ((Plus.homologyFunctor _ j).mapIso ((extension F R V false).mapIso
    ((Functor.mapDerivedPlusComp _ _).app _ ≪≫
      (restriction F V R).mapDerivedPlus.mapIso (e.app K)))) ≪≫ e'⟩

end WebsterWilliamson
