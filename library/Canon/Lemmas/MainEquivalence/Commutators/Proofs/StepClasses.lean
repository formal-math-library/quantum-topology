import Canon.Lemmas.MainEquivalence.Commutators.Proofs.HeckeCommutators
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.JoinedCrystals
import Canon.Lemmas.MainEquivalence.Lines.Proofs.LineOperator

/-!
# Maps of Hecke colours that are multiplication with a class

Hecke colours with one label have crystals on the chains of one step.  The relative determinants of
the step have classes of degree two, and multiplication with such a class is a map of crystals.

## Main definitions

* `SatakeTheory.MainEquivalence.IsStepClassMap`: maps of Hecke colours that are given by a class.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement SSet DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsSpectral SatakeTheory.CoarseFunctor Simplicial
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (Labels wholeObj)

namespace SatakeTheory.MainEquivalence

attribute [local instance] RK1.hasShift_hoSheaves quasicategory_dgAlgebra

/-- Maps of Hecke colours with one label that are, as maps of crystals on chains, **multiplication
with a class of degree two of the relative determinants**. -/
def IsStepClassMap {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    [InnerFibration (automorphicFamily.proj k H X)]
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
    (hG : HopfAlgebra.IsReductive k H)
    (hΦ : KeepsOperations (indexFunctor (representationFamily.proj X BG))
      (indexFunctor (automorphicFamily.proj k H X)) (mapHo S))
    {A B : sheafColours (spreadPrestack X BG (Labels.{u} 0))}
    (r : (colourImage (spreadReading X BG) hΦ 0).obj A ⟶
      (colourImage (spreadReading X BG) hΦ 0).obj B) : Prop :=
  ∃ (L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})) (_ : L ≅ (unitSheaf (point k))⟦(2 : ℤ)⟧)
    (c : unitSheaf (linePrestack k).deRham ⟶
      (LanglandsSpectral.hoPullback (toPoint (linePrestack k).deRham)).obj L),
    Nonempty (Arrow.mk ((colourCrystals hL hG (wholeObj.{u} 0) (0 : Fin 1)).map r) ≅
      Arrow.mk (((stepLine hL hG).lineOperator c).app
        ((colourCrystals hL hG (wholeObj.{u} 0) (0 : Fin 1)).obj
          ((colourImage (spreadReading X BG) hΦ 0).obj A))))

end SatakeTheory.MainEquivalence

end
