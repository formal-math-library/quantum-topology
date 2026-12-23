import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ColourValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.HalfTwistedIntegral
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.TwoVariables

/-!
# Integrals of values of colours

The value of a colour over the tuples of points on a half-twisted crystal on the stack of bundles
lives on the bundles with a tuple of points.  Its integral over the tuples is again a half-twisted
crystal on the stack of bundles.  This is a functor of the colour and of the crystal that preserves
small colimits in each variable, and the value maps to the pullback of the integral by a natural
universal arrow.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.CoarseFunctor.exists_colourIntegral`: the integrals.
-/

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory DerivedGeometry InfinityCat
  LanglandsStatement SSet ClassicalLanglands LanglandsTheory LanglandsTheory.Hecke
  DerivedGeometry.Prestack SatakeTheory.ModuleFibre
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {m : ℕ}

/-- **Integrals of values of colours**: a functor of the colour and of the half-twisted crystal that
preserves small colimits in each variable, with a natural universal arrow. -/
theorem exists_colourIntegral (hH : HopfAlgebra.IsReductive k H)
    {b : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}
    (hb : IsColourValue hS hG b) :
    ∃ (T : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
          (halfTwisted L : SSet.{u + 1}) ⟶ halfTwisted L)
      (η : StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
          (isStableCategory_halfTwistedProd L _) b ⟶
        StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
            (isStableCategory_halfTwisted L) T ⋙
          (Functor.whiskeringRight _ _ _).obj (hoHalfTwistedFst L _)),
      PreservesColimitsInEachVariable.{u} T ∧
        ∀ A F, (hoHalfTwistedFst L _).IsUniversalArrowTo ((η.app A).app F) := by
  obtain ⟨P, hP, ⟨adj⟩⟩ := exists_halfTwistedIntegral X (Labels.{u} m) L
  let B := StableHomotopy.map₂ (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} m)))
    (isStableCategory_halfTwisted L) (isStableCategory_halfTwistedProd L _) b
  have h := hb.preservesColimitsInEachVariable hH
  refine ⟨b ≫ P, ?_⟩
  rw [StableHomotopy.map₂_comp (hD := isStableCategory_halfTwistedProd L _)]
  refine ⟨Functor.whiskerLeft B ((Functor.whiskeringRight _ _ _).map adj.unit), ⟨fun y => ?_,
    fun x => ?_⟩, fun A F => adj.isUniversalArrowTo_unit ((B.obj A).obj F)⟩
  · exact (Category.assoc _ b P) ▸ PresentableObj.preservesSmallColimits_comp (h.1 y) hP
  · exact (Category.assoc _ b P) ▸ PresentableObj.preservesSmallColimits_comp (h.2 x) hP

end SatakeTheory.CoarseFunctor

end
