import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.RepresentationBound
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.HalfTwistedIntegral
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.TwoVariables

/-!
# Integrals of Hecke functors over the curve

A representation of the dual group acts on half-twisted crystals on the stack of bundles at a moving
point of the curve.  The integral over the curve of the product of the value with a crystal on the
curve is a half-twisted crystal on the stack of bundles.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main definition

* `SatakeTheory.MainEquivalence.IsColourIntegral`: the integrals of a half-twisted crystal.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial ClassicalLanglands SSet InfinityCat MonoidalCategory
  LanglandsStatement LanglandsSpectral LanglandsTheory DerivedGeometry SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh pullbackClass sheafClass)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {H : Type u} [CommRing H] [HopfAlgebra k H] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {BG : Prestack k} {L : StackLine (bunStack X (hopfGroup k H))}

/-- **The integrals of Hecke functors**: `T'` is the integral over the curve of the product of a
crystal on the curve with the value at `T` of a representation at a moving point. -/
def IsColourIntegral (η : classifyingPoints k Hd ⟶ BG.obj)
    (a : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0)))
    (T T' : HoHalfTwisted L) : Prop :=
  ∃ (V : RepresentationSheaf X η) (N : (QCoh (tuplesDeRham X (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌)
    (O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌)
    (ζ : ((StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
        (isStableCategory_halfTwistedProd L _) a).obj (hoObj O)).obj T ⟶
      (hoHalfTwistedFst L (pointsStack X (Labels.{u} 0))).obj T'),
    sheafClass O = pullbackClass (spreadProj X BG _) (sheafClass N) * sheafClass V.1 ∧
      (hoHalfTwistedFst L _).IsUniversalArrowTo ζ

end SatakeTheory.MainEquivalence

end
