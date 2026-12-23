import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.RepresentationBound
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SectionCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.HalfTwistedIntegral

/-!
# Colours whose integrals are sections over the curve

The integrals over a curve of the values of certain colours are the sections of the values of a
representation over an affine open part of the curve.

## Main definitions

* `SatakeTheory.MainEquivalence.representationValues`: values of a representation along the curve.
* `SatakeTheory.MainEquivalence.IsSectionColour`: the colours.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory CartesianMonoidalCategory
  ClassicalLanglands LanglandsStatement DerivedGeometry SSet SatakeTheory.CoarseFunctor
  SatakeTheory.Tori SatakeTheory.Transforms
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh sheafClass pullbackClass)
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

/-- The crystal on the curve of a sheaf on the de Rham prestack of tuples with one entry. -/
abbrev curveCrystal (N : (QCoh (tuplesDeRham X (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌) :
    Crystals (pointsStack X (Labels.{u} 0)) :=
  (Crystals.ofStable _).obj ((hoPull (stackTuples X (Labels.{u} 0))).obj (hoObj N))

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj}

/-- The values of a representation at half-twisted crystals, with a point of the curve. -/
abbrev representationValues (b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0)))
    (V : RepresentationSheaf X η) :
    HoHalfTwisted L ⥤ HoHalfTwistedProd L (pointsStack X (Labels.{u} 0)) :=
  StableHomotopy.map _ _ (lift (SSet.const V.1) (𝟙 _) ≫ b)

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- The colour `O` is the product of the representation `V` with a crystal that gives the sections
over the chart `w` of the curve. -/
def IsSectionColour (w : (pointsStack X (Labels.{u} 0)).obj)
    [Algebra.Smooth k ((pointsStack X (Labels.{u} 0)).p.obj w)] (V : RepresentationSheaf X η)
    (O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌) : Prop :=
  IsDomain ((pointsStack X (Labels.{u} 0)).p.obj w) ∧
    Nonempty (CoordinateSystem k ((pointsStack X (Labels.{u} 0)).p.obj w) (Fin 1)) ∧
      ∃ N : (QCoh (tuplesDeRham X (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌,
        IsSectionCrystal w (curveCrystal N) ∧
          sheafClass O = pullbackClass (spreadProj X BG _) (sheafClass N) * sheafClass V.1

end SatakeTheory.MainEquivalence

end
