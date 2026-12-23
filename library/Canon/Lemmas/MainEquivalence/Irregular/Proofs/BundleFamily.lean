import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.KilledAt
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.MainEquivalence.FramedLoops

/-!
# Crystals at the bundles that loops make

A bundle off a point with a framing on the disc gives bundles on the curve, one for each loop.  A
crystal on bundles makes a crystal on the affine Grassmannian with parameters.

## Main definitions

* `SatakeTheory.MainEquivalence.IsBundleFamily`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
  LanglandsStatement LanglandsTheory ClassicalLanglands HopfAlgebra SatakeTheory.CoarseFunctor
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LaurentSeries (mapCoeffAlgHom)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  [ConnectedSpace (PrimeSpectrum H)] {L : StackLine (bunStack X (hopfGroup k H))}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t}

/-- The crystals on the affine Grassmannian with parameters that crystals on the gerbe of square
roots of a line make, when loops change a bundle off a point. -/
structure IsBundleFamily (P : OffPoint (hopfGroup k H) (pointCover ht))
    (Θ : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham) ⥤
      StableHomotopy (isStableCategory_qcoh (framedLoops H P.algebra).deRham)) : Prop where
  additive : Θ.Additive
  linear : Functor.Linear k Θ
  /-- The values at a loop are those at a root over the bundle that the loop makes. -/
  exists_iso (S : CommAlgCat.{u} k) [IsReduced S] (φ : P.algebra ⟶ S) (g : LoopGroup k H S) :
    ∃ c : RegluedRoot L P φ (loopSection k H S g),
      Nonempty (Θ ⋙ Joint.chartRestriction (framedLoop (φ ≫ c.hom.map)
        (pointsMap k H (mapCoeffAlgHom c.hom.map.hom) g)) ≅ Joint.chartRestriction c.point)

end SatakeTheory.MainEquivalence
