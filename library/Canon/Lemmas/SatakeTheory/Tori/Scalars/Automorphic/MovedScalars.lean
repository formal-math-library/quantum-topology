import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepColoursFibration
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Transport
import Canon.Lemmas.SatakeTheory.Tori.Scalars.AddLabel
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Beside.MiddleOperation
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ConstantTuples

/-!
# Scalars of the automorphic family as colours

The scalars of the objects of the automorphic family may be moved to a new label of the module, as
constant sheaves on the curve.  A map of the family does this if its colours are by transport the
given ones and the constant sheaves of the scalars, and if it is transport to the new label where
there are no scalars and no colours.

## Main definitions

* `SatakeTheory.MovesScalars`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement LanglandsSpectral

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}

/-- Crystals on the bundles as objects of the automorphic family over the module without labels. -/
abbrev bunObjects (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) :
    (halfTwisted L : SSet.{u + 1}) ⟶ (globalAutomorphicFamily χ hχ : SSet.{u + 1}) :=
  globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι

/-- **The map makes colours of the scalars**: it keeps the colours, makes constant sheaves on the
curve from the scalars, and is transport to the new label on crystals on the bundles. -/
structure MovesScalars (m : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) ⟶
    (globalAutomorphicFamily χ hχ : SSet.{u + 1})) : Prop where
  proj : m ≫ globalAutomorphicFamily.proj χ hχ =
    globalAutomorphicFamily.proj χ hχ ≫ nerveMap asColours
  isCoCartesianEdge : ∀ e, IsCoCartesianEdge (globalAutomorphicFamily.proj χ hχ) e →
    IsCoCartesianEdge (globalAutomorphicFamily.proj χ hχ) (m.app _ e)
  preservesSmallColimits : ∀ s,
    SSet.PreservesSmallColimits.{u} (fibreMapOver (nerveMap asColours) m proj s)
  isTransportOf_addLabel : IsTransportOf (globalAutomorphicFamily.proj χ hχ)
    (Functor.whiskerRight addLabel PlainOperator.toHecke)
    (SSet.const (nerveEquiv.symm (PlainOperator.moduleObject 0))) (bunObjects χ hχ)
    (bunObjects χ hχ ≫ m)
  isTransportOf_forgetBase : IsTransportOf (localProjection k H X) forgetBase
    (globalAutomorphicFamily.proj χ hχ)
    (m ≫ (globalAutomorphicFamily χ hχ).ι ≫ globalHeckeSheaves.keepColours χ hχ)
    (globalAutomorphicFamily.keepColours χ hχ ≫ (automorphicFamily k H X).ι)
  isTransportOf_dropColours : IsTransportOf (localProjection k H X) dropColours
    (globalAutomorphicFamily.proj χ hχ)
    (m ≫ (globalAutomorphicFamily χ hχ).ι ≫ globalHeckeSheaves.keepColours χ hχ)
    (globalAutomorphicFamily.keepScalars χ hχ ≫ constantTuples X ≫ automorphicPullback H X)

end SatakeTheory
