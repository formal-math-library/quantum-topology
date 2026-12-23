import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.SpinorLoops
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.WindowCrystals

/-!
# Half-twisted crystals from crystals on loops

A crystal on chains of loops has a pullback to the chains over an operation with one label that have
a chart with spinors, which is the pullback of one half-twisted crystal on all chains with roots.

## Main definitions and results

* `SatakeTheory.rootedCrystals`: the half-twisted crystal.
* `SatakeTheory.rootedCrystalsIso`: its pullback.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Hecke
open SatakeTheory.OneLabel
open SatakeTheory.LocalHecke (localFibre)

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {ρ : FactorisationOperation.{u + 1}} (hρ : HasOneLabel ρ)
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- Half-twisted crystals as crystals on the chains with a chart with spinors. -/
def negatedEquivalence :
    (negatedAtInputs hL ρ).FullSubcategory ≌ Crystals (spinorChains hH 𝒜 F hρ) :=
  have := isEquivalence_hoPullback_spinorRoots hH 𝒜 F hρ hL
  ((negatedAtInputs hL ρ).ι ⋙ hoPullback (spinorRoots hH 𝒜 F hρ hL)).asEquivalence

variable {I : Type} [Nonempty I] (c : I → ChainNode ρ)

/-- **The half-twisted crystal of a crystal on loops**, for bundles at some cuts. -/
def rootedCrystals : Crystals (loopPrestack k H I) ⥤ Crystals (localFibre hL ρ) :=
  crystalPullback (spinorLoops hH 𝒜 F hρ c) ⋙ (negatedEquivalence hH 𝒜 F hρ hL).inverse ⋙
    (negatedAtInputs hL ρ).ι

theorem negatedAtInputs_rootedCrystals (N : Crystals (loopPrestack k H I)) :
    negatedAtInputs hL ρ ((rootedCrystals hH 𝒜 F hρ hL c).obj N) :=
  ObjectProperty.FullSubcategory.property _

/-- **Its pullback to the chains with a chart with spinors** is that of the crystal on loops. -/
def rootedCrystalsIso :
    rootedCrystals hH 𝒜 F hρ hL c ⋙ crystalPullback (spinorRoots hH 𝒜 F hρ hL) ≅
      crystalPullback (spinorLoops hH 𝒜 F hρ c) :=
  Functor.isoWhiskerLeft (crystalPullback (spinorLoops hH 𝒜 F hρ c))
    (negatedEquivalence hH 𝒜 F hρ hL).counitIso ≪≫ Functor.rightUnitor _

end SatakeTheory

end
