import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.PrestackWindow
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.CrystalsIn

/-!
# Finite sums of half-twisted sheaves over one step

Half-twisted sheaves over one step are a full subcategory of the crystals on the chains of one step,
so their maps can be added and their finite sums are sums of crystals, also on the chains over an
open of the curve.

## Main results

* `SatakeTheory.LocalHecke.preservesFiniteCoproducts_crystalsIn`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits InfinityCat LanglandsStatement SSet DerivedGeometry
  LanglandsSpectral LanglandsTheory
open LanglandsStatement.FactorisationOperation (identity)

namespace SatakeTheory.LocalHecke

attribute [local instance] preadditiveCrystals

/-- **Finite sums of half-twisted sheaves over one step** are sums of crystals on the chains over an
open of the curve. -/
theorem preservesFiniteCoproducts_crystalsIn {k H : Type u} [Field k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom]
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
    [InnerFibration (automorphicFamily.proj k H X)] (U : X.left.Opens) :
    PreservesFiniteCoproducts (crystalsIn hL U) := by
  let hF : (stepCrystals hL).FullyFaithful := .ofFullyFaithful _
  let := Preadditive.ofFullyFaithful hF
  have := hF.additive_ofFullyFaithful
  have := Prestack.quasicategory_qcoh (localFibre hL (identity (heckeColour.{u} 0))).deRham
  have := Prestack.quasicategory_qcoh (chainsIn hL U).deRham
  exact ⟨fun n => inferInstanceAs
    (Limits.PreservesColimitsOfShape _ (stepCrystals hL ⋙ hoPullback (chainsInι hL U)))⟩

end SatakeTheory.LocalHecke
