import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LoopPrestack
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.StepSigns
import Canon.Lemmas.SatakeTheory.Existence.Spinor.Proofs.SpinorCharts
import Canon.Lemmas.SatakeTheory.Existence.Spinor.Proofs.SpinorRoot

/-!
# Half-twisted crystals at one point and loops

Over an operation with one label the chains of modifications with a chart with spinors have a
canonical square root of their relative determinants, and a coordinate and frames.  So half-twisted
crystals on the chains with roots are crystals on the chains with a chart with spinors, and these
are families of loops.

## Main definitions and results

* `SatakeTheory.HasOneLabel ρ`: operations of Hecke kind with one label.
* `SatakeTheory.spinorChains`: the chains with a chart with spinors.
* `SatakeTheory.isEquivalence_hoPullback_spinorRoots`: their crystals are half-twisted crystals.
* `SatakeTheory.spinorLoops`: their loops.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Hecke
open LanglandsStatement.FactorisationOperation (heckeInputs colour Label)
open SatakeTheory.OneLabel
open SatakeTheory.LocalHecke (localFibre)

namespace SatakeTheory

/-- An operation with output of Hecke kind whose output and inputs have one label each. -/
structure HasOneLabel (ρ : FactorisationOperation.{u}) : Prop where
  isHecke : (colour ρ).isHecke = true
  subsingleton : Subsingleton (Label ρ)
  subsingleton_input (a : heckeInputs ρ) : Subsingleton (ρ.src.colour a.1).Label

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {ρ : FactorisationOperation.{u + 1}} (hρ : HasOneLabel ρ)

include hH hρ in
variable {𝒜 F} in
/-- Charts with spinors are kept over operations with one label. -/
theorem hasSpinorChart_of_hom {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : A ⟶ B)
    (h : IsInputPart ρ B.operation) (hA : hasSpinorChart 𝒜 F A) : hasSpinorChart 𝒜 F B := by
  have hB : Subsingleton (Label B.operation) ∧ (colour B.operation).isHecke = true := by
    rcases h with h | ⟨a, h⟩ <;> rw [h]
    · exact ⟨hρ.subsingleton, hρ.isHecke⟩
    · exact ⟨hρ.subsingleton_input a, a.2.1⟩
  have := hB.1
  exact hA.imp fun i hi => hi.map hH f hB.2

/-- The chains over an operation with one label that have a chart with spinors. -/
@[reducible] def spinorChains : ClassicalPrestack k :=
  chainsWith (hasSpinorChart_of_hom hH (𝒜 := 𝒜) (F := F) hρ)

variable (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- These chains with their canonical roots. -/
@[reducible] def spinorRoots :
    (spinorChains hH 𝒜 F hρ).toBasedCategory ⥤ᵇ (localFibre hL ρ).toBasedCategory :=
  addRoots hL (hasSpinorChart_of_hom hH hρ) (κ := spinorRoot hH 𝒜 F) rfl

/-- **Half-twisted crystals are crystals on the chains with a chart with spinors.** -/
theorem isEquivalence_hoPullback_spinorRoots :
    ((negatedAtInputs hL ρ).ι ⋙ hoPullback (spinorRoots hH 𝒜 F hρ hL)).IsEquivalence :=
  have := hρ.subsingleton
  isEquivalence_hoPullback_addRoots hL _ _ hH (holdsSmoothLocally_isSpinorChart hH F hρ.isHecke)

section Loops

variable {𝒜 F} in
/-- A chart with spinors is a chart. -/
theorem isCharted_of_hasSpinorChart {I : Type v} (c : I → ChainNode ρ)
    {b : (chainsOver k H X ρ).obj} (h : hasSpinorChart 𝒜 F b.1) : isCharted k H X c b := by
  obtain ⟨i, h⟩ := h
  exact ⟨⟨_, 𝒜.span_coordinate h.mem (wholeDisc_punctured _) h.card_points⟩,
    fun _ => h.exists_frame _⟩

variable {I : Type} [Nonempty I] (c : I → ChainNode ρ)

/-- **The loops of the chains with a chart with spinors**, for bundles at some cuts. -/
def spinorLoops :
    (spinorChains hH 𝒜 F hρ).toBasedCategory ⥤ᵇ (loopPrestack k H I).toBasedCategory where
  toFunctor :=
    have := hρ.subsingleton
    ObjectProperty.ιOfLE (fun _ => isCharted_of_hasSpinorChart c) ⋙ toCharted c hρ.isHecke ⋙
      ChartedChain.toLoops
  w := rfl

end Loops

end SatakeTheory

end
