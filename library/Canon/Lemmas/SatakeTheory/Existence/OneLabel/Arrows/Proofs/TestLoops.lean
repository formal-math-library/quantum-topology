import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.TestChains

/-!
# Loops of test chains

The bundles of a test chain at the places between its steps are loops.

## Main definitions

* `SatakeTheory.testLoops`: the loops of test chains.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra InfinityCat LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Hecke LanglandsTheory.ChainMoves
open LanglandsStatement.FactorisationOperation (heckeInputs colour Label)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.OneLabel

namespace SatakeTheory

/-- The node at a place between steps. -/
def placeNode {n : ℕ} (i : Fin (n + 2)) : ChainNode (joinedSteps.{u} n) where
  support := Set.univ
  punctured := ∅
  inputs := {b : Fin (n + 1) | b.castSucc < i}
  isHecke := rfl
  punctured_subset := Set.empty_subset _
  inputs_subset _ _ := ⟨rfl, rfl⟩
  mem_of_precedes a b h hb := by
    obtain ⟨j, hj⟩ := h
    exact (Fin.castSucc_lt_castSucc_iff.2 hj.2.2).trans hb

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (𝒜 : HalfFormAtlas X) (F : AdjointForm k H) (n : ℕ)

/-- Test chains with their charts at the places between steps. -/
def chartedTestChains :
    (testChains hH 𝒜 F n).obj ⥤ ChartedChain.{u, 0, u + 1} X H (Fin (n + 2)) where
  obj (A : TestChain 𝒜 F n) :=
    { chain := A.toChain
      isHecke := rfl
      card_points := card_points A.toPoint
      cut := placeNode
      coordinate := A.coordinate.function
      span_coordinate := A.coordinate.span_function
      frame i := (A.frame (placeNode i)).toTot
      frame_proj i := (A.frame (placeNode i)).toTot_proj
      outer := A.outer.toTot
      outer_proj := A.outer.toTot_proj }
  map f := ⟨f.hom.1, fun i => TestChain.le_lift f.hom (placeNode i), TestChain.le_lift f.hom _⟩
  map_id _ := ChartedChain.Hom.ext rfl
  map_comp _ _ := ChartedChain.Hom.ext rfl

/-- **The loops of test chains.** -/
def testLoops : (testChains hH 𝒜 F n).toBasedCategory ⥤ᵇ
    (loopPrestack k H (Fin (n + 2))).toBasedCategory where
  toFunctor := chartedTestChains hH 𝒜 F n ⋙ ChartedChain.toLoops
  w := rfl

end SatakeTheory

end
