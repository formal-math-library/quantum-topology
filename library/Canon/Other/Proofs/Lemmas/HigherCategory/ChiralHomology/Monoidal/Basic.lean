import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ChoicesHypotheses
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.UniversalDiagram
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.SliceArrow

/-!
# Maps of tuples inverted by a universal extension

A map of tuples is an arrow of discs and families. So a section over discs and families with
colimit cocones on the discs over every tuple inverts it as soon as composing the discs over its
source with it keeps the colimit at its target.

## Main definitions

* `Canon.DiscsAndFamilies.tupleArrow`

## Main results

* `Canon.DiscsAndFamilies.invertsTupleMap_of_slicePush`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace Canon.DiscsAndFamilies

open coherentNerve RelativeExtension
open Bordism.PieceValues (InvertsTupleMap)

variable {n : ℕ} {T T' : FamilyTuple n}

/-- A map of tuples as an arrow between their vertices. -/
abbrev tupleArrow (φ : T ⟶ T') :
    (point (tupleVertex T) ⟶[SSet.{0}] point (tupleVertex T')).obj (op ⦋0⦌) :=
  DiscsAndFamiliesHom.families φ

/-- The edge of the arrow of a map of tuples is its edge among discs and families. -/
theorem arrowEdge_tupleArrow (φ : T ⟶ T') :
    arrowEdge (tupleArrow φ) =
      (ofFamilies n).ofNerve.app (op ⦋1⦌) (ComposableArrows.mk₁ φ) :=
  edge_ext (congrArg Out.obj (dif_neg (show (0 : Fin 2) ≠ 1 by decide)))
    (objAt_pushed_of_last (φ := tupleArrow φ) rfl) (edgeMap_arrowEdge (tupleArrow φ))

variable {S : SymmetricMonoidalQuasicategory.{u + 1}}
  {Φ : PartialSection (upMap.{u + 1} (toGamma n).toNerve) S.diagram fun {_} _ ↦ True}

open SSet in
/-- A section with colimit cocones on the discs over tuples inverts a map of tuples if composing
the discs over its source with it keeps the colimit at its target. -/
theorem invertsTupleMap_of_slicePush
    (hc : ∀ (T : FamilyTuple n) (c : SegalGamma)
      (h : vertexObj (upMap.{u + 1} (toGamma n).toNerve) (tuplePoint T) ⟶ c),
      IsColimitCylinder
        (sliceCocone (upMap.{u + 1} (toGamma n).toNerve) (P := IsDiscVertex) Φ (tuplePoint T) h)
        (vertexValue (upMap.{u + 1} (toGamma n).toNerve) Φ (tuplePoint T) h))
    (φ : T ⟶ T')
    (hv : ∀ (c : SegalGamma)
      (h : vertexObj (upMap.{u + 1} (toGamma n).toNerve) (tuplePoint T') ⟶ c),
      IsColimitCylinder (slicePush.{u + 1} IsDiscs (tupleArrow φ) ▷ Δ[1] ≫
          sliceCocone (upMap.{u + 1} (toGamma n).toNerve) (P := IsDiscVertex) Φ (tuplePoint T') h)
        (vertexValue (upMap.{u + 1} (toGamma n).toNerve) Φ (tuplePoint T') h)) :
    InvertsTupleMap Φ.toNerveSection φ := by
  have := S.isQuasicategory
  have key : ∀ {σ τ : (nerve n).obj (op ⦋1⦌)}, σ = τ →
      (∀ (c : SegalGamma) (g : (baseChain (upMap.{u + 1} (toGamma n).toNerve) (m := op ⦋1⦌)
        ⟨σ⟩).obj (Fin.last 1) ⟶ c), IsEquivalenceEdge_o (Edge.mk'
          (Φ.val c (RelativeExtension.mk _ (m := op ⦋1⦌) ⟨σ⟩ g) trivial))) →
      IsEquivalenceEdge_o (Edge.mk' (Φ.toNerveSection.app (m := op ⦋1⦌) τ)) := by
    rintro σ _ rfl hσ
    exact hσ _ (𝟙 _)
  exact key (arrowEdge_tupleArrow φ) fun c g ↦
    isEquivalenceEdge_val_arrowEdge_of_slicePush IsDiscs (tupleArrow φ) Φ g (hc T c)
      fun g' _ ↦ hv c g'

end Canon.DiscsAndFamilies
