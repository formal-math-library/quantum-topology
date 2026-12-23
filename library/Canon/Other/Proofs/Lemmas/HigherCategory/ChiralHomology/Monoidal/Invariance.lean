import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.HomSpaceKan
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Monoidal.Basic
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.PostcompEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.SlicePushFinal

/-!
# Invariance of a universal extension

A map of tuples with which composition is a weak equivalence on the spaces of discs composes the
discs over its source to a final part of those over its target. So a section over discs and
families with colimit cocones on the discs over every tuple sends it to an equivalence.

## Main results

* `Canon.DiscsAndFamilies.invertsTupleMap_of_isWeakEquivalence`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace Canon.DiscsAndFamilies

open coherentNerve RelativeExtension
open Bordism.PieceValues (InvertsTupleMap)

variable {n : ℕ} {T T' : FamilyTuple n} {S : SymmetricMonoidalQuasicategory.{u + 1}}
  {Φ : PartialSection (upMap.{u + 1} (toGamma n).toNerve) S.diagram fun {_} _ ↦ True}

/-- A section with colimit cocones on the discs over every tuple inverts the maps of tuples with
which composition is a weak equivalence on the spaces of discs. -/
theorem invertsTupleMap_of_isWeakEquivalence
    (hc : ∀ (T : FamilyTuple n) (c : SegalGamma)
      (h : vertexObj (upMap.{u + 1} (toGamma n).toNerve) (tuplePoint T) ⟶ c),
      SSet.IsColimitCylinder
        (sliceCocone (upMap.{u + 1} (toGamma n).toNerve) (P := IsDiscVertex) Φ (tuplePoint T) h)
        (vertexValue (upMap.{u + 1} (toGamma n).toNerve) Φ (tuplePoint T) h))
    (φ : T ⟶ T') (hw : ∀ X, IsWeakEquivalence (postcompMap φ X)) :
    InvertsTupleMap Φ.toNerveSection φ := by
  have := S.isQuasicategory
  have : ∀ A A' : DiscsAndFamilies n, SSet.KanComplex (A ⟶[SSet.{0}] A') := fun A A' ↦
    kanComplex_homSpace _ _
  have : SSet.Quasicategory (SimplicialNerve (ForgetEnrichment SSet.{0} (DiscsAndFamilies n))) :=
    quasicategory_nerve
  have hQ : ∀ z : (nerve n).obj (op ⦋0⦌), IsDiscs (point z) →
      IsWeakEquivalence (postcompHom (point z) (tupleArrow φ)) := by
    intro z hz
    generalize point z = B at hz ⊢
    rcases B with X | T₀
    · exact hw X
    · exact Bool.noConfusion hz
  exact invertsTupleMap_of_slicePush hc φ fun c g ↦
    isColimitCylinder_slicePush_of_isWeakEquivalence IsDiscs (tupleArrow φ) hQ (hc T' c g)

end Canon.DiscsAndFamilies
