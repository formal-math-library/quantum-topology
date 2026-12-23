import Canon.Other.Proofs.HigherCategory.SegalSpace.Basic
import Canon.Other.Proofs.Lemmas.HigherCategory.PathSpace

/-!
# Constant simplicial spaces

A constant simplicial space on a Kan complex is a complete Segal space.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Canon

variable (Z : SSet.{u})

/-- A constant simplicial space on a Kan complex is a complete Segal space. -/
theorem isCompleteSegalSpace_const (hZ : SSet.KanComplex Z) :
    SimplicialSpace.IsCompleteSegalSpace ((Functor.const SimplexCategoryᵒᵖ).obj Z) where
  isKan _ := hZ
  segal _ _ := isHomotopyPullback_id Z _
  complete := by
    have : IsIso (SimplicialSpace.toInvertibleEdges ((Functor.const SimplexCategoryᵒᵖ).obj Z)) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro l
      rw [isIso_iff_bijective]
      exact ⟨fun x y h ↦ congrArg Subtype.val h, fun g ↦ ⟨g.1, Subtype.ext rfl⟩⟩
    exact IsWeakEquivalence.of_isIso _

end Canon
