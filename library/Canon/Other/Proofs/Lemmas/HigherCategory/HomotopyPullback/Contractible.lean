import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.PathSpace

/-!
# Homotopy pullbacks over a contractible base

Over a contractible Kan complex a square is a homotopy pullback exactly when its two projections
identify its corner with the product.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (fst lift)
open SSet.modelCategoryQuillen

universe u

namespace Canon

variable {W X Y Z : SSet.{u}} [SSet.KanComplex Z]
  {f : X ⟶ Z} {g : Y ⟶ Z} {p : W ⟶ X} {q : W ⟶ Y}

/-- Over a contractible base a square is a homotopy pullback if and only if the pair of its
projections is a weak equivalence. -/
theorem isHomotopyPullback_iff_of_contractible (hZ : IsWeakEquivalence (terminal.from Z))
    (w : p ≫ f = q ≫ g) : IsHomotopyPullback p q w ↔ IsWeakEquivalence (lift p q) := by
  have : SSet.KanComplex (Z ⊗ Z) := kanComplex_tensor
  have := kanComplex_homotopyFiberProduct (𝟙 Z) (𝟙 Z)
  have : Fibration (hofibEnds Z) := fibration_hofibEnds
  have hd : IsWeakEquivalence (lift (𝟙 Z) (𝟙 Z)) := by
    refine (IsWeakEquivalence.comp_iff_left ((hZ.tensorHom hZ).comp
      ?_)).1 (?_ : IsWeakEquivalence (_ ≫ (_ ≫ fst (⊤_ SSet.{u}) (⊤_ SSet.{u}))))
    · have : IsIso (fst (⊤_ SSet.{u}) (⊤_ SSet.{u})) :=
        ⟨lift (𝟙 _) (𝟙 _), CartesianMonoidalCategory.hom_ext _ _ (by simp) (terminal.hom_ext _ _),
          by simp⟩
      exact IsWeakEquivalence.of_isIso _
    · rw [terminal.hom_ext (_ ≫ _) (terminal.from Z)]
      exact hZ
  have he : IsWeakEquivalence (hofibEnds Z) := by
    refine (IsWeakEquivalence.comp_iff_right (isHomotopyPullback_graph (𝟙 Z) rfl)).1 ?_
    rw [show homotopyFiberProduct.lift (𝟙 Z) (𝟙 Z) _ ≫ hofibEnds Z = lift (𝟙 Z) (𝟙 Z) from rfl]
    exact hd
  have hl := MorphismProperty.of_isPullback (isPullback_hofib f g) he.rlp_of_fibration
  exact (IsWeakEquivalence.comp_iff_left (.of_rlp hl)).symm

end Canon
