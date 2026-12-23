import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.CornerCells
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.Middle

/-!
# Adjoints of the arrows of the fold Segal space

## Main results

* `Supplements.PointedMorita.hasRightAdjointArrow_of_line`: for a Morita category of algebras with
  two multiplications, right adjoints of arrows in terms of one multiplication.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat HigherCat.Bridge InfinityCat

noncomputable section

namespace Supplements.PointedMorita

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V}

/-- **The right adjoint of an arrow of the fold Segal space** of a Morita category of algebras with
two multiplications. It is enough that the bimodules between algebras with one multiplication with
the diagram of its line at the identity, up to equivalence, have right adjoints. -/
theorem hasRightAdjointArrow_of_line (P : PointedMorita q w 2) (P₁ : PointedMorita q w 1)
    (h : IsPointing q w)
    (hq : IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) q)
    (x : (((underlyingSegal (2 + 1)).obj (P.plain.obj (1 : ℕ))).obj
      (op ((cellIndexFunctor 2 (2 + 1)).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌)
    {N : lastFamily (P.plain.obj (1 : ℕ)) _⦋1⦌ _⦋0⦌}
    (hN : N = (((underlyingSegalCounit (2 + 1)).app (P.plain.obj (1 : ℕ))).app
      (op ((cellIndexFunctor 2 (2 + 1)).obj (⦋1⦌, ⦋0⦌)))).app (op ⦋0⦌) x)
    {X : NDelta.over.{u} ((lastShape 1).obj ⦋1⦌) ⟶ V}
    (hX : AreNaturallyEquivalentOver q (lineOver.{u} ≫ P.diagram h one_le_two N) X)
    (h₁ : ∀ N₁ : lastFamily (P₁.plain.obj (1 : ℕ)) _⦋1⦌ _⦋0⦌,
      P₁.diagram h le_rfl N₁ = X → HasRightAdjointArrow N₁) : HasRightAdjointArrow N := by
  subst hN
  obtain ⟨N', e, he, hN'⟩ := P.exists_edge_strict h one_le_two x
  exact P.hasRightAdjointArrow_of_middle P₁ h hq _ e he hN' rfl
    ((P.middleOver_comp_symm h _ rfl).symm ▸ hX) h₁

end Supplements.PointedMorita

end
