import Canon.CobordismProgram.NaturalWeakEquivalence
import Canon.Lemmas.HigherCat.UnderlyingSegalBaseChange
import Canon.Lemmas.Supplements.CobordismAction.LiftBaseChange
import Canon.Lemmas.Supplements.MoritaObjects.Proofs.ForgetFibration

/-!
# The underlying fold Segal spaces of algebras with and without points

A cell of composite algebras in pointed spaces is a cell of the underlying fold Segal space if it is
one without its points.  So the 2-endomorphisms of an algebra are the same in the two.

## Main results

* `Supplements.MoritaPair.isHomotopyPullback_foldCounit`
* `Supplements.MoritaPair.areWeaklyEquivalent_fold`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace Supplements.MoritaPair

section

variable {n : ℕ} (P : MoritaPair n)

/-- The underlying fold Segal space of algebras in spaces maps to all composite algebras. -/
abbrev plainFoldCounit : P.plainFold ⟶ P.plainCells :=
  (NUpleSimplicialSpace.truncation n 1).map ((underlyingSegalCounit (n + 1)).app _)

/-- **The fold Segal space of algebras in pointed spaces is the base change of that of algebras in
spaces.** -/
theorem isHomotopyPullback_foldCounit (h : ∀ (K : Fin n → SimplexCategory) (i : Fin n), K i = ⦋0⦌ →
      IsWeakEquivalence (P.forgetCells.app (op K))) (K) :
    IsHomotopyPullback (P.foldCounit.app K) (P.forgetFold.app K) (P.forgetCells.app K)
      (P.plainFoldCounit.app K) :=
  isHomotopyPullback_truncation_underlyingSegalCounit (P.forget.app (1 : ℕ))
    (P.kanComplex_pointed _) (P.kanComplex_plain _) h K

end

/-- **The 2-endomorphisms of algebras see the underlying fold Segal spaces only.** -/
theorem areWeaklyEquivalent_fold (P : MoritaPair 3)
    (h : ∀ (K : Fin 3 → SimplexCategory) (i : Fin 3), K i = ⦋0⦌ →
      IsWeakEquivalence (P.forgetCells.app (op K))) :
    CobordismProgram.AreWeaklyEquivalent
      (Functor.uncurry.obj (twoEndomorphismFamilies P.forgetFold))
      (Functor.uncurry.obj (CategoryOfElements.map (P.foldCounit.app (op (zeroIndex 3))) ⋙
        twoEndomorphismFamilies P.forgetCells)) := by
  have w : P.forgetFold ≫ P.plainFoldCounit = P.foldCounit ≫ P.forgetCells :=
    NatTrans.ext (funext fun K => (P.isHomotopyPullback_foldCounit h K).w.symm)
  refine .rel _ _ ⟨Functor.uncurry.map (twoEndomorphismFamilies.postcomp _ _ w), fun x => ?_⟩
  exact isWeakEquivalence_twoEndomorphismFamilies_postcomp w
    (fun _ => kanComplex_underlyingSegal_obj _ _ (P.kanComplex_pointed _) _)
    (fun _ => kanComplex_underlyingSegal_obj _ _ (P.kanComplex_plain _) _)
    (fun _ => P.kanComplex_pointed _ _) (fun _ => P.kanComplex_plain _ _)
    (P.isHomotopyPullback_foldCounit h) x.1 x.2

end Supplements.MoritaPair

end
