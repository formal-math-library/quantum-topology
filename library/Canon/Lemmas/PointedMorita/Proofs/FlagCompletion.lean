import Canon.HigherCat.DwyerKan.Witnesses.CompletionUnique
import Canon.Lemmas.HigherCat.FlagPart
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.IsoInvariance

/-!
# Completions of the part that is globular in the first directions

A completion of the `N`-fold Segal space underlying an `N`-uple simplicial space is also one for the
part whose faces in every direction `d < n` come from cells that are degenerate in the directions
between `d` and `n`.

## Main results

* `HigherCat.IsCompletion.comp_liftablePartι`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- An isomorphism followed by a completion is a completion. -/
theorem IsCompletion.comp_of_isIso : ∀ {N : ℕ} {A B C : NUpleSimplicialSpace.{u} N} {i : B ⟶ C}
    (_ : IsCompletion i) (e : A ⟶ B) [IsIso e], IsCompletion (e ≫ i)
  | 0, _, _, _, i, hi, e, _ =>
    have h := (isCompletion_zero_iff i).1 hi
    (isCompletion_zero_iff _).2 ⟨h.1, (isWeakEquivalence_of_isIso (e.app _)).comp h.2⟩
  | _ + 1, _, _, _, _, hi, e, _ =>
    have hB := hi.1.kanComplex_level
    hi.levelwise_comp (fun K => Canon.kanComplex_of_iso ((asIso e).app K).symm) hB
      fun K => isWeakEquivalence_of_isIso (e.app K)

/-- **A completion of the `N`-fold Segal space underlying an `N`-uple simplicial space is one for
the part that is globular in the first directions.** -/
theorem IsCompletion.comp_liftablePartι {N : ℕ} {A : NUpleSimplicialSpace.{u} N}
    (hA : ∀ K, SSet.KanComplex (A.obj K)) (n : ℕ) {B : NUpleSimplicialSpace.{u} N}
    {i : (underlyingSegal N).obj A ⟶ B} (hi : IsCompletion i) :
    IsCompletion ((underlyingSegal N).map ((liftablePartι (flagDegeneracy n)).app A) ≫ i) :=
  have := isIso_underlyingSegal_map_liftablePartι hA n
  hi.comp_of_isIso _

end HigherCat
