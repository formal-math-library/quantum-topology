import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.SheafSlices
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.TensoredSquares

/-!
# Universal arrows of monoidal homotopy categories, checked over the affine points of a base

Universality of an arrow from a sheaf to the pullback of a sheaf can be checked over the affine
points of a base.  This is the statement in the monoidal homotopy categories of sheaves.

## Main results

* `SatakeTheory.CoarseFunctor.isUniversalArrowTo_colourPullback_of_slices`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite
open DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.Operators LanglandsSpectral
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]

/-- **Universal arrows to pullback of monoidal homotopy categories, checked on slices.** -/
theorem isUniversalArrowTo_colourPullback_of_slices {X' X Q : Prestack k} (f : X' ⟶ X) (h : X ⟶ Q)
    {F : sheafColours X'} {E : sheafColours X} (θ : F ⟶ (colourPullback f).obj E)
    (H : ∀ (A : (animatedAlgebras k) _⦋0⦌) (t : Spec A ⟶ Q), ∃ (X₁' X₁ : Prestack k)
      (f₁ : X₁' ⟶ X₁) (i : X₁' ⟶ X') (j : X₁ ⟶ X) (g : X₁ ⟶ pathReplacement t)
      (w : i ≫ f = f₁ ≫ j),
      IsPullback (dgPointsMap f₁) (dgPointsMap i) (dgPointsMap j) (dgPointsMap f) ∧
      IsPullback (dgPointsMap g) (dgPointsMap j) (dgPointsMap (pathReplacement.proj t))
        (dgPointsMap h) ∧
      (colourPullback f₁).IsUniversalArrowTo
        ((colourPullback i).map θ ≫ eqToHom (colourPullback_obj_eq w E))) :
    (colourPullback f).IsUniversalArrowTo θ := by
  obtain ⟨M, N, η, hη, hb⟩ := exists_sheafArrow θ
  refine hη.1 (isUniversalArrowTo_of_slices f h η fun A t => ?_)
  obtain ⟨X₁', X₁, f₁, i, j, g, w, sq, sq', hk⟩ := H A t
  exact ⟨X₁', X₁, f₁, i, j, g, w, sq, sq', (hb w).2 hk⟩

end SatakeTheory.CoarseFunctor
