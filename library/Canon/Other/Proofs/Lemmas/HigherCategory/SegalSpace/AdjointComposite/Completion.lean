import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointComposite.Directions
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointComposite.OneMorphisms

/-!
# Adjoints along completions

Adjoints of composable 1-morphisms compose, so cells with adjoints are closed under composition
along triangles, and all cells of an injectively fibrant completion have adjoints as soon as the
images of cells have.
-/

open CategoryTheory Simplicial Opposite

namespace Canon.MultiSimplicialSpace

/-- Along a completion into an injectively fibrant space all cells have adjoints as soon as the
images of cells have. -/
theorem IsCompletion.hasAdjointsAt {n : ℕ} {Y Z : MultiSimplicialSpace.{0} n} {η : Y ⟶ Z}
    (hη : IsCompletion η) (hZ : IsInjectivelyFibrant Z)
    (h : ∀ k x, HasAdjointsAt k Z ((η.app (op (MultiSimplex.cell k n))).app _ x)) (k : ℕ)
    (c : (Z.obj (op (MultiSimplex.cell k n))) _⦋0⦌) : HasAdjointsAt k Z c :=
  ⟨hη.holdsAt isPairStable_right (fun hX hN _ _ _ f f2 _ _ hσ ⟨g, hg⟩ ⟨g2, hg2⟩ ↦ by
      obtain ⟨k, τ, hτ⟩ :=
        exists_isComposite_of_isSegalSpace hX (fun l ↦ hN.isSegal 0 l) g2 g
      exact ⟨k, IsComposite.isAdjointPair hX hN hσ hτ hg hg2⟩) hZ (fun k x ↦ (h k x).1) k c,
    hη.holdsAt isPairStable_left (fun hX hN _ _ _ f f2 _ _ hσ ⟨g, hg⟩ ⟨g2, hg2⟩ ↦ by
      obtain ⟨k, τ, hτ⟩ :=
        exists_isComposite_of_isSegalSpace hX (fun l ↦ hN.isSegal 0 l) g2 g
      exact ⟨k, IsComposite.isAdjointPair hX hN hτ hσ hg2 hg⟩) hZ (fun k x ↦ (h k x).2) k c⟩

end Canon.MultiSimplicialSpace
