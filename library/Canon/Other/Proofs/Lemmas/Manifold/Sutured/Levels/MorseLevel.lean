import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut

/-!
# Levels at which a function on a sheet is Morse

At a Morse level each point of the sheet is regular for the function or a non-degenerate critical
point, read in coordinates in which the imaginary part of the sheet map is the last.

## Main definitions

* `Canon.Sutured.Piece.IsMorseLevel`
-/

noncomputable section

open Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- Every point of the sheet on the level is regular for `z` or a non-degenerate critical
point. -/
def IsMorseLevel (P : Piece N) (φ : N → ℂ) (z : N → ℝ) (c : ℝ) : Prop :=
  ∀ x ∈ P.sheet φ, z x = c →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, z y)) x) ∨
      ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) N,
        (0, 0) ∈ e.source ∧ e (0, 0) = x ∧
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡 3) ∞ e e.source ∧
        ContMDiffOn (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ e.symm e.target ∧
        (∀ p ∈ e.source, (φ (e p)).im = p.2) ∧
        ∀ u, (∀ v, fderiv ℝ (fderiv ℝ fun y => z (e (y, 0))) 0 u v = 0) → u = 0

end Canon.Sutured.Piece

end
