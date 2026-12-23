import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Window
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Comap
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.SameSets

/-!
# Levels up to a move that fixes the knot

The children of a piece with levels in a window are found only up to a diffeomorphism that fixes
the knot, and with other functions for the same sets. So the invariant along stages is levels up
to such changes.

## Main definitions

* `Canon.Sutured.HasMovedLevels`: up to a diffeomorphism fixing the knot the sets of the piece have
  levels in the window.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.Sutured

variable {K : Knot} {W : Window K} {P : Piece SphereThree}

/-- Up to a diffeomorphism fixing the knot the sets of the piece have levels in the window. -/
def HasMovedLevels (W : Window K) (P : Piece SphereThree) : Prop :=
  ∃ (Ψ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (Q : Piece SphereThree),
    (∀ x ∈ K.1.sphereImage, Ψ x = x) ∧ (P.comap Ψ).HasSameSets Q ∧ HasLevels W Q

end Canon.Sutured

end
