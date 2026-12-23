/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.BraidRepresentative
import Canon.Lemmas.StatementNotions.OblomkovRozansky.WordClass

/-!
# The homology of the braid of a word

The homology of a braid is that of the braid factorization of any of its words for the Koszul
matrices.

## Main results

* `OblomkovRozansky.nonempty_braidHypercohomology_mk`.
-/

noncomputable section

open CategoryTheory MatrixFactorization Braid

namespace OblomkovRozansky

variable {n : ℕ}

/-- The homology of the braid of a word is that of its braid factorization for the Koszul
matrices. -/
theorem nonempty_braidHypercohomology_mk (w : List (Fin (n - 1) × Bool)) (k : ℕ) (q t : ℤ)
    (ε : ZMod 2) :
    Nonempty (braidHypercohomology (BraidGroup.mk n (FreeGroup.mk w)) k q t ε ≃ₗ[ℂ]
      BraidHomology (unitMatrixFactorization n) positiveCrossingFactorization
        negativeCrossingFactorization w k q t ε) := by
  obtain ⟨a⟩ := nonempty_wordFactorization_congr
    (exists_braidWord (BraidGroup.mk n (FreeGroup.mk w))).choose_spec
  obtain ⟨b⟩ := nonempty_wordFactorization_iso w
  obtain ⟨i⟩ := nonempty_braidComplex_iso (BraidGroup.mk n (FreeGroup.mk w))
  obtain ⟨j⟩ := nonempty_closureComplex_iso (a ≪≫ b)
  exact nonempty_hypercohomology_of_iso (i ≪≫ j) k q t ε

end OblomkovRozansky
