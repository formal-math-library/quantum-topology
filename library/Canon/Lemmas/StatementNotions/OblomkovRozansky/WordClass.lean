/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StatementNotions.OblomkovRozansky.FactorizationRelations
import Canon.OblomkovRozansky.BraidComplex.Word

/-!
# The class of the product of the letters of a word

For the Koszul matrices the product of the letters of a word is the same class as its braid
factorization, which ends in a unit, so it is multiplicative and depends only on the braid.

## Main results

* `OblomkovRozansky.nonempty_wordFactorization_iso`.
* `OblomkovRozansky.nonempty_wordFactorization_append`.
* `OblomkovRozansky.nonempty_wordFactorization_congr`.
-/

noncomputable section

open CategoryTheory MatrixFactorization Braid

namespace OblomkovRozansky

variable {n : ℕ}

/-- The product of the letters of a word is the class of its braid factorization for the Koszul
matrices, the unit at the end being absorbed. -/
theorem nonempty_wordFactorization_iso (w : List (Fin (n - 1) × Bool)) :
    Nonempty ((homotopyClass n).obj (wordFactorization w) ≅
      (homotopyClass n).obj (braidFactorization (unitMatrixFactorization n)
        positiveCrossingFactorization negativeCrossingFactorization w)) := by
  obtain ⟨r⟩ := (isUnitFactorization_unitMatrixFactorization n).nonempty_rightUnitor
  induction w with
  | nil => exact ⟨Iso.refl _⟩
  | cons a w ih =>
    cases w with
    | nil => exact ⟨(r.app ((homotopyClass n).obj (letterFactorization a))).symm⟩
    | cons b w =>
      obtain ⟨e⟩ := ih
      exact ⟨(convolution n).mapIso
        ((Iso.refl ((homotopyClass n).obj (letterFactorization a))).prod e)⟩

/-- The product of the letters of a word is multiplicative. -/
theorem nonempty_wordFactorization_append (w w' : List (Fin (n - 1) × Bool)) :
    Nonempty ((homotopyClass n).obj (wordFactorization (w ++ w')) ≅
      (convolution n).obj ((homotopyClass n).obj (wordFactorization w),
        (homotopyClass n).obj (wordFactorization w'))) := by
  obtain ⟨e⟩ := (braidFactorization_relations (isUnitFactorization_unitMatrixFactorization n)
    isPositiveCrossing_positiveCrossingFactorization
    isNegativeCrossing_negativeCrossingFactorization).2.2.2.2.1 w w'
  obtain ⟨a⟩ := nonempty_wordFactorization_iso (w ++ w')
  obtain ⟨b⟩ := nonempty_wordFactorization_iso w
  obtain ⟨c⟩ := nonempty_wordFactorization_iso w'
  exact ⟨a ≪≫ e ≪≫ (convolution n).mapIso (b.symm.prod c.symm)⟩

/-- The product of the letters of a word depends, up to isomorphism, only on the braid. -/
theorem nonempty_wordFactorization_congr {w w' : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
    Nonempty ((homotopyClass n).obj (wordFactorization w) ≅
      (homotopyClass n).obj (wordFactorization w')) := by
  obtain ⟨e⟩ := ((braidFactorization_relations (isUnitFactorization_unitMatrixFactorization n)
    isPositiveCrossing_positiveCrossingFactorization
    isNegativeCrossing_negativeCrossingFactorization).2.2.2.2.2 w w' h).1
  obtain ⟨a⟩ := nonempty_wordFactorization_iso w
  obtain ⟨b⟩ := nonempty_wordFactorization_iso w'
  exact ⟨a ≪≫ e ≪≫ b.symm⟩

end OblomkovRozansky
