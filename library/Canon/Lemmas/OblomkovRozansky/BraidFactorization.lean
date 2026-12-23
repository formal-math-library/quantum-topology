/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Braid.Dehornoy.SigmaWord
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.UnipotentConvolution
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.StrandWord
import Mathlib.CategoryTheory.Monoidal.Skeleton

/-!
# The factorization of a braid

The product of the crossings of a word depends only on the braid of the word, and it is
multiplicative: the classes of these products are the values of a homomorphism from the braid group
to the monoid of isomorphism classes of factorizations under convolution.

## Main results

* `OblomkovRozansky.nonempty_crossingProduct_congr`: words of one braid.
* `OblomkovRozansky.exists_monoidHom_crossingProduct`: the homomorphism.
-/

noncomputable section

open CategoryTheory MonoidalCategory MatrixFactorization Braid FurtherTheory
open EquivariantFactorization FurtherNotions.OblomkovRozansky

namespace OblomkovRozansky

/-- The product of the crossings of a word depends only on its braid. -/
theorem nonempty_crossingProduct_congr {n : ℕ} {w w' : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
    Nonempty ((homotopyClass n).obj (crossingProduct w) ≅
      (homotopyClass n).obj (crossingProduct w')) := by
  obtain ⟨a⟩ := nonempty_crossingProduct_iso w
  obtain ⟨b⟩ := nonempty_crossingProduct_iso w'
  obtain ⟨c⟩ := nonempty_wordFactorization_congr h
  exact ⟨a ≪≫ c ≪≫ b.symm⟩

/-- **The factorization of a braid.**  Convolution makes the category of all factorizations
monoidal, and the class of `FurtherTheory.crossingProduct w` is the value of a homomorphism at the
braid of the word `w`.  So it is the product of the classes of the crossings in `w`, however it is
bracketed, and a function of the braid alone. -/
theorem exists_monoidHom_crossingProduct (n : ℕ) :
    ∃ _ : MonoidalCategory (
      LargeHomotopyCategory (configurationSpace n 2) (potential n) true false),
      Nonempty (tensor _ ≅ convolution n) ∧
      Nonempty (𝟙_ _ ≅ (homotopyClass n).obj (unitMatrixFactorization n)) ∧
      ∃ B : BraidGroup n →* Skeleton (
        LargeHomotopyCategory (configurationSpace n 2) (potential n) true false),
        ∀ w : List (Fin (n - 1) × Bool), B (BraidGroup.mk n (FreeGroup.mk w)) =
          toSkeleton ((homotopyClass n).obj (crossingProduct w)) := by
  have hU := isUnitFactorization_unitMatrixFactorization n
  obtain ⟨l⟩ := hU.nonempty_leftUnitor
  obtain ⟨r⟩ := hU.nonempty_rightUnitor
  obtain ⟨M, ⟨τ⟩, ⟨ε⟩⟩ := exists_monoidalCategory_convolution _ l r
  let f (w : List (Fin (n - 1) × Bool)) := toSkeleton ((homotopyClass n).obj (crossingProduct w))
  have h1 : f [] = 1 := (congr_toSkeleton_of_iso
    ((nonempty_crossingProduct_iso []).some ≪≫ ε.symm)).trans Skeleton.one_eq.symm
  have h2 (a w) : f (a :: w) = f [a] * f w := by
    cases w with
    | nil => exact (congrArg (f [a] * ·) h1).trans (mul_one _) |>.symm
    | cons b w =>
      exact (congr_toSkeleton_of_iso (τ.app (_, _)).symm).trans (Skeleton.toSkeleton_tensorObj _ _)
  have h3 (v w) : f (v ++ w) = f v * f w := by
    induction v with
    | nil => rw [List.nil_append, h1, one_mul]
    | cons a v ih => rw [List.cons_append, h2, ih, h2 a v, mul_assoc]
  have h4 {v w} (h : BraidGroup.mk n (FreeGroup.mk v) = BraidGroup.mk n (FreeGroup.mk w)) :
      f v = f w := Quotient.sound (nonempty_crossingProduct_congr h)
  exact ⟨M, ⟨τ⟩, ⟨ε⟩,
    { toFun β := f (exists_braidWord β).choose
      map_one' := (h4 (w := []) (exists_braidWord 1).choose_spec).trans h1
      map_mul' β γ := (h4 (by
        rw [(exists_braidWord _).choose_spec, ← FreeGroup.mul_mk, map_mul,
          (exists_braidWord β).choose_spec, (exists_braidWord γ).choose_spec])).trans (h3 _ _) },
    fun w => h4 (exists_braidWord _).choose_spec⟩

end OblomkovRozansky

end
