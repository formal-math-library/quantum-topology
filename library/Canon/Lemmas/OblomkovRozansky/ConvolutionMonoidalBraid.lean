/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.ConvolutionMonoidalCategory
import Canon.OblomkovRozansky.BraidFactorization
import Canon.OblomkovRozansky.ClosureFunctor
import Canon.Braid.Basic
import Mathlib.CategoryTheory.Monoidal.Skeleton

/-!
# The factorization of a braid

If a unit and crossings satisfy the relations of the braid group up to isomorphism, the isomorphism
classes of the crossings are units of the monoid of classes under convolution, and so give a
homomorphism of the braid group; the class of the factorization of a word is its value at the
braid of the word.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `OblomkovRozansky.braid_to_sheaf_of_relations`: the conclusions on the monoidal structure and
  on words, from natural unitors and the relations.
-/

noncomputable section

open CategoryTheory MatrixFactorization Braid MonoidalCategory

namespace OblomkovRozansky

variable {n : ℕ}

/-- Natural unitors and the relations of the braid group make the homotopy category monoidal, and
make the class of the factorization of a word multiplicative and a function of its braid. -/
theorem braid_to_sheaf_of_relations
    (U : MixedFactorization (configurationSpace n 2) (potential n))
    (P N : Fin (n - 1) → MixedFactorization (configurationSpace n 2) (potential n))
    (l : Prod.sectR ((homotopyClass n).obj U) (ConvolutionCategory n) ⋙ convolution n ≅ 𝟭 _)
    (r : Prod.sectL (ConvolutionCategory n) ((homotopyClass n).obj U) ⋙ convolution n ≅ 𝟭 _)
    (hPN : ∀ i, Nonempty ((homotopyClass n).obj (convolutionObj (P i) (N i))
        ≅ (homotopyClass n).obj U))
    (hNP : ∀ i, Nonempty ((homotopyClass n).obj (convolutionObj (N i) (P i))
        ≅ (homotopyClass n).obj U))
    (hfar : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val →
      Nonempty ((homotopyClass n).obj (convolutionObj (P i) (P j))
          ≅ (homotopyClass n).obj (convolutionObj (P j) (P i))))
    (hbraid : ∀ i j : Fin (n - 1), i.val + 1 = j.val →
      Nonempty ((homotopyClass n).obj (convolutionObj (convolutionObj (P i) (P j)) (P i)) ≅
        (homotopyClass n).obj (convolutionObj (convolutionObj (P j) (P i)) (P j)))) :
    (∃ M : MonoidalCategory (
        LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false)),
      Nonempty (@MonoidalCategory.tensor _ _ M ≅ convolution n) ∧
        Nonempty (M.tensorUnit ≅ (homotopyClass n).obj U)) ∧
    (∀ w w', Nonempty ((homotopyClass n).obj (braidFactorization U P N (w ++ w')) ≅
      (convolution n).obj ((homotopyClass n).obj (braidFactorization U P N w),
        (homotopyClass n).obj (braidFactorization U P N w')))) ∧
    (∀ w w', BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w') →
      Nonempty ((homotopyClass n).obj (braidFactorization U P N w) ≅
          (homotopyClass n).obj (braidFactorization U P N w')) ∧
        Nonempty ((closureFunctor n).obj ((homotopyClass n).obj (braidFactorization U P N w)) ≅
          (closureFunctor n).obj ((homotopyClass n).obj (braidFactorization U P N w')))) := by
  have hM := exists_monoidalCategory_convolution _ l r
  refine ⟨hM, ?_⟩
  obtain ⟨M, ⟨τ⟩, ⟨ε⟩⟩ := hM
  let s : MixedFactorization (configurationSpace n 2) (potential n) →
      Skeleton (ConvolutionCategory n) := fun X => toSkeleton ((homotopyClass n).obj X)
  have hone : s U = 1 :=
    (congr_toSkeleton_of_iso ε.symm).trans Skeleton.one_eq.symm
  have hmul : ∀ X Y, s (convolutionObj X Y) = s X * s Y := fun X Y =>
    (congr_toSkeleton_of_iso (τ.app ((homotopyClass n).obj X, (homotopyClass n).obj Y)).symm).trans
      (Skeleton.toSkeleton_tensorObj _ _)
  let u : Fin (n - 1) → (Skeleton (ConvolutionCategory n))ˣ := fun i =>
    ⟨s (P i), s (N i), by rw [← hmul, ← hone]; exact Quotient.sound (hPN i),
      by rw [← hmul, ← hone]; exact Quotient.sound (hNP i)⟩
  have hu : ∀ q ∈ artinRelators n, FreeGroup.lift u q = 1 := by
    rintro q (⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩)
    all_goals
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [mul_inv_eq_one]
      apply Units.ext
      simp only [Units.val_mul, u, ← hmul]
    · exact Quotient.sound (hfar i j hij)
    · exact Quotient.sound (hbraid i j hij)
  let φ : BraidGroup n →* (Skeleton (ConvolutionCategory n))ˣ := PresentedGroup.toGroup hu
  have hval : ∀ w, s (braidFactorization U P N w) = φ (BraidGroup.mk n (FreeGroup.mk w)) := by
    intro w
    show _ = ((FreeGroup.lift u (FreeGroup.mk w) : (Skeleton (ConvolutionCategory n))ˣ) :
      Skeleton (ConvolutionCategory n))
    rw [FreeGroup.lift_mk]
    induction w with
    | nil => exact hone
    | cons a w ih =>
      rw [List.map_cons, List.prod_cons, Units.val_mul, ← ih]
      refine (hmul _ _).trans ?_
      cases a.2 <;> rfl
  have hiso : ∀ {X Y : ConvolutionCategory n}, toSkeleton X = toSkeleton Y → Nonempty (X ≅ Y) :=
    fun h => (toSkeleton_eq_iff.1 h).map (· ≪≫ fromSkeletonToSkeletonIso _)
  refine ⟨fun w w' => hiso ?_, fun w w' h => ?_⟩
  · show s _ = s (convolutionObj (braidFactorization U P N w) (braidFactorization U P N w'))
    rw [hmul, hval, hval, hval, ← Units.val_mul, ← map_mul, ← map_mul]
    rfl
  · obtain ⟨e⟩ : Nonempty _ := hiso
      ((hval w).trans ((congrArg (fun b => (φ b).val) h).trans (hval w').symm))
    exact ⟨⟨e⟩, ⟨(closureFunctor n).mapIso e⟩⟩

end OblomkovRozansky
