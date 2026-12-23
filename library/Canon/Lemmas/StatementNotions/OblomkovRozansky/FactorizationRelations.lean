/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.BraidRelationsConcrete
import Canon.Lemmas.OblomkovRozansky.BraidToSheaf
import Canon.Lemmas.OblomkovRozansky.InverseRelation
import Canon.Lemmas.OblomkovRozansky.TraceInvariance
import Canon.Lemmas.StatementNotions.OblomkovRozansky.MatrixStabilisation

/-!
# The relations of the braid factorizations

The crossings of any choice of stabilisations satisfy the relations of the braid group.  The file
does without the complex of a braid, so that it can also serve beside variants of that definition.

## Main results

* `OblomkovRozansky.braidFactorization_relations`.
-/

noncomputable section

open CategoryTheory MatrixFactorization Braid

namespace OblomkovRozansky

variable {n : ℕ}

/-- For any stabilisations of the unit and of the crossings, the braid factorizations of words are
the products in a monoidal category with the relations of the braid group. -/
theorem braidFactorization_relations
    {U : MixedFactorization (configurationSpace n 2) (potential n)}
    {P N : Fin (n - 1) → MixedFactorization (configurationSpace n 2) (potential n)}
    (hU : IsUnitFactorization U) (hP : ∀ i, IsPositiveCrossing i (P i))
    (hN : ∀ i, IsNegativeCrossing i (N i)) :
    (∃ M : MonoidalCategory (ConvolutionCategory n),
      Nonempty (@MonoidalCategory.tensor _ _ M ≅ convolution n) ∧
        Nonempty (M.tensorUnit ≅ (homotopyClass n).obj U)) ∧
    (∀ i, Nonempty ((convolution n).obj ((homotopyClass n).obj (P i), (homotopyClass n).obj (N i)) ≅
        (homotopyClass n).obj U) ∧
      Nonempty ((convolution n).obj ((homotopyClass n).obj (N i), (homotopyClass n).obj (P i)) ≅
        (homotopyClass n).obj U)) ∧
    (∀ i j : Fin (n - 1), i.val + 2 ≤ j.val →
      Nonempty ((convolution n).obj ((homotopyClass n).obj (P i), (homotopyClass n).obj (P j)) ≅
        (convolution n).obj ((homotopyClass n).obj (P j), (homotopyClass n).obj (P i)))) ∧
    (∀ i j : Fin (n - 1), i.val + 1 = j.val →
      Nonempty ((convolution n).obj ((convolution n).obj
          ((homotopyClass n).obj (P i), (homotopyClass n).obj (P j)), (homotopyClass n).obj (P i)) ≅
        (convolution n).obj ((convolution n).obj ((homotopyClass n).obj (P j),
          (homotopyClass n).obj (P i)), (homotopyClass n).obj (P j)))) ∧
    (∀ w w', Nonempty ((homotopyClass n).obj (braidFactorization U P N (w ++ w')) ≅
      (convolution n).obj ((homotopyClass n).obj (braidFactorization U P N w),
        (homotopyClass n).obj (braidFactorization U P N w')))) ∧
    (∀ w w', BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w') →
      Nonempty ((homotopyClass n).obj (braidFactorization U P N w) ≅
        (homotopyClass n).obj (braidFactorization U P N w')) ∧
      Nonempty ((closureFunctor n).obj ((homotopyClass n).obj (braidFactorization U P N w)) ≅
        (closureFunctor n).obj ((homotopyClass n).obj (braidFactorization U P N w')))) := by
  let cl := (homotopyClass n).obj
  let conv := fun X Y => (convolution n).obj (X, Y)
  have hPN i := nonempty_iso_convolutionObj_positive_negative hU (hP i) (hN i)
  have hNP i := nonempty_iso_convolutionObj_negative_positive hU (hP i) (hN i)
  obtain ⟨-, -, -, -, happ, hwd⟩ := braid_to_sheaf_of_crossing_relations hU hNP hPN
    (fun i j h => nonempty_iso_far h (hN i) (hN j)) fun i j h => nonempty_iso_cubic h (hN i) (hN j)
  let D := fun w => cl (braidFactorization U N P w)
  have one (i) : Nonempty (D [(i, false)] ≅ cl (P i)) :=
    hU.nonempty_rightUnitor.map fun r => r.app (cl (P i))
  have mul {w w' X Y} (a : Nonempty (D w ≅ X)) (b : Nonempty (D w' ≅ Y)) :
      Nonempty (D (w ++ w') ≅ conv X Y) :=
    (happ w w').elim fun c => a.elim fun a => b.map fun b => c ≪≫ (convolution n).mapIso (a.prod b)
  have word {w w' X Y} (a : Nonempty (D w ≅ X)) (b : Nonempty (D w' ≅ Y))
      (h : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
      Nonempty (X ≅ Y) :=
    (hwd w w' h).1.elim fun c => a.elim fun a => b.map fun b => a.symm ≪≫ c ≪≫ b
  exact braid_to_sheaf_of_crossing_relations hU hPN hNP
    (fun i j h => word (mul (one i) (one j)) (mul (one j) (one i))
      (congrArg (·⁻¹) (BraidGroup.σ_comm h).symm))
    fun i j h => word (mul (mul (one i) (one j)) (one i)) (mul (mul (one j) (one i)) (one j))
      (congrArg (·⁻¹) (BraidGroup.σ_braid h))

end OblomkovRozansky
