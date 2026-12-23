/-
The 2-unitors of a dicategory object made of multiples of isomorphisms of 2-cells.
-/
import Canon.Lemmas.Supplements.ScaledSides
import Canon.StatementNotions.Dicategory.Tricategory.TwoUnitors

/-!
# 2-unitors multiplied by scalars

The 2-unitors of the tricategory of a dicategory object are made of isomorphisms of 2-cells over the
associator. When one of these is multiplied by a scalar, so is the result.

## Main results

* `Supplements.ScaledCells.left_over`, `Supplements.ScaledCells.middle_over`,
  `Supplements.ScaledCells.right_over`: the 2-unitors made of multiples.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults StatementNotions StatementNotions.HomBicategory
open FurtherNotions.TricategoryScalar (Scalar)

namespace Supplements.ScaledCells

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b c : ZeroCell C}
  (s : Scalar (composition C)) (A : HomBicategory C a b) (B : HomBicategory C b c)

theorem left_over : (besideId (leftOne A) B ≪≫ sideCell (assocTight (idOne C a) A B)
      (over s (idExpandL A B)) (isOver_over s (isOver_idExpandL A B))).symm =
    ((twoUnitors C).left A B).symm ≪≫ s.app _ :=
  (congrArg Iso.symm (beside_left_over s A B)).trans (symm_over s _)

theorem middle_over : (besideId (rightOne A) B ≪≫ sideCell (assocTight A (idOne C b) B)
      (over s (flip A B)) (isOver_over s (isOver_flip A B)) ≪≫
        whiskerLeftIso _ (idBeside A (leftOne B)).symm).symm =
    ((twoUnitors C).middle A B).symm ≪≫ s.app _ :=
  (congrArg Iso.symm (beside_middle_over s A B)).trans (symm_over s _)

theorem right_over : (sideCell (assocTight A B (idOne C c)) (over s (idExpandR A B))
      (isOver_over s (isOver_idExpandR A B)) ≪≫
        whiskerLeftIso _ (idBeside A (rightOne B)).symm).symm =
    ((twoUnitors C).right A B).symm ≪≫ s.app _ :=
  (congrArg Iso.symm (beside_right_over s A B)).trans (symm_over s _)

end Supplements.ScaledCells
