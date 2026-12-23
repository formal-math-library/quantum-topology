import Canon.Lemmas.TensorCat.DoubleDualLoop

/-!
# Double dual loops for the left duals that a braiding makes of right duals

In a braided monoidal category with right duals, the braiding makes the right dual `Xᘁ` of an
object `X` a left dual of `X` as well (`BraidedCategory.leftRigidCategoryOfRightRigidCategory`,
with the pairing `BraidedCategory.exactPairing_swap`).  For these left duals the two double
duals of `X` are the same object `(Xᘁ)ᘁ`, and the loops on the two sides can be compared.

* `TensorCat.leftDualLoop_eq_rightDualLoop_of_braidedDuals`: the loop of the left dual through
  a crossing `t` is the loop of the right dual through a crossing `t'` as soon as `t` followed
  by the braiding and `t'` preceded by the braiding agree under the evaluation of `X`.
* `TensorCat.leftDualLoop_braiding_hom_eq_rightDualLoop`,
  `TensorCat.leftDualLoop_braiding_inv_eq_rightDualLoop`: the loops through the braiding agree
  on the two sides, and so do the loops through the inverse braiding.  No twist is needed.
* `TensorCat.IsRibbon.doubleDualIso_fst_hom_eq_snd_hom_of_braidedDuals`: for this choice of left
  duals the two isomorphisms of every index of `TensorCat.IsRibbon.doubleDualIso` are the same
  morphism.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- With the left duals that the braiding makes of the right duals, the loop `X ⟶ (Xᘁ)ᘁ` of
the left dual through a crossing `t : Xᘁ ⊗ X ⟶ X ⊗ Xᘁ` is the loop of the right dual through a
crossing `t' : X ⊗ Xᘁ ⟶ Xᘁ ⊗ X`, provided that `t` followed by the braiding `c_{X,Xᘁ}` and
`t'` preceded by the braiding `c_{Xᘁ,X}` have the same composite with the evaluation of `X`. -/
theorem leftDualLoop_eq_rightDualLoop_of_braidedDuals (X : C)
    (t : (Xᘁ : C) ⊗ X ⟶ X ⊗ (Xᘁ : C)) (t' : X ⊗ (Xᘁ : C) ⟶ (Xᘁ : C) ⊗ X)
    (h : t ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C) =
      (β_ (Xᘁ : C) X).hom ≫ t' ≫ ε_ X (Xᘁ : C)) :
    @leftDualLoop C _ _ leftRigidCategoryOfRightRigidCategory X t = rightDualLoop X t' := by
  apply @eq_of_whiskerLeft_comp_evaluation_eq C _ _ X (Xᘁ : C) ((Xᘁ : C)ᘁ : C)
    (exactPairing_swap (Xᘁ : C) ((Xᘁ : C)ᘁ : C))
  have hu := @whiskerLeft_leftDualLoop_comp_evaluation C _ _
    leftRigidCategoryOfRightRigidCategory X t
  have hw := rightDualLoop_whiskerRight_comp_evaluation X t'
  refine hu.trans ?_
  change t ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C) =
    (Xᘁ : C) ◁ rightDualLoop X t' ≫ (β_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)).hom ≫
      ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)
  rw [braiding_naturality_right_assoc, hw, h]

/-- With the left duals that the braiding makes of the right duals, the loop of the left dual
through the braiding `c_{Xᘁ,X}` is the loop of the right dual through the braiding
`c_{X,Xᘁ}`, the Drinfeld morphism. -/
theorem leftDualLoop_braiding_hom_eq_rightDualLoop (X : C) :
    @leftDualLoop C _ _ leftRigidCategoryOfRightRigidCategory X (β_ (Xᘁ : C) X).hom =
      rightDualLoop X (β_ X (Xᘁ : C)).hom :=
  leftDualLoop_eq_rightDualLoop_of_braidedDuals X _ _ rfl

/-- With the left duals that the braiding makes of the right duals, the loop of the left dual
through the inverse braiding `c_{X,Xᘁ}⁻¹` is the loop of the right dual through the inverse
braiding `c_{Xᘁ,X}⁻¹`. -/
theorem leftDualLoop_braiding_inv_eq_rightDualLoop (X : C) :
    @leftDualLoop C _ _ leftRigidCategoryOfRightRigidCategory X (β_ X (Xᘁ : C)).inv =
      rightDualLoop X (β_ (Xᘁ : C) X).inv :=
  leftDualLoop_eq_rightDualLoop_of_braidedDuals X _ _ (by simp)

/-- With the left duals that the braiding makes of the right duals, the two isomorphisms
`X ≅ ᘁ(ᘁX)` and `X ≅ (Xᘁ)ᘁ` of each index are the same morphism `X ⟶ (Xᘁ)ᘁ`. -/
theorem IsRibbon.doubleDualIso_fst_hom_eq_snd_hom_of_braidedDuals {ν : 𝟭 C ≅ 𝟭 C}
    (hν : IsRibbon ν.symm) (a : SignType) (X : C) :
    (@IsRibbon.doubleDualIso C _ _ _ rigidCategoryOfRightRigidCategory ν hν a X).1.hom =
      (@IsRibbon.doubleDualIso C _ _ _ rigidCategoryOfRightRigidCategory ν hν a X).2.hom := by
  cases a
  · exact congrArg (fun f => ν.inv.app X ≫ f) (leftDualLoop_braiding_hom_eq_rightDualLoop X)
  · exact leftDualLoop_braiding_inv_eq_rightDualLoop X
  · exact leftDualLoop_braiding_hom_eq_rightDualLoop X

end TensorCat
