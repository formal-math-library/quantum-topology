/-
The braided line acting on itself on the right.
-/
import Canon.Lemmas.BraidLine
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# The braided line acting on itself

The braided line `BraidLine` acts on itself on the right by its tensor product. This file
computes the labels of the morphisms of this action, and gives the automorphism of an object
with a given label.
-/

namespace CategoryTheory.EnrichedSanity.BraidLine

open MonoidalCategory MonoidalRightAction

/-- The label of a composite of morphisms of the braided line between objects of the same
value is the sum of the labels. -/
theorem lab_comp_of_eq {a b c : BraidLine} (f : a ⟶ b) (g : b ⟶ c) (h : a.val = c.val) :
    lab (f ≫ g) = lab f + lab g := by
  rw [lab_comp, if_pos h]

/-- The automorphism of an object of the braided line with a given label. -/
def autOfLabel (a : BraidLine) (k : ℤ) : a ≅ a where
  hom := auto rfl k
  inv := auto rfl (-k)
  hom_inv_id := hom_ext (by rw [lab_comp_of_eq _ _ rfl]; exact add_neg_cancel k)
  inv_hom_id := hom_ext (by rw [lab_comp_of_eq _ _ rfl]; exact neg_add_cancel k)

/-- The automorphism `autOfLabel a k` of an object of the braided line has the label `k`. -/
theorem lab_autOfLabel_hom (a : BraidLine) (k : ℤ) : lab (autOfLabel a k).hom = k :=
  rfl

/-- The action of the braided line on itself adds the values. -/
theorem val_actionObj (a b : BraidLine) : (a ⊙ᵣ b).val = a.val + b.val :=
  rfl

/-- The morphism `a ⊴ᵣ f` of the action of the braided line on itself has the label of `f`. -/
theorem lab_actionHomRight (a : BraidLine) {b c : BraidLine} (f : b ⟶ c) :
    lab (a ⊴ᵣ f) = lab f :=
  rfl

/-- The morphism `f ⊵ᵣ a` of the action of the braided line on itself has the label of `f`. -/
theorem lab_actionHomLeft {b c : BraidLine} (f : b ⟶ c) (a : BraidLine) :
    lab (f ⊵ᵣ a) = lab f :=
  rfl

/-- For `f : a ⟶ b` and `g : c ⟶ d` in the braided line, the morphism `f ⊙ᵣₘ g` of its action on
itself has the label `lab f + lab g` when `a.val + c.val = b.val + d.val`, and `0` otherwise. -/
theorem lab_actionHom {a b c d : BraidLine} (f : a ⟶ b) (g : c ⟶ d) :
    lab (f ⊙ᵣₘ g) = if a.val + c.val = b.val + d.val then lab f + lab g else 0 :=
  rfl

/-- The associator of the action of the braided line on itself has the label `0`. -/
theorem lab_actionAssocIso_hom (a b c : BraidLine) : lab (αᵣ a b c).hom = 0 :=
  rfl

/-- The inverse of the associator of the action of the braided line on itself has the label `0`. -/
theorem lab_actionAssocIso_inv (a b c : BraidLine) : lab (αᵣ a b c).inv = 0 :=
  rfl

/-- The braiding of two objects `a` and `b` of the braided line has the label `a.val * b.val`. -/
theorem lab_braiding_hom (a b : BraidLine) : lab (β_ a b).hom = a.val * b.val :=
  rfl

/-- The inverse of the braiding of two objects `a` and `b` of the braided line has the label
`-(a.val * b.val)`. -/
theorem lab_braiding_inv (a b : BraidLine) : lab (β_ a b).inv = -(a.val * b.val) :=
  rfl

end CategoryTheory.EnrichedSanity.BraidLine
