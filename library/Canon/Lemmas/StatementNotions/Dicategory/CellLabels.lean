/-
Labels of the 2-morphisms of a homotopy 2-category.
-/
import Canon.Lemmas.StatementNotions.Dicategory.CompanionSquares
import Canon.Lemmas.StatementNotions.Dicategory.LabelledCells

/-!
# Labels of 2-morphisms

With 2-cells labelled by a commutative monoid `A`, the 2-morphisms of the homotopy 2-category have
labels in `A`. Vertical composition multiplies these labels.

## Main definitions

* `StatementNotions.HomotopyTwoCategory.label`: the label of a 2-morphism.
* `StatementNotions.HomotopyTwoCategory.labelled`: the 2-morphism with a given label.

## Main results

* `StatementNotions.HomotopyTwoCategory.label_eq_of_corresponds`: isomorphisms of 1-cells preserve
  labels.
* `StatementNotions.HomotopyTwoCategory.label_companionSquare`: the square that an isomorphism of
  1-cells fills has the label `1`.
-/

noncomputable section

namespace StatementNotions.HomotopyTwoCategory

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory HomBicategory

variable {N A : Type} [CommMonoid N] [CommMonoid A]
  {X Y Z X' Y' : HomotopyTwoCategory (LabelledCells.dicategory N A)}

/-- The label of a 2-morphism. -/
def label {f g : X ⟶ Y} : (f ⟶ g) → A :=
  Quotient.lift (fun h => (DegreeCategory.val h.1).2) fun _ _ ⟨i⟩ => congrArg Prod.snd i.hom.1.down

/-- The 2-morphism from `f` to itself with the label `x`. -/
def labelled (f : X ⟶ Y) (x : A) : f ⟶ f :=
  HomotopyOneCategory.homMk
    ⟨(⟨(DegreeCategory.val f.as.1, x)⟩ : DegreeCategory (MonoidHom.id (N × A))), rfl, rfl⟩

/-- Labels multiply along composition. -/
theorem label_comp {f g h : X ⟶ Y} (η : f ⟶ g) (θ : g ⟶ h) : label (η ≫ θ) = label η * label θ :=
  Quotient.inductionOn₂ η θ fun _ _ => rfl

/-- The inverse of a 2-morphism with the label `1` has the label `1`. -/
theorem label_inv {f g : X ⟶ Y} (η : f ≅ g) (h : label η.hom = 1) : label η.inv = 1 := by
  have := (label_comp η.hom η.inv).symm.trans (congrArg label η.hom_inv_id)
  rw [h, one_mul] at this
  exact this

/-- Corresponding 2-morphisms have the same label. -/
theorem label_eq_of_corresponds {f g : X ⟶ Y} {f' g' : X' ⟶ Y'} {p : f.as.1 ⟶ f'.as.1}
    {q : g.as.1 ⟶ g'.as.1} {x : f ⟶ g} {y : f' ⟶ g'} (h : Corresponds p q x y) :
    label x = label y := by
  obtain ⟨_, _, rfl, rfl, i, -⟩ := h
  exact congrArg Prod.snd i.hom.down

/-- The 2-morphism of an isomorphism of 1-cells has the label `1`. -/
theorem label_eq_one_of_isCompanionClass {f g : X ⟶ Y} {φ : f.as.1 ⟶ g.as.1} {x : f ⟶ g}
    (h : IsCompanionClass φ x) : label x = 1 := by
  obtain ⟨_, rfl, e, -, -⟩ := h
  exact (congrArg Prod.snd e.hom.down).symm

/-- The label of a 2-morphism with a 1-morphism on its right. -/
theorem label_whiskerRight {f g : X ⟶ Y} (η : f ⟶ g) (h : Y ⟶ Z) : label (η ▷ h) = label η :=
  Quotient.inductionOn η fun _ => rfl

/-- The label of a 2-morphism with a 1-morphism on its left. -/
theorem label_whiskerLeft {f g : X ⟶ Y} (h : Z ⟶ X) (η : f ⟶ g) : label (h ◁ η) = label η :=
  Quotient.inductionOn η fun _ => rfl

/-- The square that an isomorphism of 1-cells fills has the label `1`. -/
theorem label_companionSquare {D : X ⟶ Y} {E : X' ⟶ Y'} {φ : X.cell ⟶ X'.cell}
    {ψ : Y.cell ⟶ Y'.cell} {i : D.as.1 ⟶ E.as.1} (h : IsOver φ ψ i) :
    label (companionSquare h).hom = 1 := by
  refine (label_eq_of_corresponds (isSquare_companionSquare h)).symm.trans ?_
  rw [label_comp, label_inv _ rfl, mul_one]
  rfl

end StatementNotions.HomotopyTwoCategory
