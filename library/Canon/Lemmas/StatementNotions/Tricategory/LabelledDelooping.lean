/-
A tricategory whose 3-morphisms are the elements of a commutative group.
-/
import Canon.Lemmas.StatementNotions.Dicategory.CompanionLabels
import Canon.Lemmas.StatementNotions.Trifunctor.SymmetricCocycles
import Canon.StatementNotions.Dicategory.HomotopyTwoCategory.Delooping
import Mathlib.Tactic.Ring

/-!
# A tricategory with labelled 3-morphisms

The delooping of the dicategory object with one 0-cell, one 1-cell and the elements of a commutative
group `A` as 2-cells has one object, one 1-morphism and one 2-morphism. Its 3-morphisms are the
elements of `A`.

## Main definitions

* `StatementNotions.cellsDelooping A`: this tricategory.
* `StatementNotions.cellsLabelling A`: the labels of its 3-morphisms.
* `StatementNotions.cocycleFunctor`: the pseudofunctor of a cocycle to its endomorphisms.
-/

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults AlgebraicTricategory
open scoped CategoryTheory.Prod

namespace StatementNotions

open HomotopyTwoCategory

variable (A : Type) [CommGroup A]

/-- The tricategory with one object, one 1-morphism, one 2-morphism and the elements of `A` as
3-morphisms. -/
abbrev cellsDelooping : AlgebraicTricategory.{0, 0, 0, 0} :=
  delooping (LabelledCells.dicategory PUnit.{1} A)

instance (a b : (cellsDelooping A).Obj) : Subsingleton ((cellsDelooping A).Hom a b) :=
  ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ => rfl⟩

instance (a b : (cellsDelooping A).Obj) (x y : (cellsDelooping A).Hom a b) : Unique (x ⟶ y) where
  default := ⟨⟨(⟨⟨⟩⟩ : DegreeCategory (MonoidHom.id PUnit)), DegreeCategory.ext rfl,
    DegreeCategory.ext rfl⟩⟩
  uniq := fun ⟨⟨_⟩, _, _⟩ => rfl

variable {A} in
theorem bijective_label {X Y : HomotopyTwoCategory (LabelledCells.dicategory PUnit.{1} A)}
    (f g : X ⟶ Y) : Function.Bijective (label (f := f) (g := g)) := by
  have : Subsingleton (X ⟶ Y) := ⟨fun ⟨⟨_⟩, _, _⟩ ⟨⟨_⟩, _, _⟩ => rfl⟩
  obtain rfl := Subsingleton.elim f g
  refine ⟨Quotient.ind₂ fun η θ h => ?_, fun x => ⟨labelled f x, rfl⟩⟩
  exact congrArg (Quotient.mk _) (Subtype.ext (DegreeCategory.ext (Prod.ext
    ((congrArg DegreeCategory.val η.2.1).trans (congrArg DegreeCategory.val θ.2.1).symm) h)))

/-- The labels of the 3-morphisms. -/
def cellsLabelling : Labelling (cellsDelooping A) A where
  label := HomotopyTwoCategory.label (N := PUnit) (A := A)
  map_comp := label_comp
  map_whiskerLeft f _ _ η := label_whiskerLeft f η
  map_whiskerRight := label_whiskerRight
  map_assoc _ _ _ := label_eq_one_of_isCompanionClass (isCompanionClass_companionIso _ _ _)
  map_left _ := rfl
  map_right _ := rfl
  map_product η := Quotient.inductionOn₂ (motive := fun η θ =>
    HomotopyTwoCategory.label ((tensor (LabelledCells.dicategory PUnit A)).map₂ (η ×ₘ θ)) =
      HomotopyTwoCategory.label η * HomotopyTwoCategory.label θ) η.1 η.2
        fun h k => congrArg Prod.snd (HomBicategory.isTensorTwo_tensorTwo h k).choose.hom.down
  map_mapId x := label_tensorIdIso x.1 x.2
  map_mapComp f g := label_eq_one_of_isCompanionClass (isCompanionClass_tensor_mapComp f g)
  map_associator f := label_companionSquare (isOver_assocOneIso f)
  map_leftUnitor f := label_companionSquare (isOver_leftUnitorOne f)
  map_rightUnitor f := label_companionSquare (isOver_rightUnitorOne f)
  map_pentagonator f g h k :=
    have h : HasLabelOne ((pentagonator (LabelledCells.dicategory PUnit A)).1 f g h k) :=
      .trans (.symm (.liftComp (.liftTensor (.refl _) (.companionId k)) (.liftComp (.refl _)
        (.liftTensor (.companionId f) (.refl _))))) (.trans (.eqToIso _) (.liftComp (.refl _)
          (.refl _)))
    h
  map_middleUnit f g :=
    have h : HasLabelOne ((middleTwoUnitor (LabelledCells.dicategory PUnit A)).1 f g) :=
      .trans (.symm (.liftTensor (.refl _) (.companionId g))) (.trans (.eqToIso _)
        (.liftComp (.refl _) (.liftTensor (.companionId f) (.refl _))))
    h.symm
  map_unitId _ := rfl
  bijective := bijective_label

open OneLabel

variable {A} in
/-- The pseudofunctor of a cocycle on a commutative monoid: the composition isomorphisms are the
values of the cocycle. -/
def cocycleFunctor {L : Type} [AddCommMonoid L] {c : L → L → A} (hc : IsCocycle c) :
    (oneObject L).obj (1 : ℕ) ⥤ᵖ HomotopyTwoCategory (LabelledCells.dicategory PUnit.{1} A) :=
  ofCocycle hc (cellsLabelling A) (PUnit.unit : PUnit.{1})

end StatementNotions
