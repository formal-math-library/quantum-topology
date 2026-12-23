/-
Tricategories with an abelian group of 3-morphisms.
-/
import Canon.Lemmas.Bicategory.DoubleDeloopMonoidal
import Canon.Lemmas.StatementNotions.Tricategory.ConstantUnit
import Mathlib.Tactic.Ring

/-!
# The triple delooping of an abelian group

* `StatementNotions.tripleDeloop c m p`: the tricategory `B³A` with one object, one 1-morphism, one
  2-morphism, and the elements of an abelian group `A` as 3-morphisms. The interchange of two
  composites is `-c`, the middle unit cells are `m`, and the pentagonator is `p`.
-/

universe u w v u'

noncomputable section

open CategoryTheory AlgebraicTricategory
open CategoryTheory.Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions

open DoubleDeloop

variable {A : Type u} [AddCommGroup A]

/-- The tricategory with one object, one 1-morphism, one 2-morphism, and the elements of an abelian
group as 3-morphisms. -/
abbrev tripleDeloop (c m p : A) : AlgebraicTricategory.{u, 0, 0, 0} where
  Obj := PUnit.{1}
  Hom _ _ := DoubleDeloop A
  comp _ _ _ := (monoidalBicategory c 0 0 0 m p).tensor
  id _ := Pseudofunctor.constPt (monoidalBicategory c 0 0 0 m p).tensorUnit.unit
  associator _ _ _ _ := (monoidalBicategory c 0 0 0 m p).associator
  leftUnitor _ _ := constantLeft (monoidalBicategory c 0 0 0 m p).tensorUnit.leftUnitor
  rightUnitor _ _ := constantRight (monoidalBicategory c 0 0 0 m p).tensorUnit.rightUnitor
  pentagonator := (monoidalBicategory c 0 0 0 m p).pentagonator.app
  pentagonator_naturality := (monoidalBicategory c 0 0 0 m p).pentagonator.naturality
  middleUnit := (monoidalBicategory c 0 0 0 m p).twoUnitors.middleApp
  middleUnit_naturality := (monoidalBicategory c 0 0 0 m p).twoUnitors.middle_naturality
  leftUnit := (monoidalBicategory c 0 0 0 m p).twoUnitors.leftApp
  leftUnit_naturality := (monoidalBicategory c 0 0 0 m p).twoUnitors.left_naturality
  rightUnit := (monoidalBicategory c 0 0 0 m p).twoUnitors.rightApp
  rightUnit_naturality := (monoidalBicategory c 0 0 0 m p).twoUnitors.right_naturality
  associahedron := fun f g h k l => (monoidalBicategory c 0 0 0 m p).associahedron f g h k l
  unitPrisms := ⟨fun f g h => (monoidalBicategory c 0 0 0 m p).unitPrism₂ f g h,
    fun f g h => (monoidalBicategory c 0 0 0 m p).unitPrism₃ f g h⟩

section Values

variable {Obj : Type} {c m p : A} {a b d k : Obj} {f f' f'' g g' g'' h h' : DoubleDeloop A}

@[simp] theorem val_compHomIso {x x' : f ⟶ f'} {y y' : g ⟶ g'} (e₁ : x ≅ x') (e₂ : y ≅ y') :
    val A (compHomIso (Obj := Obj) (Hom := fun _ _ => DoubleDeloop A)
      (fun _ _ _ => (monoidalBicategory c 0 0 0 m p).tensor) (a := a) (b := b) (c := d)
        e₁ e₂).hom = val A e₁.hom + val A e₂.hom :=
  rfl

@[simp] theorem val_compTensorator (x : f ⟶ f') (x' : f' ⟶ f'') (y : g ⟶ g') (y' : g' ⟶ g'') :
    val A (compTensorator (Obj := Obj) (Hom := fun _ _ => DoubleDeloop A)
      (fun _ _ _ => (monoidalBicategory c 0 0 0 m p).tensor) (a := a) (b := b) (c := d)
        x x' y y').hom = -c :=
  rfl

@[simp] theorem val_assocNat (x : f ⟶ f') (y : g ⟶ g') (z : h ⟶ h') :
    val A (assocNat (Obj := Obj) (Hom := fun _ _ => DoubleDeloop A)
      (fun _ _ _ _ => (monoidalBicategory c 0 0 0 m p).associator) (a := a) (b := b) (c := d)
        (d := k) x y z).hom = 0 :=
  sub_self c

@[simp] theorem val_pentagonator (x y z t : DoubleDeloop A) :
    val A ((monoidalBicategory c 0 0 0 m p).pentagonator.app x y z t).hom = p :=
  rfl

@[simp] theorem val_middleApp (x y : DoubleDeloop A) :
    val A ((monoidalBicategory c 0 0 0 m p).twoUnitors.middleApp x y).hom = m :=
  rfl

end Values

end StatementNotions
