/-
The free linearisation of a bicategory.
-/
import Canon.Lemmas.Supplements.FreeLinear.Combination
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Linear.Basic

/-!
# The free linearisation of a bicategory

A bicategory `B` has a free linearisation with the same objects and 1-morphisms, whose 2-morphisms
are formal linear combinations of those of `B`.  On 2-morphisms of `B` the operations of the
linearisation are those of `B`, by definition.  So an equation between 2-morphisms of `B` can be
read in the linearisation as it stands.

## Main definitions

* `Supplements.FreeLinear.Hull k C`: a category with formal combinations of its morphisms.
* `Supplements.FreeLinear.TwoHull k B`: a bicategory with formal combinations of its
  2-morphisms.
* `Supplements.FreeLinear.isoOf`: an invertible 2-morphism of `B` in the linearisation.
-/

universe w₀ w v u

open CategoryTheory Bicategory

namespace Supplements.FreeLinear

variable (k : Type w₀) [Field k]

section Category

/-- The objects of `C`, with formal linear combinations of the morphisms of `C` as morphisms. -/
def Hull (_ : Type w₀) (C : Type u) : Type u := C

variable {C : Type u} [Category.{v} C]

instance Hull.category : Category (Hull k C) where
  Hom f g := Combination k (@Quiver.Hom C _ f g)
  id f := .of k (𝟙 (show C from f))
  comp := .map₂ fun η θ => η ≫ θ
  id_comp η := Combination.ext fun φ =>
    congrArg η.eval (funext fun _ => congrArg φ (Category.id_comp _))
  comp_id η := Combination.ext fun φ =>
    congrArg η.eval (funext fun _ => congrArg φ (Category.comp_id _))
  assoc η θ κ := Combination.ext fun φ => congrArg η.eval (funext fun _ =>
    congrArg θ.eval (funext fun _ => congrArg κ.eval (funext fun _ =>
      congrArg φ (Category.assoc _ _ _))))

instance Hull.preadditive : Preadditive (Hull k C) where
  homGroup f g := inferInstanceAs (AddCommGroup (Combination k (@Quiver.Hom C _ f g)))
  add_comp _ _ _ _ _ _ := rfl
  comp_add _ _ _ η _ _ := Combination.ext fun _ => map_add η.1 _ _

instance Hull.linear : Linear k (Hull k C) where
  homModule f g := inferInstanceAs (Module k (Combination k (@Quiver.Hom C _ f g)))
  smul_comp _ _ _ _ _ _ := rfl
  comp_smul _ _ _ η r _ := Combination.ext fun _ => map_smul η.1 r _

/-- An isomorphism of `C` in its linearisation. -/
def isoOf {C : Type u} {_ : Category.{v} C} {f g : C} (e : f ≅ g) : @Iso (Hull k C) _ f g where
  hom := .of k e.hom
  inv := .of k e.inv
  hom_inv_id := congrArg (Combination.of k) e.hom_inv_id
  inv_hom_id := congrArg (Combination.of k) e.inv_hom_id

end Category

/-- The objects and 1-morphisms of `B`, with formal linear combinations of the 2-morphisms of `B`
as 2-morphisms. -/
def TwoHull (_ : Type w₀) (B : Type u) : Type u := B

variable {B : Type u} [Bicategory.{w, v} B]

instance : Bicategory (TwoHull k B) where
  Hom a b := Hull k (@Quiver.Hom B _ a b)
  id a := 𝟙 (show B from a)
  comp f g := @CategoryStruct.comp B _ _ _ _ f g
  homCategory a b := @Hull.category k _ _ (@Bicategory.homCategory B _ a b)
  whiskerLeft f _ _ η := Combination.map (fun η => @Bicategory.whiskerLeft B _ _ _ _ f _ _ η) η
  whiskerRight η h := Combination.map (fun η => @Bicategory.whiskerRight B _ _ _ _ _ _ η h) η
  associator f g h := isoOf k (@Bicategory.associator B _ _ _ _ _ f g h)
  leftUnitor f := isoOf k (@Bicategory.leftUnitor B _ _ _ f)
  rightUnitor f := isoOf k (@Bicategory.rightUnitor B _ _ _ f)
  whiskerLeft_id _ _ := congrArg (Combination.of k) (Bicategory.whiskerLeft_id (B := B) _ _)
  whiskerLeft_comp _ _ _ _ η θ := Combination.ext fun φ => congrArg (Combination.eval η)
    (funext fun _ => congrArg (Combination.eval θ)
      (funext fun _ => congrArg φ (Bicategory.whiskerLeft_comp (B := B) _ _ _)))
  id_whiskerLeft η := Combination.ext fun φ => congrArg (Combination.eval η)
    (funext fun _ => congrArg φ (Bicategory.id_whiskerLeft (B := B) _))
  comp_whiskerLeft _ _ _ _ η := Combination.ext fun φ => congrArg (Combination.eval η)
    (funext fun _ => congrArg φ (Bicategory.comp_whiskerLeft (B := B) _ _ _))
  id_whiskerRight _ _ := congrArg (Combination.of k) (Bicategory.id_whiskerRight (B := B) _ _)
  comp_whiskerRight η θ _ := Combination.ext fun φ => congrArg (Combination.eval η)
    (funext fun _ => congrArg (Combination.eval θ)
      (funext fun _ => congrArg φ (Bicategory.comp_whiskerRight (B := B) _ _ _)))
  whiskerRight_id η := Combination.ext fun φ => congrArg (Combination.eval η)
    (funext fun _ => congrArg φ (Bicategory.whiskerRight_id (B := B) _))
  whiskerRight_comp η _ _ := Combination.ext fun φ => congrArg (Combination.eval η)
    (funext fun _ => congrArg φ (Bicategory.whiskerRight_comp (B := B) _ _ _))
  whisker_assoc _ _ _ η _ := Combination.ext fun φ => congrArg (Combination.eval η)
    (funext fun _ => congrArg φ (Bicategory.whisker_assoc (B := B) _ _ _))
  whisker_exchange η θ := Combination.ext fun φ => (Combination.eval_comm θ η _).trans <|
    congrArg (Combination.eval η) (funext fun _ => congrArg (Combination.eval θ)
      (funext fun _ => congrArg φ (Bicategory.whisker_exchange (B := B) _ _)))
  pentagon _ _ _ _ := congrArg (Combination.of k) (Bicategory.pentagon (B := B) _ _ _ _)
  triangle _ _ := congrArg (Combination.of k) (Bicategory.triangle (B := B) _ _)

instance (a b : TwoHull k B) : Preadditive (a ⟶ b) :=
  @Hull.preadditive k _ _ (@Bicategory.homCategory B _ a b)

instance (a b : TwoHull k B) : Linear k (a ⟶ b) :=
  @Hull.linear k _ _ (@Bicategory.homCategory B _ a b)

end Supplements.FreeLinear
