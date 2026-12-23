/-
The presented ribbon category with crossings identified with their inverses.
-/
import Canon.Lemmas.StatementNotions.RelativeCobordism.BraidedQuotient
import Canon.Lemmas.Tangle.Ribbon.Twist

/-!
# The presented symmetric category

The quotient of the presented ribbon category `TangleB.RibbonCat` in which every crossing of two
strands is identified with the opposite crossing. All braidings of the quotient are then their own
inverses.

## Main definitions

* `TangleB.SymCat`: the presented symmetric category.
* `TangleB.SymCat.proj`: the projection from the presented ribbon category.

## Main results

* `TangleB.SymCat.braiding_braiding`: the category is symmetric.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace TangleB

namespace SymCat

/-- A crossing is identified with the opposite crossing. -/
inductive Flip : HomRel RibbonCat
  | mk (s t : Bool) : Flip (RibbonCat.X s t).hom (RibbonCat.X t s).inv

end SymCat

/-- The presented symmetric category: the presented ribbon category with crossings identified with
the opposite crossings. -/
abbrev SymCat : Type := MonoidalQuotient SymCat.Flip

namespace SymCat

/-- The projection from the presented ribbon category. -/
abbrev proj : RibbonCat ⥤ SymCat := MonoidalQuotient.functor Flip

theorem obj_induction {P : SymCat → Prop} (unit : P (𝟙_ SymCat))
    (tensor : ∀ (s : Bool) (w : SymCat), P w → P (proj.obj (RibbonCat.pt s) ⊗ w)) (w : SymCat) :
    P w :=
  RibbonCat.obj_induction (P := P) unit tensor w

theorem braiding_pt_pt (s t : Bool) :
    (β_ (proj.obj (RibbonCat.pt s)) (proj.obj (RibbonCat.pt t))).hom =
      proj.map (RibbonCat.X s t).hom :=
  congrArg (fun i : _ ≅ _ => proj.map i.hom) (RibbonCat.braiding_pt_pt s t)

theorem braiding_braiding_pt_pt (s t : Bool) :
    (β_ (proj.obj (RibbonCat.pt s)) (proj.obj (RibbonCat.pt t))).hom ≫
      (β_ (proj.obj (RibbonCat.pt t)) (proj.obj (RibbonCat.pt s))).hom = 𝟙 _ := by
  rw [braiding_pt_pt, braiding_pt_pt, MonoidalQuotient.functor_map_eq (Flip.mk s t)]
  exact congrArg (Quot.mk _) (RibbonCat.X t s).inv_hom_id

/-- In a braided category, the objects that cross a given object symmetrically are closed under
products. -/
theorem braiding_braiding_tensor {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {X Y Z : C} (hX : (β_ X Z).hom ≫ (β_ Z X).hom = 𝟙 _)
    (hY : (β_ Y Z).hom ≫ (β_ Z Y).hom = 𝟙 _) :
    (β_ (X ⊗ Y) Z).hom ≫ (β_ Z (X ⊗ Y)).hom = 𝟙 _ := by
  rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, hX]
  simp [← MonoidalCategory.whiskerLeft_comp_assoc, hY]

theorem braiding_braiding_symm {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {X Y : C} (h : (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _) :
    (β_ Y X).hom ≫ (β_ X Y).hom = 𝟙 _ := by
  rw [← cancel_epi (β_ X Y).hom, reassoc_of% h, Category.comp_id]

theorem braiding_braiding_unit {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] (X : C) : (β_ X (𝟙_ C)).hom ≫ (β_ (𝟙_ C) X).hom = 𝟙 _ := by
  simp

theorem braiding_braiding (v w : SymCat) : (β_ v w).hom ≫ (β_ w v).hom = 𝟙 _ := by
  have key : ∀ (s : Bool) (w : SymCat), (β_ (proj.obj (RibbonCat.pt s)) w).hom ≫
      (β_ w (proj.obj (RibbonCat.pt s))).hom = 𝟙 _ := by
    intro s w
    induction w using obj_induction with
    | unit => exact braiding_braiding_unit _
    | tensor t w ih =>
      exact braiding_braiding_symm (braiding_braiding_tensor (braiding_braiding_pt_pt t s)
        (braiding_braiding_symm ih))
  induction v using obj_induction with
  | unit => simp
  | tensor s v ih => exact braiding_braiding_tensor (key s w) ih

/-- All braidings of the quotient are their own inverses. -/
noncomputable instance : SymmetricCategory SymCat where
  symmetry := braiding_braiding

end SymCat

end TangleB
