import Mathlib.CategoryTheory.Bicategory.Product
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.Data.ZMod.Basic

namespace Disc3Unit

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

/-- Objects of the model: the elements of `ℤ/3`. -/
@[ext] structure Disc3 : Type where
  /-- The element of `ℤ/3`. -/
  pt : ZMod 3

/-- The 2-cells between two 1-cells `a ⟶ b` are the elements of `ℤ/3`, composed by addition. -/
instance instCategoryPLift (a b : Disc3) : Category.{0} (PLift (a = b)) where
  Hom _ _ := ZMod 3
  id _ := (0 : ZMod 3)
  comp x y := (x + y : ZMod 3)
  id_comp x := zero_add (x : ZMod 3)
  comp_id x := add_zero (x : ZMod 3)
  assoc x y z := add_assoc (x : ZMod 3) y z

/-- The invertible 2-cell with value `x` (its inverse has value `-x`). -/
def isoOf {a b : Disc3} {f g : PLift (a = b)} (x : ZMod 3) : f ≅ g :=
  ⟨x, -x, add_neg_cancel x, neg_add_cancel x⟩

/-- `x = 0 + (x + 0)` in `ℤ/3`. -/
theorem eq_zero_add_add_zero (x : ZMod 3) : x = 0 + (x + 0) := by rw [zero_add, add_zero]

/-- The bicategory `Disc3`: whiskering is the identity on values, structure cells are `0`. -/
instance instBicategory : Bicategory.{0, 0} Disc3 where
  Hom a b := PLift (a = b)
  id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := isoOf 0
  leftUnitor _ := isoOf 0
  rightUnitor _ := isoOf 0
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; exact eq_zero_add_add_zero _
  comp_whiskerLeft := by intros; exact eq_zero_add_add_zero _
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; exact eq_zero_add_add_zero _
  whiskerRight_comp := by intros; exact eq_zero_add_add_zero _
  whisker_assoc := by intros; exact eq_zero_add_add_zero _
  whisker_exchange := by
    intro _ _ _ _ _ _ _ η θ
    exact add_comm (show ZMod 3 from θ) (show ZMod 3 from η)
  pentagon := by intros; rfl
  triangle := by intros; rfl

/-- A 2-cell of `Disc3` read as its value in `ℤ/3`. -/
def v {a b : Disc3} {f g : a ⟶ b} (η : f ⟶ g) : ZMod 3 := η

/-- 2-cells of `Disc3` are equal when their values are. -/
theorem hom₂_ext {a b : Disc3} {f g : a ⟶ b} {η θ : f ⟶ g} (h : v η = v θ) : η = θ := h

/-- The value of a vertical composite is the sum of the values. -/
@[simp] theorem v_comp {a b : Disc3} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    v (η ≫ θ) = v η + v θ := rfl

/-- The identity 2-cell has value `0`. -/
@[simp] theorem v_id {a b : Disc3} (f : a ⟶ b) : v (𝟙 f) = 0 := rfl

/-- Left whiskering keeps the value. -/
@[simp] theorem v_whiskerLeft {a b c : Disc3} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    v (f ◁ η) = v η := rfl

/-- Right whiskering keeps the value. -/
@[simp] theorem v_whiskerRight {a b c : Disc3} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    v (η ▷ h) = v η := rfl

/-- The associator has value `0`. -/
@[simp] theorem v_associator_hom {a b c d : Disc3} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    v (α_ f g h).hom = 0 := rfl

/-- The inverse associator has value `0`. -/
@[simp] theorem v_associator_inv {a b c d : Disc3} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    v (α_ f g h).inv = 0 := neg_zero

/-- The left unitor has value `0`. -/
@[simp] theorem v_leftUnitor_hom {a b : Disc3} (f : a ⟶ b) : v (λ_ f).hom = 0 := rfl

/-- The inverse left unitor has value `0`. -/
@[simp] theorem v_leftUnitor_inv {a b : Disc3} (f : a ⟶ b) : v (λ_ f).inv = 0 := neg_zero

/-- The right unitor has value `0`. -/
@[simp] theorem v_rightUnitor_hom {a b : Disc3} (f : a ⟶ b) : v (ρ_ f).hom = 0 := rfl

/-- The inverse right unitor has value `0`. -/
@[simp] theorem v_rightUnitor_inv {a b : Disc3} (f : a ⟶ b) : v (ρ_ f).inv = 0 := neg_zero

/-- `isoOf x` has value `x`. -/
@[simp] theorem v_isoOf_hom {a b : Disc3} {f g : a ⟶ b} (x : ZMod 3) :
    v (isoOf x : f ≅ g).hom = x := rfl

/-- The inverse of `isoOf x` has value `-x`. -/
@[simp] theorem v_isoOf_inv {a b : Disc3} {f g : a ⟶ b} (x : ZMod 3) :
    v (isoOf x : f ≅ g).inv = -x := rfl

/-- The inverse of an invertible 2-cell has the negated value. -/
theorem v_inv {a b : Disc3} {f g : a ⟶ b} (e : f ≅ g) : v e.inv = -v e.hom := by
  have h : v e.hom + v e.inv = 0 := e.hom_inv_id
  exact eq_neg_of_add_eq_zero_right h

/-- An `eqToHom` 2-cell has value `0`. -/
@[simp] theorem v_eqToHom {a b : Disc3} {f g : a ⟶ b} (h : f = g) : v (eqToHom h) = 0 := by
  cases h
  rfl

/-- The tensor of `Disc3`: `+` on objects and on 2-cells, structure cells `0`. -/
def tensor : Disc3 × Disc3 ⥤ᵖ Disc3 where
  obj x := ⟨x.1.pt + x.2.pt⟩
  map f := ⟨by rw [f.1.down, f.2.down]⟩
  map₂ θ := v θ.1 + v θ.2
  map₂_id := by intros; rfl
  map₂_comp := by
    intro _ _ _ _ _ η θ
    exact add_add_add_comm (v η.1) (v θ.1) (v η.2) (v θ.2)
  mapId _ := isoOf 0
  mapComp _ _ := isoOf 0
  map₂_whisker_left := by
    intro _ _ _ _ _ _ η
    exact eq_zero_add_add_zero (v η.1 + v η.2)
  map₂_whisker_right := by
    intro _ _ _ _ _ η _
    exact eq_zero_add_add_zero (v η.1 + v η.2)
  map₂_associator := by intros; rfl
  map₂_left_unitor := by intros; rfl
  map₂_right_unitor := by intros; rfl

/-- The tensor adds the values of 2-cells. -/
@[simp] theorem v_tensor_map₂ {x y : Disc3 × Disc3} {f g : x ⟶ y} (θ : f ⟶ g) :
    v (tensor.map₂ θ) = v θ.1 + v θ.2 := rfl

/-- The unit comparison of the tensor has value `0`. -/
@[simp] theorem v_tensor_mapId_hom (x : Disc3 × Disc3) : v (tensor.mapId x).hom = 0 := rfl

/-- The composition comparison of the tensor has value `0`. -/
@[simp] theorem v_tensor_mapComp_hom {x y z : Disc3 × Disc3} (f : x ⟶ y) (g : y ⟶ z) :
    v (tensor.mapComp f g).hom = 0 := rfl

end Disc3Unit
