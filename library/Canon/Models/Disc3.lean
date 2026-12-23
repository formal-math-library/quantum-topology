import Mathlib.CategoryTheory.Bicategory.Product
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

namespace Disc3Model

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

/-- The objects of `Disc3`: the residues mod 3. -/
def Disc3 : Type := ZMod 3

/-- The sum of two objects of `Disc3`, in `ℤ/3`. -/
def plus (x y : Disc3) : Disc3 := @HAdd.hAdd (ZMod 3) (ZMod 3) (ZMod 3) _ x y

/-- The 1-cells `a ⟶ b` of `Disc3`: one when `a = b`, none otherwise. -/
def Disc3Hom (a b : Disc3) : Type := PLift (a = b)

/-- The 2-cells between two parallel 1-cells of `Disc3`: `ℤ/3` under addition. -/
instance (a b : Disc3) : Category.{0} (Disc3Hom a b) where
  Hom _ _ := ZMod 3
  id _ := (0 : ZMod 3)
  comp η θ := @HAdd.hAdd (ZMod 3) (ZMod 3) (ZMod 3) _ η θ
  id_comp η := @zero_add (ZMod 3) _ η
  comp_id η := @add_zero (ZMod 3) _ η
  assoc η θ ι := @add_assoc (ZMod 3) _ η θ ι

/-- The value in `ℤ/3` of a morphism of the hom-category `Disc3Hom a b`. -/
def cval {a b : Disc3} {f g : Disc3Hom a b} (η : f ⟶ g) : ZMod 3 := η

/-- The morphism of `Disc3Hom a b` with a given value. -/
def ccell {a b : Disc3} {f g : Disc3Hom a b} (v : ZMod 3) : f ⟶ g := v

/-- Two morphisms of `Disc3Hom a b` with the same value are equal. -/
theorem cext {a b : Disc3} {f g : Disc3Hom a b} {η θ : f ⟶ g} (h : cval η = cval θ) :
    η = θ := h

/-- Composition in `Disc3Hom a b` adds values. -/
theorem cval_comp {a b : Disc3} {f g h : Disc3Hom a b} (η : f ⟶ g) (θ : g ⟶ h) :
    cval (η ≫ θ) = cval η + cval θ := rfl

/-- Identities of `Disc3Hom a b` have value `0`. -/
theorem cval_id {a b : Disc3} (f : Disc3Hom a b) : cval (𝟙 f) = 0 := rfl

/-- The unit law of the bicategory, in values. -/
theorem refl_conj {a b : Disc3} {f g : Disc3Hom a b} (η : f ⟶ g) :
    η = (Iso.refl f).hom ≫ η ≫ (Iso.refl g).inv := by
  simp

/-- The unit law of the bicategory, in values, the other way round. -/
theorem refl_conj' {a b : Disc3} {f g : Disc3Hom a b} (η : f ⟶ g) :
    η = (Iso.refl f).inv ≫ η ≫ (Iso.refl g).hom := by
  simp

/-- `Disc3` as a bicategory: whiskerings are the identity on values, associator and unitors
have value `0`. -/
instance disc3Bicategory : Bicategory.{0, 0} Disc3 where
  Hom a b := Disc3Hom a b
  id _ := PLift.up rfl
  comp f g := PLift.up ((PLift.down f).trans (PLift.down g))
  homCategory _ _ := inferInstance
  whiskerLeft _ _ _ η := ccell (cval η)
  whiskerRight η _ := ccell (cval η)
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; exact refl_conj _
  comp_whiskerLeft := by intros; exact refl_conj _
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; exact refl_conj _
  whiskerRight_comp := by intros; exact refl_conj' _
  whisker_assoc := by intros; exact refl_conj _
  whisker_exchange := by intro _ _ _ _ _ _ _ η θ; exact add_comm (cval θ) (cval η)
  pentagon := by intros; rfl
  triangle := by intros; rfl

/-- The value in `ℤ/3` of a 2-cell of the bicategory `Disc3`. -/
def val {a b : Disc3} {f g : a ⟶ b} (η : f ⟶ g) : ZMod 3 := η

/-- The 2-cell of the bicategory `Disc3` with a given value. -/
def cell {a b : Disc3} {f g : a ⟶ b} (v : ZMod 3) : f ⟶ g := v

/-- Two 2-cells of the bicategory `Disc3` with the same value are equal. -/
theorem hom₂_ext {a b : Disc3} {f g : a ⟶ b} {η θ : f ⟶ g} (h : val η = val θ) : η = θ := h

/-- Two 2-cells of `Disc3` are equal exactly when their values are. -/
theorem hom₂_eq_iff {a b : Disc3} {f g : a ⟶ b} (η θ : f ⟶ g) : η = θ ↔ val η = val θ :=
  ⟨congrArg val, hom₂_ext⟩

/-- Vertical composition in the bicategory `Disc3` adds values. -/
@[simp] theorem val_comp {a b : Disc3} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    val (η ≫ θ) = val η + val θ := rfl

/-- An identity 2-cell of the bicategory `Disc3` has value `0`. -/
@[simp] theorem val_id {a b : Disc3} (f : a ⟶ b) : val (𝟙 f) = 0 := rfl

/-- The 2-cell `cell v` has value `v`. -/
@[simp] theorem val_cell {a b : Disc3} {f g : a ⟶ b} (v : ZMod 3) :
    val (cell v : f ⟶ g) = v := rfl

/-- In the bicategory `Disc3` the inverse of an invertible 2-cell has the negated value. -/
@[simp] theorem val_inv {a b : Disc3} {f g : a ⟶ b} (e : f ≅ g) : val e.inv = -val e.hom := by
  have h : val e.hom + val e.inv = 0 := e.hom_inv_id
  exact eq_neg_of_add_eq_zero_right h

/-- Left whiskering keeps the value. -/
@[simp] theorem val_whiskerLeft {a b c : Disc3} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    val (f ◁ η) = val η := rfl

/-- Right whiskering keeps the value. -/
@[simp] theorem val_whiskerRight {a b c : Disc3} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    val (η ▷ h) = val η := rfl

/-- The associator has value `0`. -/
@[simp] theorem val_associator_hom {a b c d : Disc3} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    val (α_ f g h).hom = 0 := rfl

/-- The inverse associator has value `0`. -/
@[simp] theorem val_associator_inv {a b c d : Disc3} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    val (α_ f g h).inv = 0 := rfl

/-- The left unitor has value `0`. -/
@[simp] theorem val_leftUnitor_hom {a b : Disc3} (f : a ⟶ b) : val (λ_ f).hom = 0 := rfl

/-- The inverse left unitor has value `0`. -/
@[simp] theorem val_leftUnitor_inv {a b : Disc3} (f : a ⟶ b) : val (λ_ f).inv = 0 := rfl

/-- The right unitor has value `0`. -/
@[simp] theorem val_rightUnitor_hom {a b : Disc3} (f : a ⟶ b) : val (ρ_ f).hom = 0 := rfl

/-- The inverse right unitor has value `0`. -/
@[simp] theorem val_rightUnitor_inv {a b : Disc3} (f : a ⟶ b) : val (ρ_ f).inv = 0 := rfl

/-- The invertible 2-cell of the bicategory `Disc3` with value `v` (its inverse: `-v`). -/
def isoOf {a b : Disc3} {f g : a ⟶ b} (v : ZMod 3) : f ≅ g where
  hom := cell v
  inv := cell (-v)
  hom_inv_id := add_neg_cancel v
  inv_hom_id := neg_add_cancel v

/-- The invertible 2-cell `isoOf v` has value `v`. -/
@[simp] theorem val_isoOf_hom {a b : Disc3} {f g : a ⟶ b} (v : ZMod 3) :
    val (isoOf v : f ≅ g).hom = v := rfl

/-- The equality `a = b` carried by a 1-cell `a ⟶ b`. -/
theorem eq_of_hom {a b : Disc3} (f : a ⟶ b) : a = b := PLift.down f

/-- Conjugating by `-i` does not change a value. -/
theorem conj_neg_neg (x i : ZMod 3) : x = -i + (x + -(-i)) := by abel

/-- The associativity law of a pseudofunctor whose composition constraint has value `-i`. -/
theorem assoc_constraint (i : ZMod 3) : (0 : ZMod 3) + 0 = -i + (-i + (0 + (-(-i) + -(-i)))) := by
  abel

/-- The unit laws of a pseudofunctor with constraints of values `-i` and `i`. -/
theorem unit_constraint (i : ZMod 3) : (0 : ZMod 3) + 0 = -i + (i + 0) := by abel

/-- The tensor `+` of `Disc3`: objects and 2-cells are added; the unit constraint has value `i`
and the composition constraint value `-i` (`i` is free; `i = 0` gives a strict tensor). -/
def tensor (i : ZMod 3) : Disc3 × Disc3 ⥤ᵖ Disc3 where
  obj X := plus X.1 X.2
  map f := PLift.up (congrArg₂ plus (eq_of_hom f.1) (eq_of_hom f.2))
  map₂ η := cell (val η.1 + val η.2)
  mapId _ := isoOf i
  mapComp _ _ := isoOf (-i)
  map₂_id _ := rfl
  map₂_comp η θ := add_add_add_comm (val η.1) (val θ.1) (val η.2) (val θ.2)
  map₂_whisker_left := by intros; exact conj_neg_neg _ i
  map₂_whisker_right η _ := conj_neg_neg (val η.1 + val η.2) i
  map₂_associator _ _ _ := assoc_constraint i
  map₂_left_unitor _ := unit_constraint i
  map₂_right_unitor _ := unit_constraint i

/-- The tensor adds the values of 2-cells. -/
@[simp] theorem val_tensor_map₂ (i : ZMod 3) {X Y : Disc3 × Disc3} {f g : X ⟶ Y} (η : f ⟶ g) :
    val ((tensor i).map₂ η) = val η.1 + val η.2 := rfl

/-- The unit constraint of the tensor has value `i`. -/
@[simp] theorem val_tensor_mapId (i : ZMod 3) (X : Disc3 × Disc3) :
    val ((tensor i).mapId X).hom = i := rfl

/-- The composition constraint of the tensor has value `-i`. -/
@[simp] theorem val_tensor_mapComp (i : ZMod 3) {X Y Z : Disc3 × Disc3} (f : X ⟶ Y)
    (g : Y ⟶ Z) : val ((tensor i).mapComp f g).hom = -i := rfl

section Transformations

universe w v u

variable {C : Type u} [Bicategory.{w, v} C]

/-- The strong transformation between two pseudofunctors into `Disc3` that agree on objects and
have the same values on 2-cells and on their constraints: identity components, naturality cells
of value `0`. -/
def trans (F G : C ⥤ᵖ Disc3) (ho : ∀ a, F.obj a = G.obj a)
    (h₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), val (F.map₂ η) = val (G.map₂ η))
    (hI : ∀ a : C, val (F.mapId a).hom = val (G.mapId a).hom)
    (hC : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      val (F.mapComp f g).hom = val (G.mapComp f g).hom) :
    Pseudofunctor.StrongTrans F G where
  app a := PLift.up (ho a)
  naturality _ := isoOf 0
  naturality_naturality η := by
    show val (F.map₂ η) + 0 = 0 + val (G.map₂ η)
    rw [h₂ η, add_zero, zero_add]
  naturality_id a := by
    show 0 + val (G.mapId a).hom = val (F.mapId a).hom + (0 + 0)
    rw [hI a]; abel
  naturality_comp f g := by
    show 0 + val (G.mapComp f g).hom = val (F.mapComp f g).hom + (0 + (0 + (0 + (0 + 0))))
    rw [hC f g]; abel

/-- The naturality cells of `trans` have value `0`. -/
@[simp] theorem val_trans_naturality (F G : C ⥤ᵖ Disc3) (ho : ∀ a, F.obj a = G.obj a)
    (h₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), val (F.map₂ η) = val (G.map₂ η))
    (hI : ∀ a : C, val (F.mapId a).hom = val (G.mapId a).hom)
    (hC : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      val (F.mapComp f g).hom = val (G.mapComp f g).hom) {a b : C} (f : a ⟶ b) :
    val ((trans F G ho h₂ hI hC).naturality f).hom = 0 := rfl

/-- The adjoint equivalence between two pseudofunctors into `Disc3` built from `trans`. -/
def equiv (F G : C ⥤ᵖ Disc3) (ho : ∀ a, F.obj a = G.obj a)
    (h₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), val (F.map₂ η) = val (G.map₂ η))
    (hI : ∀ a : C, val (F.mapId a).hom = val (G.mapId a).hom)
    (hC : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      val (F.mapComp f g).hom = val (G.mapComp f g).hom) :
    Bicategory.Equivalence F G :=
  Equivalence.mkOfAdjointifyCounit (f := trans F G ho h₂ hI hC)
    (g := trans G F (fun a => (ho a).symm) (fun η => (h₂ η).symm) (fun a => (hI a).symm)
      fun f g => (hC f g).symm)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => isoOf 0) fun _ => rfl)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => isoOf 0) fun _ => rfl)

/-- The forward transformation of `equiv` is `trans`. -/
@[simp] theorem equiv_hom (F G : C ⥤ᵖ Disc3) (ho : ∀ a, F.obj a = G.obj a)
    (h₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), val (F.map₂ η) = val (G.map₂ η))
    (hI : ∀ a : C, val (F.mapId a).hom = val (G.mapId a).hom)
    (hC : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      val (F.mapComp f g).hom = val (G.mapComp f g).hom) :
    (equiv F G ho h₂ hI hC).hom = trans F G ho h₂ hI hC := rfl

end Transformations

end Disc3Model
