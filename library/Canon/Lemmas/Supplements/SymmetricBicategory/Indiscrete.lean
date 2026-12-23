import Canon.CategoryTheory.Bicategory.Monoidal.Basic
import Mathlib.Algebra.Group.Basic

/-!
# A bicategory with one 1-cell between any two objects

Let `G` be a set with an addition and `A` an abelian group. The bicategory `Indiscrete G A` has the
elements of `G` as objects, exactly one 1-cell between any two objects, and the elements of `A` as
2-cells, which are called their *labels*. Composition of 2-cells is addition.

The sum is a tensor product, with an associator and a braiding all of whose cells have the label
zero. As 1-cells join different objects, the naturality of a modification says here that its labels
do not depend on the objects.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace Supplements

/-- The objects of the bicategory: the elements of `G`. -/
@[ext]
structure Indiscrete (G A : Type) where
  /-- The element of `G`. -/
  pt : G

namespace Indiscrete

variable {G A : Type}

/-- The only 1-cell between two objects. -/
structure Arrow (a b : Indiscrete G A)

/-- The 2-cells from a 1-cell to itself: the elements of `A`. -/
@[ext]
structure Cell {a b : Indiscrete G A} (f g : Arrow a b) where
  /-- The element of `A`. -/
  lbl : A

variable [AddCommGroup A]

instance (a b : Indiscrete G A) : Category.{0, 0} (Arrow a b) where
  Hom := Cell
  id _ := ⟨0⟩
  comp x y := ⟨x.lbl + y.lbl⟩
  id_comp _ := Cell.ext (zero_add _)
  comp_id _ := Cell.ext (add_zero _)
  assoc _ _ _ := Cell.ext (add_assoc _ _ _)

/-- The invertible 2-cell with the label `x`. -/
def iso {a b : Indiscrete G A} {f g : Arrow a b} (x : A) : f ≅ g where
  hom := ⟨x⟩
  inv := ⟨-x⟩
  hom_inv_id := Cell.ext (add_neg_cancel x)
  inv_hom_id := Cell.ext (neg_add_cancel x)

instance : Bicategory.{0, 0} (Indiscrete G A) where
  Hom := Arrow
  id _ := ⟨⟩
  comp _ _ := ⟨⟩
  homCategory _ _ := inferInstance
  whiskerLeft _ _ _ η := ⟨η.lbl⟩
  whiskerRight η _ := ⟨η.lbl⟩
  associator _ _ _ := iso 0
  leftUnitor _ := iso 0
  rightUnitor _ := iso 0
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft _ := Cell.ext (by simp [iso, CategoryStruct.comp])
  comp_whiskerLeft _ _ _ _ _ := Cell.ext (by simp [iso, CategoryStruct.comp])
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id _ := Cell.ext (by simp [iso, CategoryStruct.comp])
  whiskerRight_comp _ _ _ := Cell.ext (by simp [iso, CategoryStruct.comp])
  whisker_assoc _ _ _ _ _ := Cell.ext (by simp [iso, CategoryStruct.comp])
  whisker_exchange _ _ := Cell.ext (add_comm _ _)
  pentagon _ _ _ _ := Cell.ext (by simp [iso, CategoryStruct.comp])
  triangle _ _ := Cell.ext (by simp [iso, CategoryStruct.comp])

section Labels

variable {a b c d : Indiscrete G A}

/-- The 1-cell from `a` to `b`. -/
abbrev arrow (a b : Indiscrete G A) : a ⟶ b := Arrow.mk

/-- Any two 1-cells with the same source and target are equal. -/
instance : Subsingleton (a ⟶ b) := ⟨fun _ _ => rfl⟩

/-- The element of `A` that a 2-cell is. -/
abbrev lbl {f g : a ⟶ b} (η : f ⟶ g) : A := Cell.lbl η

@[ext]
theorem hom_ext {f g : a ⟶ b} {η θ : f ⟶ g} (h : lbl η = lbl θ) : η = θ := Cell.ext h

@[simp] theorem lbl_id (f : a ⟶ b) : lbl (𝟙 f) = 0 := rfl

@[simp] theorem lbl_comp {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    lbl (η ≫ θ) = lbl η + lbl θ := rfl

@[simp] theorem lbl_whiskerLeft (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) : lbl (f ◁ η) = lbl η := rfl

@[simp] theorem lbl_whiskerRight {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) : lbl (η ▷ h) = lbl η := rfl

@[simp]
theorem lbl_associator_hom (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) : lbl (α_ f g h).hom = 0 := rfl

@[simp] theorem lbl_leftUnitor_hom (f : a ⟶ b) : lbl (λ_ f).hom = 0 := rfl

@[simp] theorem lbl_rightUnitor_hom (f : a ⟶ b) : lbl (ρ_ f).hom = 0 := rfl

@[simp] theorem lbl_inv {f g : a ⟶ b} (e : f ≅ g) : lbl e.inv = -lbl e.hom :=
  eq_neg_of_add_eq_zero_right (congrArg Cell.lbl e.hom_inv_id)

/-- The invertible 2-cell that an element of `A` is. -/
def isoOf {f g : a ⟶ b} (x : A) : f ≅ g := iso x

@[simp]
theorem lbl_isoOf_hom {f g : a ⟶ b} (x : A) : lbl (isoOf x : f ≅ g).hom = x := rfl

end Labels

section Trans

variable {C : Type} [Bicategory.{0, 0} C] {F K : C ⥤ᵖ Indiscrete G A}

/-- The naturality cells of a composite of transformations have the sums of the labels. -/
@[simp]
theorem lbl_comp_naturality {L : C ⥤ᵖ Indiscrete G A} (η : F ⟶ K) (θ : K ⟶ L) {x y : C}
    (f : x ⟶ y) : lbl ((η ≫ θ).naturality f).hom =
      lbl (η.naturality f).hom + lbl (θ.naturality f).hom := by
  change -(0 : A) + (lbl (η.naturality f).hom + (0 + (lbl (θ.naturality f).hom + -0))) = _
  simp

/-- The naturality cells of an identity transformation have the label zero. -/
@[simp]
theorem lbl_id_naturality {x y : C} (f : x ⟶ y) : lbl ((𝟙 F : F ⟶ F).naturality f).hom = 0 := by
  change (0 : A) + -0 = 0
  simp

variable (F K)

/-- Two pseudofunctors with the same labels are joined by a transformation with the label zero. -/
def trans (h : ∀ {x y : C} {f g : x ⟶ y} (η : f ⟶ g), lbl (F.map₂ η) = lbl (K.map₂ η))
    (hI : ∀ x, lbl (F.mapId x).hom = lbl (K.mapId x).hom)
    (hC : ∀ {x y z : C} (f : x ⟶ y) (g : y ⟶ z),
      lbl (F.mapComp f g).hom = lbl (K.mapComp f g).hom) : F ⟶ K where
  app x := arrow _ _
  naturality f := isoOf 0
  naturality_naturality η := hom_ext (by simp [h η])
  naturality_id x := hom_ext (by simp [hI x])
  naturality_comp f g := hom_ext (by simp [hC f g])

@[simp]
theorem lbl_trans_naturality (h hI hC) {x y : C} (f : x ⟶ y) :
    lbl ((trans F K h hI hC).naturality f).hom = 0 := rfl

/-- Two pseudofunctors with the same labels are adjoint equivalent, with the label zero at each
cell. -/
def equiv (h : ∀ {x y : C} {f g : x ⟶ y} (η : f ⟶ g), lbl (F.map₂ η) = lbl (K.map₂ η))
    (hI : ∀ x, lbl (F.mapId x).hom = lbl (K.mapId x).hom)
    (hC : ∀ {x y z : C} (f : x ⟶ y) (g : y ⟶ z),
      lbl (F.mapComp f g).hom = lbl (K.mapComp f g).hom) : F ≌ K where
  hom := trans F K h hI hC
  inv := trans K F (fun η => (h η).symm) (fun x => (hI x).symm) fun f g => (hC f g).symm
  unit := Pseudofunctor.StrongTrans.isoMk (fun x => isoOf 0) fun f => hom_ext (by
    simp only [lbl_comp, lbl_whiskerLeft, lbl_whiskerRight, lbl_isoOf_hom, lbl_comp_naturality,
      lbl_id_naturality, lbl_trans_naturality, add_zero])
  counit := Pseudofunctor.StrongTrans.isoMk (fun x => isoOf 0) fun f => hom_ext (by
    simp only [lbl_comp, lbl_whiskerLeft, lbl_whiskerRight, lbl_isoOf_hom, lbl_comp_naturality,
      lbl_id_naturality, lbl_trans_naturality, add_zero])
  left_triangle := by
    ext x
    change (0 : A) + ((0 : A) + 0 + 0) = 0 + -0
    simp

end Trans

variable [Add G]

variable (G A) in
/-- The tensor product: the sum of objects and of 2-cells. -/
def tensor : Indiscrete G A × Indiscrete G A ⥤ᵖ Indiscrete G A where
  obj p := ⟨p.1.pt + p.2.pt⟩
  map _ := arrow _ _
  map₂ η := ⟨lbl η.1 + lbl η.2⟩
  map₂_id _ := hom_ext (add_zero 0)
  map₂_comp η θ := hom_ext (add_add_add_comm _ _ _ _)
  mapId _ := isoOf 0
  mapComp _ _ := isoOf 0
  map₂_whisker_left _ _ _ η := hom_ext (by simp)
  map₂_whisker_right η _ := hom_ext (by simp)
  map₂_associator _ _ _ := hom_ext (by simp)
  map₂_left_unitor _ := hom_ext (by simp)
  map₂_right_unitor _ := hom_ext (by simp)

variable (G A) in
/-- The tensor product with its associator, all of whose cells have the label zero. -/
def tensorAssociator : TensorAssociator (Indiscrete G A) where
  tensor := tensor G A
  associator := equiv _ _ (fun η => add_assoc (lbl η.1.1) (lbl η.1.2) (lbl η.2))
    (fun _ => by
      change (0 : A) + 0 + 0 = (0 + (0 + 0)) + ((0 + 0) + 0)
      simp)
    (fun _ _ => by
      change (0 : A) + 0 + 0 = (0 + (0 + 0)) + ((0 + 0) + 0)
      simp)

variable (G A) in
/-- The braiding, all of whose cells have the label zero. -/
def braiding : Bicategory.Equivalence (tensorAssociator G A).tensor
    ((Bicategory.Prod.swap (Indiscrete G A) (Indiscrete G A)).toPseudofunctor.comp
      (tensorAssociator G A).tensor) :=
  equiv _ _ (fun η => add_comm (lbl η.1) (lbl η.2))
    (fun _ => by
      change (0 : A) = (0 + 0) + 0
      simp)
    (fun _ _ => by
      change (0 : A) = (0 + 0) + 0
      simp)

section Evaluation

variable {a b c d a' b' c' d' a'' b'' : Indiscrete G A}

@[simp]
theorem lbl_tensorHomIso {x x' : a ⟶ a'} {y y' : b ⟶ b'} (e₁ : x ≅ x') (e₂ : y ≅ y') :
    lbl ((tensorAssociator G A).tensorHomIso e₁ e₂).hom = lbl e₁.hom + lbl e₂.hom := rfl

@[simp]
theorem lbl_tensorator (x : a ⟶ a') (x' : a' ⟶ a'') (y : b ⟶ b') (y' : b' ⟶ b'') :
    lbl (tensorator (tensorAssociator G A).tensor x x' y y').hom = 0 := neg_zero

omit [Add G] in
@[simp]
theorem lbl_pasteNat {x : a ⟶ a'} {y : b ⟶ b'} {z : c ⟶ c'} {x₁ : a ⟶ b} {x₁' : a' ⟶ b'}
    {x₂ : b ⟶ c} {x₂' : b' ⟶ c'} (n₁ : x ≫ x₁' ≅ x₁ ≫ y) (n₂ : y ≫ x₂' ≅ x₂ ≫ z) :
    lbl (pasteNat n₁ n₂).hom = lbl n₁.hom + lbl n₂.hom := by
  simp [pasteNat]

omit [Add G] in
@[simp]
theorem lbl_idNat (x : a ⟶ b) : lbl (idNat x).hom = 0 := by simp [idNat]

@[simp]
theorem lbl_tensorNat {x : a ⟶ a'} {x' : b ⟶ b'} {p : a ⟶ b} {p' : a' ⟶ b'} {y : c ⟶ c'}
    {y' : d ⟶ d'} {q : c ⟶ d} {q' : c' ⟶ d'} (σ : x ≫ p' ≅ p ≫ x') (τ : y ≫ q' ≅ q ≫ y') :
    lbl ((tensorAssociator G A).tensorNat σ τ).hom = lbl σ.hom + lbl τ.hom := by
  simp [TensorAssociator.tensorNat]

@[simp]
theorem lbl_assocNat (x : a ⟶ a') (y : b ⟶ b') (z : c ⟶ c') :
    lbl ((tensorAssociator G A).assocNat x y z).hom = 0 := rfl

end Evaluation

end Indiscrete

end Supplements
