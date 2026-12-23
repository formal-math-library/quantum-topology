import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.Tactic.Abel

/-!
# Skeletal monoidal bicategories

Let `G`, `H` and `A` be abelian groups. The strict 2-category `Skeletal G H A` has the elements of
`G` as objects, those of `H` as 1-cells from an object to itself, and those of `A` as 2-cells from a
1-cell to itself. A 1-cell has its *degree* in `H`, a 2-cell its *label* in `A`, and composition is
addition.

The sum is a tensor product. The data of a braided monoidal bicategory over it can be chosen freely,
so that each law becomes an equation between labels:

* `tensorAssociator ω u`: the composition cells of the tensor product have the labels `ω f₂ g₁`, for
  a form `ω` on `H`, and the unit `1 ≅ a ≫ a•` of the associator has the labels `u`;
* `pentagonator ω u p` and `twoUnitors ω u l m r`: the components have the labels `p` and `l`, `m`,
  `r`;
* `braiding ω hω u χ v`: the components have the degrees `χ`, the naturality cells have the labels
  `ω g f`, and the unit `1 ≅ b ≫ b•` has the labels `v`.

The laws of a monoidal bicategory are evaluated in `associahedron_iff`, `unitPrism₂_iff` and
`unitPrism₃_iff`.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace Supplements

/-- The objects of the skeletal 2-category: the elements of `G`. -/
@[ext]
structure Skeletal (G H A : Type) where
  /-- The element of `G`. -/
  pt : G

namespace Skeletal

variable {G H A : Type}

/-- The 1-cells from `a` to `b`: those of `H` if `a = b`, and none otherwise. -/
@[ext]
structure Arrow (a b : Skeletal G H A) where
  /-- The element of `H`. -/
  deg : H
  /-- Source and target agree. -/
  eq : a = b

/-- The 2-cells from `f` to `g`: those of `A` if `f = g`, and none otherwise. -/
@[ext]
structure Cell {a b : Skeletal G H A} (f g : Arrow a b) where
  /-- The element of `A`. -/
  lbl : A
  /-- Source and target agree. -/
  eq : f.deg = g.deg

variable [AddCommGroup H] [AddCommGroup A]

instance (a b : Skeletal G H A) : Category.{0, 0} (Arrow a b) where
  Hom := Cell
  id _ := ⟨0, rfl⟩
  comp x y := ⟨x.lbl + y.lbl, x.eq.trans y.eq⟩
  id_comp _ := Cell.ext (zero_add _)
  comp_id _ := Cell.ext (add_zero _)
  assoc _ _ _ := Cell.ext (add_assoc _ _ _)

/-- The invertible 2-cell with the label `x`. -/
def iso {a b : Skeletal G H A} {f g : Arrow a b} (x : A) (h : f.deg = g.deg) : f ≅ g where
  hom := ⟨x, h⟩
  inv := ⟨-x, h.symm⟩
  hom_inv_id := Cell.ext (add_neg_cancel x)
  inv_hom_id := Cell.ext (neg_add_cancel x)

instance : Bicategory.{0, 0} (Skeletal G H A) where
  Hom := Arrow
  id _ := ⟨0, rfl⟩
  comp f g := ⟨f.deg + g.deg, f.eq.trans g.eq⟩
  homCategory _ _ := inferInstance
  whiskerLeft f _ _ η := ⟨η.lbl, congrArg (f.deg + ·) η.eq⟩
  whiskerRight η h := ⟨η.lbl, congrArg (· + h.deg) η.eq⟩
  associator f g h := iso 0 (add_assoc _ _ _)
  leftUnitor f := iso 0 (zero_add _)
  rightUnitor f := iso 0 (add_zero _)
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

variable {a b c d : Skeletal G H A}

/-- The element of `H` that a 1-cell is. -/
abbrev deg (f : a ⟶ b) : H := Arrow.deg f

/-- The element of `A` that a 2-cell is. -/
abbrev lbl {f g : a ⟶ b} (η : f ⟶ g) : A := Cell.lbl η

theorem eq_of_hom (f : a ⟶ b) : a = b := Arrow.eq f

theorem deg_eq {f g : a ⟶ b} (η : f ⟶ g) : deg f = deg g := Cell.eq η

@[ext]
theorem hom_ext {f g : a ⟶ b} {η θ : f ⟶ g} (h : lbl η = lbl θ) : η = θ := Cell.ext h

@[simp] theorem deg_id (a : Skeletal G H A) : deg (𝟙 a) = 0 := rfl

@[simp] theorem deg_comp (f : a ⟶ b) (g : b ⟶ c) : deg (f ≫ g) = deg f + deg g := rfl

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

/-- The 1-cell that an element of `H` is. -/
abbrev arrow (x : H) (h : a = b) : a ⟶ b := ⟨x, h⟩

@[simp] theorem deg_arrow (x : H) (h : a = b) : deg (arrow x h : a ⟶ b) = x := rfl

/-- The 2-cell that an element of `A` is. -/
abbrev cell {f g : a ⟶ b} (x : A) (h : deg f = deg g) : f ⟶ g := ⟨x, h⟩

@[simp]
theorem lbl_cell {f g : a ⟶ b} (x : A) (h : deg f = deg g) : lbl (cell x h : f ⟶ g) = x := rfl

/-- The invertible 2-cell that an element of `A` is. -/
def isoOf {f g : a ⟶ b} (x : A) (h : deg f = deg g) : f ≅ g := iso x h

@[simp]
theorem lbl_isoOf_hom {f g : a ⟶ b} (x : A) (h : deg f = deg g) :
    lbl (isoOf x h : f ≅ g).hom = x := rfl

section Adjunctions

/-- The conjugate of a 2-cell adds the unit and the counit of the two adjunctions to it. -/
@[simp]
theorem lbl_conjugateEquiv {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (α : l₂ ⟶ l₁) :
    lbl (conjugateEquiv adj₁ adj₂ α) = lbl adj₂.unit + lbl α + lbl adj₁.counit := by
  simp [conjugateEquiv_apply', add_assoc]

@[simp] theorem lbl_id_unit : lbl (Adjunction.id a).unit = 0 := by simp [Adjunction.id]

@[simp] theorem lbl_id_counit : lbl (Adjunction.id a).counit = 0 := by simp [Adjunction.id]

variable {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}

@[simp]
theorem lbl_comp_unit (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    lbl (adj₁.comp adj₂).unit = lbl adj₁.unit + lbl adj₂.unit := by
  simp [Adjunction.comp, Adjunction.compUnit, bicategoricalComp]

@[simp]
theorem lbl_comp_counit (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    lbl (adj₁.comp adj₂).counit = lbl adj₁.counit + lbl adj₂.counit := by
  simp [Adjunction.comp, Adjunction.compCounit, bicategoricalComp]

end Adjunctions

end Labels

section Trans

variable {C : Type} [Bicategory.{0, 0} C] {F K : C ⥤ᵖ Skeletal G H A}

/-- The naturality cells of a composite of transformations have the sums of the labels. -/
@[simp]
theorem lbl_comp_naturality {L : C ⥤ᵖ Skeletal G H A} (η : F ⟶ K) (θ : K ⟶ L) {x y : C}
    (f : x ⟶ y) : lbl ((η ≫ θ).naturality f).hom =
      lbl (η.naturality f).hom + lbl (θ.naturality f).hom := by
  change -(0 : A) + (lbl (η.naturality f).hom + (0 + (lbl (θ.naturality f).hom + -0))) = _
  simp

/-- The naturality cells of an identity transformation have the label zero. -/
@[simp]
theorem lbl_id_naturality {x y : C} (f : x ⟶ y) : lbl ((𝟙 F : F ⟶ F).naturality f).hom = 0 := by
  change (0 : A) + -0 = 0
  simp

/-- The transformation whose components have the degrees `c` and whose naturality cells have the
labels `n`. -/
def trans (F K : C ⥤ᵖ Skeletal G H A) (c : C → H) (n : ∀ {x y : C}, (x ⟶ y) → A)
    (hc : ∀ {x y : C}, (x ⟶ y) → c x = c y) (h : ∀ x, F.obj x = K.obj x)
    (h₁ : ∀ {x y : C} (f : x ⟶ y), deg (F.map f) = deg (K.map f))
    (h₂ : ∀ {x y : C} {f g : x ⟶ y} (η : f ⟶ g),
      lbl (F.map₂ η) + n g = n f + lbl (K.map₂ η))
    (hI : ∀ x, n (𝟙 x) + lbl (K.mapId x).hom = lbl (F.mapId x).hom)
    (hC : ∀ {x y z : C} (f : x ⟶ y) (g : y ⟶ z),
      n (f ≫ g) + lbl (K.mapComp f g).hom = lbl (F.mapComp f g).hom + (n f + n g)) : F ⟶ K where
  app x := arrow (c x) (h x)
  naturality f := isoOf (n f) (by simp [h₁ f, hc f, add_comm])
  naturality_naturality η := hom_ext (by simp [h₂ η])
  naturality_id x := hom_ext (by simp [hI x])
  naturality_comp f g := hom_ext (by simp [hC f g, add_comm (n g)])

@[simp]
theorem deg_trans_app (F K : C ⥤ᵖ Skeletal G H A) (c n hc h h₁ h₂ hI hC) (x : C) :
    deg ((trans F K c n hc h h₁ h₂ hI hC).app x) = c x := rfl

@[simp]
theorem lbl_trans_naturality (F K : C ⥤ᵖ Skeletal G H A) (c n hc h h₁ h₂ hI hC) {x y : C}
    (f : x ⟶ y) : lbl ((trans F K c n hc h h₁ h₂ hI hC).naturality f).hom = n f := rfl

/-- An adjoint equivalence whose components have the degrees `c`, whose naturality cells have the
labels `n` and whose unit has the labels `u`. -/
def equiv (F K : C ⥤ᵖ Skeletal G H A) (c : C → H) (n : ∀ {x y : C}, (x ⟶ y) → A) (u : C → A)
    (hc : ∀ {x y : C}, (x ⟶ y) → c x = c y) (hu : ∀ {x y : C}, (x ⟶ y) → u x = u y)
    (h : ∀ x, F.obj x = K.obj x) (h₁ : ∀ {x y : C} (f : x ⟶ y), deg (F.map f) = deg (K.map f))
    (h₂ : ∀ {x y : C} {f g : x ⟶ y} (η : f ⟶ g),
      lbl (F.map₂ η) + n g = n f + lbl (K.map₂ η))
    (hI : ∀ x, n (𝟙 x) + lbl (K.mapId x).hom = lbl (F.mapId x).hom)
    (hC : ∀ {x y z : C} (f : x ⟶ y) (g : y ⟶ z),
      n (f ≫ g) + lbl (K.mapComp f g).hom = lbl (F.mapComp f g).hom + (n f + n g)) : F ≌ K where
  hom := trans F K c n hc h h₁ h₂ hI hC
  inv := trans K F (fun x => -c x) (fun f => -n f) (fun f => by rw [hc f]) (fun x => (h x).symm)
    (fun f => (h₁ f).symm) (fun η => by grind [h₂ η]) (fun x => by grind [hI x])
    fun f g => by grind [hC f g]
  unit := Pseudofunctor.StrongTrans.isoMk (fun x => isoOf (u x) (by simp)) fun f => hom_ext (by
    simp only [lbl_comp, lbl_whiskerLeft, lbl_whiskerRight, lbl_isoOf_hom, lbl_comp_naturality,
      lbl_id_naturality, lbl_trans_naturality, hu f, add_neg_cancel, add_zero, zero_add])
  counit := Pseudofunctor.StrongTrans.isoMk (fun x => isoOf (- u x) (by simp)) fun f => hom_ext (by
    simp only [lbl_comp, lbl_whiskerLeft, lbl_whiskerRight, lbl_isoOf_hom, lbl_comp_naturality,
      lbl_id_naturality, lbl_trans_naturality, hu f, neg_add_cancel, add_zero, zero_add])
  left_triangle := by
    ext x
    change u x + ((0 : A) + 0 + -u x) = 0 + -0
    simp

end Trans

variable [AddCommGroup G]

/-- The tensor product: the sum of objects, 1-cells and 2-cells. Its composition cell at `(f₁, f₂)`
and `(g₁, g₂)` has the label `ω f₂ g₁`. -/
def tensor (ω : H →+ H →+ A) : Skeletal G H A × Skeletal G H A ⥤ᵖ Skeletal G H A where
  obj p := ⟨p.1.pt + p.2.pt⟩
  map f := arrow (deg f.1 + deg f.2) (by rw [eq_of_hom f.1, eq_of_hom f.2])
  map₂ η := cell (lbl η.1 + lbl η.2) (by simp [deg_eq η.1, deg_eq η.2])
  map₂_id _ := hom_ext (by simp)
  map₂_comp η θ := hom_ext (by simp; abel)
  mapId _ := isoOf 0 (by simp)
  mapComp f g := isoOf (ω (deg f.2) (deg g.1)) (by simp; abel)
  map₂_whisker_left f _ _ η := hom_ext (by simp [deg_eq η.1])
  map₂_whisker_right η _ := hom_ext (by simp [deg_eq η.2])
  map₂_associator _ _ _ := hom_ext (by simp; abel)
  map₂_left_unitor _ := hom_ext (by simp)
  map₂_right_unitor _ := hom_ext (by simp)

/-- The tensor product with its associator: naturality cells are zero, and the unit `1 ≅ a ≫ a•` of
the adjoint equivalence has the labels `u`. -/
def tensorAssociator (ω : H →+ H →+ A) (u : G → G → G → A) : TensorAssociator (Skeletal G H A) where
  tensor := tensor ω
  associator := equiv _ _ (fun _ => 0) (fun _ => 0) (fun x => u x.1.1.pt x.1.2.pt x.2.pt)
    (fun _ => rfl) (fun f => by rw [eq_of_hom f.1.1, eq_of_hom f.1.2, eq_of_hom f.2])
    (fun x => Skeletal.ext (add_assoc x.1.1.pt x.1.2.pt x.2.pt))
    (fun f => add_assoc (deg f.1.1) (deg f.1.2) (deg f.2))
    (fun η => by
      change lbl η.1.1 + lbl η.1.2 + lbl η.2 + 0 = 0 + (lbl η.1.1 + (lbl η.1.2 + lbl η.2))
      abel)
    (fun x => by
      change (0 : A) + ((0 + (0 + 0)) + ((0 + 0) + 0)) = (0 + 0) + 0
      simp)
    (fun f g => by
      change 0 + ((0 + (0 + 0)) + ((0 + ω (deg f.2) (deg g.1.2)) +
        ω (deg f.1.2 + deg f.2) (deg g.1.1))) = ((ω (deg f.1.2) (deg g.1.1) + 0) +
          ω (deg f.2) (deg g.1.1 + deg g.1.2)) + (0 + 0)
      simp
      abel)

/-- A braiding, for an antisymmetric form `ω`: its components have the degrees `χ`, its naturality
cell at `(f, g)` has the label `ω g f`, and the unit `1 ≅ b ≫ b•` of the adjoint equivalence has the
labels `v`. -/
def braiding (ω : H →+ H →+ A) (hω : ∀ x y, ω x y = -ω y x) (u : G → G → G → A) (χ : G → G → H)
    (v : G → G → A) :
    Bicategory.Equivalence (tensorAssociator ω u).tensor
      ((Bicategory.Prod.swap (Skeletal G H A) (Skeletal G H A)).toPseudofunctor.comp
        (tensorAssociator ω u).tensor) :=
  equiv _ _ (fun x => χ x.1.pt x.2.pt) (fun f => ω (deg f.2) (deg f.1)) (fun x => v x.1.pt x.2.pt)
    (fun f => by rw [eq_of_hom f.1, eq_of_hom f.2]) (fun f => by rw [eq_of_hom f.1, eq_of_hom f.2])
    (fun x => Skeletal.ext (add_comm x.1.pt x.2.pt))
    (fun f => add_comm (deg f.1) (deg f.2))
    (fun η => by
      change lbl η.1 + lbl η.2 + _ = _ + (lbl η.2 + lbl η.1)
      rw [deg_eq η.1, deg_eq η.2]
      abel)
    (fun x => by
      change ω (0 : H) (0 : H) + ((0 + 0) + 0) = 0
      simp)
    (fun f g => by
      change ω (deg f.2 + deg g.2) (deg f.1 + deg g.1) + ((0 + 0) + ω (deg f.1) (deg g.2)) =
        ω (deg f.2) (deg g.1) + (ω (deg f.2) (deg f.1) + ω (deg g.2) (deg g.1))
      simp [hω (deg f.1) (deg g.2)]
      abel)

section Evaluation

variable (ω : H →+ H →+ A) (u : G → G → G → A)
  {a b c d a' b' c' d' a'' b'' e f g e' : Skeletal G H A}

@[simp]
theorem pt_tensorObj (a b : Skeletal G H A) :
    ((tensorAssociator ω u).tensorObj a b).pt = a.pt + b.pt := rfl

@[simp]
theorem deg_tensorHom (x : a ⟶ a') (y : b ⟶ b') :
    deg ((tensorAssociator ω u).tensorHom x y) = deg x + deg y := rfl

@[simp]
theorem deg_assocApp (a b c : Skeletal G H A) :
    deg ((tensorAssociator ω u).assocApp a b c) = 0 := rfl

@[simp]
theorem lbl_tensorHomIso {x x' : a ⟶ a'} {y y' : b ⟶ b'} (e₁ : x ≅ x') (e₂ : y ≅ y') :
    lbl ((tensorAssociator ω u).tensorHomIso e₁ e₂).hom = lbl e₁.hom + lbl e₂.hom := rfl

@[simp]
theorem lbl_tensorIdIso (a b : Skeletal G H A) :
    lbl ((tensorAssociator ω u).tensorIdIso a b).hom = 0 := rfl

@[simp]
theorem lbl_tensorator (x : a ⟶ a') (x' : a' ⟶ a'') (y : b ⟶ b') (y' : b' ⟶ b'') :
    lbl (tensorator (tensorAssociator ω u).tensor x x' y y').hom = -ω (deg y) (deg x') := rfl

omit [AddCommGroup G] in
@[simp]
theorem lbl_pasteNat {x : a ⟶ a'} {y : b ⟶ b'} {z : c ⟶ c'} {x₁ : a ⟶ b} {x₁' : a' ⟶ b'}
    {x₂ : b ⟶ c} {x₂' : b' ⟶ c'} (n₁ : x ≫ x₁' ≅ x₁ ≫ y) (n₂ : y ≫ x₂' ≅ x₂ ≫ z) :
    lbl (pasteNat n₁ n₂).hom = lbl n₁.hom + lbl n₂.hom := by
  simp [pasteNat]

omit [AddCommGroup G] in
@[simp]
theorem lbl_idNat (x : a ⟶ b) : lbl (idNat x).hom = 0 := by simp [idNat]

@[simp]
theorem lbl_tensorNat {x : a ⟶ a'} {x' : b ⟶ b'} {p : a ⟶ b} {p' : a' ⟶ b'} {y : c ⟶ c'}
    {y' : d ⟶ d'} {q : c ⟶ d} {q' : c' ⟶ d'} (σ : x ≫ p' ≅ p ≫ x') (τ : y ≫ q' ≅ q ≫ y') :
    lbl ((tensorAssociator ω u).tensorNat σ τ).hom =
      -ω (deg y) (deg p') + (lbl σ.hom + lbl τ.hom + ω (deg q) (deg x')) := by
  simp [TensorAssociator.tensorNat]

@[simp]
theorem lbl_assocNat (x : a ⟶ a') (y : b ⟶ b') (z : c ⟶ c') :
    lbl ((tensorAssociator ω u).assocNat x y z).hom = 0 := rfl

@[simp]
theorem lbl_tensorIso3 {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ b'} {y₂ : b' ⟶ d}
    {z₁ : a' ⟶ e} {z₂ : e ⟶ f} {z₃ : f ⟶ g} {w₁ : a' ⟶ e'} {w₂ : e' ⟶ g}
    (π₁ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂) (π₂ : z₁ ≫ z₂ ≫ z₃ ≅ w₁ ≫ w₂) :
    lbl ((tensorAssociator ω u).tensorIso3 π₁ π₂).hom = lbl π₁.hom + lbl π₂.hom +
      (ω (deg w₁) (deg y₂) - ω (deg z₂) (deg x₃) - ω (deg z₁) (deg x₂ + deg x₃)) := by
  simp [TensorAssociator.tensorIso3]
  abel

end Evaluation

/-- The pentagonator with the labels `p`. -/
def pentagonator (ω : H →+ H →+ A) (u : G → G → G → A) (p : G → G → G → G → A) :
    Pentagonator (tensorAssociator ω u) where
  app a b c d := isoOf (p a.pt b.pt c.pt d.pt) (by simp)
  naturality f g h k := hom_ext (by
    simp [TensorAssociator.pentagonTargetNat, TensorAssociator.pentagonSourceNat,
      eq_of_hom f, eq_of_hom g, eq_of_hom h, eq_of_hom k])

@[simp]
theorem lbl_pentagonator (ω : H →+ H →+ A) (u : G → G → G → A) (p : G → G → G → G → A)
    (a b c d : Skeletal G H A) :
    lbl ((pentagonator ω u p).app a b c d).hom = p a.pt b.pt c.pt d.pt := rfl

/-- The law (SM1) is the equation of a 4-cocycle. -/
theorem associahedron_iff (ω : H →+ H →+ A) (u : G → G → G → A) (p : G → G → G → G → A) :
    (pentagonator ω u p).Associahedron ↔
      ∀ a b c d e, p a b c d + p a b (c + d) e + p (a + b) c d e =
        p b c d e + p a (b + c) d e + p a b c (d + e) := by
  refine ⟨fun h a b c d e => ?_, fun h a b c d e => hom_ext ?_⟩
  · simpa [bicategoricalComp, add_assoc] using congrArg lbl (h ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ ⟨e⟩)
  · simpa [bicategoricalComp, add_assoc] using h a.pt b.pt c.pt d.pt e.pt

/-- The unit object `0` with its unitors: naturality cells are zero. -/
def tensorUnit (ω : H →+ H →+ A) (u : G → G → G → A) : TensorUnit (tensorAssociator ω u) where
  unit := ⟨0⟩
  leftUnitor := equiv _ _ (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => rfl) (fun _ => rfl)
    (fun a => Skeletal.ext (zero_add a.pt)) (fun f => zero_add (deg f))
    (fun η => by
      change 0 + lbl η + 0 = 0 + lbl η
      simp)
    (fun a => by
      change (0 : A) + 0 = (0 + 0) + 0
      simp)
    (fun f g => by
      change (0 : A) + 0 = (-0 + 0) + ω (deg f) 0 + (0 + 0)
      simp)
  rightUnitor := equiv _ _ (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => rfl) (fun _ => rfl)
    (fun a => Skeletal.ext (add_zero a.pt)) (fun f => add_zero (deg f))
    (fun η => by
      change lbl η + 0 + 0 = 0 + lbl η
      simp)
    (fun a => by
      change (0 : A) + 0 = (0 + 0) + 0
      simp)
    (fun f g => by
      change (0 : A) + 0 = (0 + -0) + ω 0 (deg g) + (0 + 0)
      simp)

section Unit

variable (ω : H →+ H →+ A) (u : G → G → G → A) (a b : Skeletal G H A)

@[simp] theorem pt_unit : (tensorUnit ω u).unit.pt = 0 := rfl

@[simp] theorem deg_lApp : deg ((tensorUnit ω u).lApp a) = 0 := rfl

@[simp] theorem deg_rApp : deg ((tensorUnit ω u).rApp a) = 0 := rfl

variable {a b}

@[simp] theorem lbl_lNat (f : a ⟶ b) : lbl ((tensorUnit ω u).lNat f).hom = 0 := rfl

@[simp] theorem lbl_rNat (f : a ⟶ b) : lbl ((tensorUnit ω u).rNat f).hom = 0 := rfl

end Unit

/-- The 2-unitors whose inverse components have the labels `l`, `m` and `r`. -/
def twoUnitors (ω : H →+ H →+ A) (u : G → G → G → A) (l m r : G → G → A) :
    TwoUnitors (tensorUnit ω u) :=
  TwoUnitors.ofInverse
    (leftApp := fun a b => isoOf (l a.pt b.pt) (by simp))
    (left_naturality := fun f g => hom_ext (by simp [eq_of_hom f, eq_of_hom g]))
    (middleApp := fun a b => isoOf (m a.pt b.pt) (by simp))
    (middle_naturality := fun f g => hom_ext (by simp [eq_of_hom f, eq_of_hom g]))
    (rightApp := fun a b => isoOf (r a.pt b.pt) (by simp))
    (right_naturality := fun f g => hom_ext (by simp [eq_of_hom f, eq_of_hom g]; rfl))

section TwoUnitors

variable (ω : H →+ H →+ A) (u : G → G → G → A) (l m r : G → G → A) (a b : Skeletal G H A)

@[simp]
theorem lbl_leftApp : lbl ((twoUnitors ω u l m r).leftApp a b).hom = l a.pt b.pt := rfl

@[simp]
theorem lbl_middleApp : lbl ((twoUnitors ω u l m r).middleApp a b).hom = m a.pt b.pt := rfl

@[simp]
theorem lbl_rightApp : lbl ((twoUnitors ω u l m r).rightApp a b).hom = r a.pt b.pt := rfl

/-- The law (SM2.i) as an equation between labels. -/
theorem unitPrism₂_iff (p : G → G → G → G → A) :
    (twoUnitors ω u l m r).UnitPrism₂ (pentagonator ω u p) ↔
      ∀ a c d, p a 0 c d + m a (c + d) = l c d + m a c := by
  refine ⟨fun h a c d => ?_, fun h a c d => hom_ext ?_⟩
  · simpa [bicategoricalComp, neg_add_eq_iff_eq_add] using congrArg lbl (h ⟨a⟩ ⟨c⟩ ⟨d⟩)
  · simpa [bicategoricalComp, neg_add_eq_iff_eq_add] using h a.pt c.pt d.pt

/-- The law (SM2.ii) as an equation between labels. -/
theorem unitPrism₃_iff (p : G → G → G → G → A) :
    (twoUnitors ω u l m r).UnitPrism₃ (pentagonator ω u p) ↔
      ∀ a b d, p a b 0 d + m (a + b) d = m b d + r a b := by
  refine ⟨fun h a b d => ?_, fun h a b d => hom_ext ?_⟩
  · have := congrArg lbl (h ⟨a⟩ ⟨b⟩ ⟨d⟩)
    simp only [bicategoricalComp] at this
    simp at this
    grind
  · simp [bicategoricalComp]
    grind [h a.pt b.pt d.pt]

end TwoUnitors

end Skeletal

end Supplements
