import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Lines
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.ObjectWords
import Canon.Lemmas.StatementNotions.Supercohomology.EvenCells

/-!
# Odd 2-morphisms

Let `X` be a linear Gray category over a braided category with a fermion.  A 2-morphism of parity
`s` from `f` to `g` is a 2-morphism from `f` to `g` followed by the line of `s`.  They are the
morphisms of a category, whose composites use the products of the lines.

## Main definitions

* `StatementNotions.OddArrow`: the category of the 2-morphisms of both parities.
-/

universe u v₁ u₁ v₂ u₂

open CategoryTheory HigherFusion

noncomputable section

namespace StatementNotions

open FurtherProofs Cells RelativeProduct
open FurtherProofs.EmergentFermions (FermionLines sign)

section Image

open MonoidalCategory Functor.LaxMonoidal

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [BraidedCategory E] (F : FermionLines E) {M : Type u₂} [Category.{v₂} M] [MonoidalCategory M]
  (G : E ⥤ M) [G.Monoidal]

/-- The product of the images of two lines under a monoidal functor. -/
def imageMul {a b c : ZMod 2} (h : a + b = c) :
    G.obj (F.line a) ⊗ G.obj (F.line b) ⟶ G.obj (F.line c) :=
  μ G (F.line a) (F.line b) ≫ G.map (F.mul h).hom

/-- The unit and the image of the line of zero. -/
def imageOne : 𝟙_ M ⟶ G.obj (F.line 0) := ε G ≫ G.map F.unit.hom

theorem imageMul_assoc {a b c ab bc abc : ZMod 2} (h₁ : a + b = ab) (h₂ : ab + c = abc)
    (h₃ : b + c = bc) (h₄ : a + bc = abc) :
    imageMul F G h₁ ▷ G.obj (F.line c) ≫ imageMul F G h₂ =
      (α_ _ _ _).hom ≫ G.obj (F.line a) ◁ imageMul F G h₃ ≫ imageMul F G h₄ := by
  simp only [imageMul, comp_whiskerRight, Category.assoc, μ_natural_left_assoc,
    MonoidalCategory.whiskerLeft_comp, μ_natural_right_assoc, ← G.map_comp, F.mul_assoc h₁ h₂ h₃ h₄]
  simp only [G.map_comp, associativity_assoc]

theorem imageOne_mul (a : ZMod 2) :
    imageOne F G ▷ G.obj (F.line a) ≫ imageMul F G (zero_add a) = (λ_ _).hom := by
  simp only [imageOne, imageMul, comp_whiskerRight, Category.assoc, μ_natural_left_assoc,
    ← G.map_comp, F.unit_mul]
  exact (left_unitality G _).symm

theorem imageMul_one (a : ZMod 2) :
    G.obj (F.line a) ◁ imageOne F G ≫ imageMul F G (add_zero a) = (ρ_ _).hom := by
  simp only [imageOne, imageMul, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    μ_natural_right_assoc, ← G.map_comp, F.mul_unit]
  exact (right_unitality G _).symm

/-- The images of two lines commute up to a sign. -/
theorem braiding_imageMul {M : Type u₂} [Category.{v₂} M] [MonoidalCategory M] [BraidedCategory M]
    [Preadditive M] [Linear ℂ M] (G : E ⥤ M) [G.Braided] [G.Additive] [G.Linear ℂ] {a b c : ZMod 2}
    (h : a + b = c) (h' : b + a = c) :
    (β_ (G.obj (F.line a)) (G.obj (F.line b))).inv ≫ imageMul F G h =
      sign (a * b) • imageMul F G h' := by
  rw [Iso.inv_comp_eq, Linear.comp_smul]
  have e : (β_ (G.obj (F.line a)) (G.obj (F.line b))).hom ≫ imageMul F G h' =
      sign (a * b) • imageMul F G h := by
    rw [imageMul, ← Category.assoc, ← Functor.LaxBraided.braided, Category.assoc, ← G.map_comp,
      F.braiding h h', G.map_smul, Linear.comp_smul, imageMul]
  rw [e, smul_smul, EmergentFermions.sign_mul_self, one_smul]

end Image

open Bicategory

variable {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear ℂ E]
  [MonoidalCategory E] [BraidedCategory E] (X : CentralCat.{0, u} ℂ ι E) (F : FermionLines E)
  {i j l m : ι}

/-- The action of a line on an object, on its right. -/
abbrev lineAt (x : X.toGrayCat.hom i j) (s : ZMod 2) : x ⟶ x := rightValue X x (F.line s)

/-- The product of two lines, acting on an object. -/
def lineMul (x : X.toGrayCat.hom i j) {a b c : ZMod 2} (h : a + b = c) :
    lineAt X F x a ≫ lineAt X F x b ⟶ lineAt X F x c :=
  imageMul F (X.central.fn j ⋙ X.toGrayCat.actLeft x) h

/-- The line of zero acts as the identity. -/
def lineOne (x : X.toGrayCat.hom i j) : 𝟙 x ⟶ lineAt X F x 0 :=
  imageOne F (X.central.fn j ⋙ X.toGrayCat.actLeft x)

theorem lineMul_assoc (x : X.toGrayCat.hom i j) {a b c ab bc abc : ZMod 2} (h₁ : a + b = ab)
    (h₂ : ab + c = abc) (h₃ : b + c = bc) (h₄ : a + bc = abc) :
    right (lineAt X F x c) (cell (lineMul X F x h₁)) * cell (lineMul X F x h₂) =
      left (lineAt X F x a) (cell (lineMul X F x h₃)) * cell (lineMul X F x h₄) := by
  rw [right_cell, left_cell, ← cell_comp, ← cell_comp]
  refine (congrArg cell (imageMul_assoc F (X.central.fn j ⋙ X.toGrayCat.actLeft x)
    h₁ h₂ h₃ h₄)).trans ?_
  exact (cell_comp _ _).trans ((congrArg (· * _) (cell_associator_hom _ _ _)).trans (one_mul _))

theorem lineOne_mul (x : X.toGrayCat.hom i j) {a b : ZMod 2} (h : 0 + a = b) :
    right (lineAt X F x a) (cell (lineOne X F x)) * cell (lineMul X F x h) = 1 := by
  obtain rfl : a = b := (zero_add a).symm.trans h
  rw [right_cell, ← cell_comp]
  exact (congrArg cell (imageOne_mul F (X.central.fn j ⋙ X.toGrayCat.actLeft x) a)).trans
    (cell_leftUnitor_hom _)

theorem lineMul_one (x : X.toGrayCat.hom i j) {a b : ZMod 2} (h : a + 0 = b) :
    left (lineAt X F x a) (cell (lineOne X F x)) * cell (lineMul X F x h) = 1 := by
  obtain rfl : a = b := (add_zero a).symm.trans h
  rw [left_cell, ← cell_comp]
  exact (congrArg cell (imageMul_one F (X.central.fn j ⋙ X.toGrayCat.actLeft x) a)).trans
    (cell_rightUnitor_hom _)

/-- The 1-morphisms between two objects, with the 2-morphisms of both parities between them. -/
structure OddArrow (F : FermionLines E) (x y : X.toGrayCat.hom i j) where
  /-- The 1-morphism. -/
  toHom : x ⟶ y

variable {X F} {x y z : X.toGrayCat.hom i j}

section Laws

variable {f g h h' : x ⟶ y} {a b c : ZMod 2}

theorem lineOne_comp (p : a + 0 = b) (η : f ⟶ g ≫ lineAt X F y a) :
    left f (cell (lineOne X F y)) * (right (lineAt X F y 0) (cell η) *
      left g (cell (lineMul X F y p))) = cell η := by
  rw [← mul_assoc, exchange, left_comp_apply, right_id_cell, mul_assoc, ← map_mul, lineMul_one,
    map_one, mul_one]

theorem comp_lineOne (p : 0 + a = b) (η : f ⟶ g ≫ lineAt X F y a) :
    cell η * (right (lineAt X F y a) (left g (cell (lineOne X F y))) *
      left g (cell (lineMul X F y p))) = cell η := by
  rw [← left_right_apply, ← map_mul, lineOne_mul, map_one, mul_one]

theorem comp_line_assoc {ab bc abc abc' : ZMod 2} (h₁ : c + b = bc) (h₂ : bc + a = abc)
    (h₃ : b + a = ab) (h₄ : c + ab = abc') (η : f ⟶ g ≫ lineAt X F y a)
    (θ : g ⟶ h ≫ lineAt X F y b) (κ : h ⟶ h' ≫ lineAt X F y c) :
    cell η * (right (lineAt X F y a) (cell θ) * left h (cell (lineMul X F y h₃))) *
        (right (lineAt X F y ab) (cell κ) * left h' (cell (lineMul X F y h₄))) =
      cell η * (right (lineAt X F y a) (cell θ * (right (lineAt X F y b) (cell κ) *
        left h' (cell (lineMul X F y h₁)))) * left h' (cell (lineMul X F y h₂))) := by
  obtain rfl : abc = abc' := by rw [← h₂, ← h₄, ← h₁, ← h₃, add_assoc]
  have e := exchange κ (lineMul X F y h₃)
  rw [right_comp_apply, left_comp_apply] at e
  have e' := congrArg (left h') (lineMul_assoc X F y h₁ h₂ h₃ h₄)
  rw [map_mul, map_mul] at e'
  simp only [mul_assoc, map_mul]
  rw [← mul_assoc (left h _) (right _ _), e, mul_assoc, ← e', left_right_apply]

end Laws

/-- A 2-morphism with a parity: a 2-morphism to the target followed by a line. -/
structure OddHom (f g : OddArrow X F x y) where
  /-- The parity. -/
  parity : ZMod 2
  /-- The 2-morphism. -/
  arrow : f.toHom ⟶ g.toHom ≫ lineAt X F y parity

namespace OddHom

variable {f g h : OddArrow X F x y}

/-- The element of the 2-morphism. -/
def cell (η : OddHom f g) : Cells (X.toGrayCat.hom i j) := Cells.cell η.arrow

@[ext]
theorem ext {η θ : OddHom f g} (hs : η.parity = θ.parity) (h : η.cell = θ.cell) : η = θ := by
  obtain ⟨s, η⟩ := η
  obtain ⟨t, θ⟩ := θ
  obtain rfl : s = t := hs
  exact congrArg _ (cell_injective h)

/-- The composite of two 2-morphisms with parities. -/
def comp (η : OddHom f g) (θ : OddHom g h) : OddHom f h where
  parity := η.parity + θ.parity
  arrow := η.arrow ≫ θ.arrow ▷ _ ≫ (α_ _ _ _).hom ≫
    _ ◁ lineMul X F y (add_comm θ.parity η.parity)

theorem cell_comp (η : OddHom f g) (θ : OddHom g h) : (η.comp θ).cell =
    η.cell * (right (lineAt X F y η.parity) θ.cell *
      left h.toHom (Cells.cell (lineMul X F y (add_comm θ.parity η.parity)))) := by
  rw [cell, comp, Cells.cell_comp, Cells.cell_comp, Cells.cell_comp, cell_associator_hom, one_mul,
    cell, cell, right_cell, left_cell]

variable (f) in
/-- The identity. -/
def id : OddHom f f where
  parity := 0
  arrow := (ρ_ _).inv ≫ _ ◁ lineOne X F y

theorem cell_id : (id f).cell = left f.toHom (Cells.cell (lineOne X F y)) := by
  rw [cell, id, Cells.cell_comp, cell_rightUnitor_inv, one_mul, left_cell]

end OddHom

instance : Category (OddArrow X F x y) where
  Hom := OddHom
  id := OddHom.id
  comp := OddHom.comp
  id_comp η := OddHom.ext (zero_add _) <| by
    rw [OddHom.cell_comp, OddHom.cell_id]
    exact lineOne_comp _ η.arrow
  comp_id η := OddHom.ext (add_zero _) <| by
    rw [OddHom.cell_comp, OddHom.cell_id]
    exact comp_lineOne _ η.arrow
  assoc {f g h h'} η θ κ := OddHom.ext (add_assoc _ _ _) <| by
    rw [OddHom.cell_comp, OddHom.cell_comp, OddHom.cell_comp, OddHom.cell_comp]
    exact comp_line_assoc (ab := η.parity + θ.parity) (bc := θ.parity + κ.parity) _ _ _ _
      η.arrow θ.arrow κ.arrow

/-! ### The passage of lines past 1-morphisms -/

section Pass

theorem left_lineAt (x : X.toGrayCat.hom i j) (s : ZMod 2) : left (lineAt X F x s) =
    left (((X.toGrayCat.left x).map _ _).obj ((X.central.fn j).obj (F.line s))) :=
  Cells.left_castEnd _ _

theorem right_lineAt (x : X.toGrayCat.hom i j) (s : ZMod 2) : right (lineAt X F x s) =
    right (((X.toGrayCat.left x).map _ _).obj ((X.central.fn j).obj (F.line s))) :=
  Cells.right_castEnd _ _

theorem left_unit_right {D : LinearGrayCat.{0, u} ℂ ι} {x y : D.hom i j} (p : x ⟶ y) :
    left (((D.right (D.unit j)).map _ _).obj p) = left p :=
  GrayWords.left_of_heq (D.tensor_unit _) (D.tensor_unit _) (D.right_unit x y) p

/-- The element of a multiple of the product of two lines. -/
theorem cell_smul_lineMul (x : X.toGrayCat.hom i j) (r : ℂ) {a b c : ZMod 2} (h : a + b = c) :
    cell (r • lineMul X F x h) = tensorLeft X.toGrayCat x
      (cell (f := endo X (F.line a) j ≫ endo X (F.line b) j)
        (r • imageMul F (X.central.fn j) h)) := by
  have hl : (X.central.fn j).Additive := (X.central.linear j).1
  have hl' : (X.central.fn j).Linear ℂ := (X.central.linear j).2
  have hl'' : (X.toGrayCat.actLeft x).Linear ℂ := inferInstance
  have e : r • lineMul X F x h =
      Functor.LaxMonoidal.μ (X.central.fn j ⋙ X.toGrayCat.actLeft x) (F.line a) (F.line b) ≫
        (X.central.fn j ⋙ X.toGrayCat.actLeft x).map (r • (F.mul h).hom) := by
    rw [Functor.map_smul, Linear.comp_smul]
    rfl
  have e' : r • imageMul F (X.central.fn j) h =
      Functor.LaxMonoidal.μ (X.central.fn j) (F.line a) (F.line b) ≫
        (X.central.fn j).map (r • (F.mul h).hom) := by
    rw [Functor.map_smul, Linear.comp_smul]
    rfl
  rw [e, e']
  exact (cell_comp _ _).trans ((congrArg₂ (· * ·) (cell_mu_left X _ _ x)
    (actLeft_eq x _)).trans ((map_mul _ _ _).symm.trans (congrArg _ (cell_comp _ _).symm)))

/-- The element of the product of two lines. -/
theorem cell_lineMul (x : X.toGrayCat.hom i j) {a b c : ZMod 2} (h : a + b = c) :
    cell (lineMul X F x h) = tensorLeft X.toGrayCat x
      (cell (f := endo X (F.line a) j ≫ endo X (F.line b) j) (imageMul F (X.central.fn j) h)) := by
  have e := cell_smul_lineMul x 1 h (F := F)
  rwa [one_smul, one_smul] at e

/-- The element of the unit and the line of zero. -/
theorem cell_lineOne (x : X.toGrayCat.hom i j) :
    cell (lineOne X F x) = tensorLeft X.toGrayCat x
      (cell (f := 𝟙 (X.toGrayCat.unit j)) (imageOne F (X.central.fn j))) := by
  refine (cell_comp _ _).trans ((congrArg₂ (· * ·) (cell_unit_left X x)
    (actLeft_eq x _)).trans ((map_mul _ _ _).symm.trans (congrArg _ (cell_comp _ _).symm)))

variable (X F)

/-- The passage of a line past a 1-morphism. -/
def linePass (p : x ⟶ y) (s : ZMod 2) : lineAt X F x s ≫ p ≅ p ≫ lineAt X F y s :=
  X.toGrayCat.swapLeft ((X.central.fn j).obj (F.line s)) p

theorem cell_linePass (p : x ⟶ y) (s : ZMod 2) : cell (linePass X F p s).hom =
    crossInv X.toGrayCat p ((X.central.fn j).obj (F.line s)) :=
  cell_castSquare _ _ _ _

theorem linePass_natural (s : ZMod 2) {p q : x ⟶ y} (η : p ⟶ q) :
    left (lineAt X F x s) (cell η) * cell (linePass X F q s).hom =
      cell (linePass X F p s).hom * right (lineAt X F y s) (cell η) := by
  have h := crossInv_natural_left X.toGrayCat η ((X.central.fn j).obj (F.line s))
  rwa [tensorRight_unit, ← left_lineAt, ← right_lineAt, ← cell_linePass, ← cell_linePass] at h

theorem linePass_comp (s : ZMod 2) (p : x ⟶ y) (q : y ⟶ z) : cell (linePass X F (p ≫ q) s).hom =
    right q (cell (linePass X F p s).hom) * left p (cell (linePass X F q s).hom) := by
  have h := crossInv_comp_left X.toGrayCat p q ((X.central.fn j).obj (F.line s))
  rwa [left_unit_right, GrayWords.right_unit_right, ← cell_linePass, ← cell_linePass,
    ← cell_linePass] at h

theorem linePass_lineMul (p : x ⟶ y) {a b c : ZMod 2} (h : a + b = c) :
    right p (cell (lineMul X F x h)) * cell (linePass X F p c).hom =
      left (lineAt X F x a) (cell (linePass X F p b).hom) *
        right (lineAt X F y b) (cell (linePass X F p a).hom) * left p (cell (lineMul X F y h)) := by
  have h := crossInv_natural_right X.toGrayCat p
    (g := endo X (F.line a) j ≫ endo X (F.line b) j) (imageMul F (X.central.fn j) h)
  rwa [left_unit_right, GrayWords.right_unit_right, crossInv_comp_right, ← cell_lineMul,
    ← cell_lineMul, ← left_lineAt, ← right_lineAt, ← cell_linePass, ← cell_linePass,
    ← cell_linePass] at h

theorem linePass_lineOne (p : x ⟶ y) :
    right p (cell (lineOne X F x)) * cell (linePass X F p 0).hom =
      left p (cell (lineOne X F y)) := by
  have h := crossInv_natural_right X.toGrayCat p
    (g := 𝟙 (X.toGrayCat.unit j)) (imageOne F (X.central.fn j))
  rwa [left_unit_right, GrayWords.right_unit_right, crossInv_id_right, one_mul, ← cell_lineOne,
    ← cell_lineOne, ← cell_linePass] at h

theorem crossInv_castEnd_left {D : LinearGrayCat.{0, u} ℂ ι} {x y : D.hom i j} (h : x = y)
    (p : x ⟶ x) {a b : D.hom j l} (f : a ⟶ b) :
    crossInv D ((LinearTwoCat.castEnd h).obj p) f = crossInv D p f := by
  subst h; rfl

theorem cell_braiding_inv (e e' : E) (i : ι) :
    cell (f := endo X e' i ≫ endo X e i) (g := endo X e i ≫ endo X e' i)
      (β_ ((X.central.fn i).obj e) ((X.central.fn i).obj e')).inv =
        crossInv X.toGrayCat (endo X e i) (endo X e' i) := by
  refine inv_eq_inv (cell_braiding X e ((X.central.fn i).obj e')) ?_ (crossInv_mul_cross _ _ _)
  exact (cell_comp _ _).symm.trans ((congrArg cell (Iso.hom_inv_id _)).trans (cell_id _))

/-- Two lines commute up to a sign. -/
theorem linePass_lineAt (x : X.toGrayCat.hom i j) {a b c : ZMod 2} (h : a + b = c)
    (h' : b + a = c) :
    cell (linePass X F (lineAt X F x a) b).hom * cell (lineMul X F x h) =
      cell (sign (a * b) • lineMul X F x h') := by
  have hl : (X.central.fn j).Additive := (X.central.linear j).1
  have hl' : (X.central.fn j).Linear ℂ := (X.central.linear j).2
  have e := congrArg (cell (f := endo X (F.line b) j ≫ endo X (F.line a) j))
    (braiding_imageMul F (X.central.fn j) h h')
  rw [cell_smul_lineMul, cell_linePass, cell_lineMul]
  refine Eq.trans ?_ (congrArg (tensorLeft X.toGrayCat x) e)
  refine Eq.trans ?_ (congrArg (tensorLeft X.toGrayCat x) (cell_comp _ _)).symm
  refine Eq.trans ?_ (map_mul _ _ _).symm
  refine congrArg (· * _) ?_
  refine Eq.trans ?_ (congrArg (tensorLeft X.toGrayCat x) (cell_braiding_inv X _ _ j).symm)
  rw [tensorLeft_crossInv]
  exact crossInv_castEnd_left _ _ _

end Pass

namespace OddHom

variable {f g h : OddArrow X F x y}

/-- The multiples of a 2-morphism with a parity. -/
instance : MulAction ℂ (OddHom f g) where
  smul r η := ⟨η.parity, r • η.arrow⟩
  one_smul η := congrArg (OddHom.mk η.parity) (one_smul ℂ η.arrow)
  mul_smul r r' η := congrArg (OddHom.mk η.parity) (mul_smul r r' η.arrow)

theorem smul_comp (r : ℂ) (η : OddHom f g) (θ : OddHom g h) : (r • η).comp θ = r • η.comp θ :=
  congrArg (OddHom.mk _) (Linear.smul_comp _ _ _ _ _ _)

theorem comp_smul (r : ℂ) (η : OddHom f g) (θ : OddHom g h) : η.comp (r • θ) = r • η.comp θ := by
  refine congrArg (OddHom.mk _) ?_
  change η.arrow ≫ (r • θ.arrow) ▷ _ ≫ _ = r • (η.arrow ≫ θ.arrow ▷ _ ≫ _)
  rw [LocallyLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
  rfl

/-- The element of a multiple of a composite. -/
theorem cell_smul_comp (r : ℂ) (η : OddHom f g) (θ : OddHom g h) : (r • η.comp θ).cell =
    η.cell * (right (lineAt X F y η.parity) θ.cell *
      left h.toHom (Cells.cell (r • lineMul X F y (add_comm θ.parity η.parity)))) := by
  have e : r • η.comp θ = ⟨η.parity + θ.parity, η.arrow ≫ θ.arrow ▷ _ ≫ (α_ _ _ _).hom ≫
      _ ◁ (r • lineMul X F y (add_comm θ.parity η.parity))⟩ := by
    refine congrArg (OddHom.mk _) ?_
    change r • (η.arrow ≫ θ.arrow ▷ _ ≫ (α_ _ _ _).hom ≫ _) = _
    rw [LocallyLinear.whiskerLeft_smul, Linear.comp_smul, Linear.comp_smul, Linear.comp_smul]
    rfl
  rw [e, cell, Cells.cell_comp, Cells.cell_comp, Cells.cell_comp, cell_associator_hom, one_mul,
    cell, cell, right_cell, left_cell]

end OddHom

/-! ### Whiskerings -/

theorem right_comp_line {f g h : x ⟶ y} (q : y ⟶ z) {a b c c' : ZMod 2} (p : b + a = c)
    (p' : b + a = c') (η : f ⟶ g ≫ lineAt X F y a) (θ : g ⟶ h ≫ lineAt X F y b) :
    right q (cell η * (right (lineAt X F y a) (cell θ) * left h (cell (lineMul X F y p)))) *
        left h (cell (linePass X F q c).hom) =
      right q (cell η) * left g (cell (linePass X F q a).hom) *
        (right (lineAt X F z a) (right q (cell θ) * left h (cell (linePass X F q b).hom)) *
          left (h ≫ q) (cell (lineMul X F z p'))) := by
  obtain rfl : c = c' := p.symm.trans p'
  have e := exchange θ (linePass X F q a).hom
  rw [right_comp_apply, right_comp_apply, left_comp_apply] at e
  have e' := congrArg (left h) (linePass_lineMul X F q p)
  rw [map_mul, map_mul, map_mul] at e'
  simp only [mul_assoc, map_mul] at e' ⊢
  rw [← left_right_apply, e', ← mul_assoc (left g _) (right _ _), e, left_comp_apply,
    ← left_right_apply h (lineAt X F z a)]
  simp only [mul_assoc]

namespace OddHom

variable {f g h : OddArrow X F y z}

/-- Whiskering on the left by a 1-morphism. -/
def whiskerLeft (p : x ⟶ y) (η : OddHom f g) :
    OddHom (X := X) (F := F) ⟨p ≫ f.toHom⟩ ⟨p ≫ g.toHom⟩ where
  parity := η.parity
  arrow := p ◁ η.arrow ≫ (α_ _ _ _).inv

theorem cell_whiskerLeft (p : x ⟶ y) (η : OddHom f g) : (η.whiskerLeft p).cell = left p η.cell := by
  rw [cell, whiskerLeft, Cells.cell_comp, cell_associator_inv, mul_one, cell, left_cell]

end OddHom

namespace OddHom

variable {f g h : OddArrow X F x y}

/-- Whiskering on the right by a 1-morphism. -/
def whiskerRight (η : OddHom f g) (q : y ⟶ z) :
    OddHom (X := X) (F := F) ⟨f.toHom ≫ q⟩ ⟨g.toHom ≫ q⟩ where
  parity := η.parity
  arrow := η.arrow ▷ q ≫ (α_ _ _ _).hom ≫ g.toHom ◁ (linePass X F q η.parity).hom ≫ (α_ _ _ _).inv

theorem cell_whiskerRight (η : OddHom f g) (q : y ⟶ z) : (η.whiskerRight q).cell =
    right q η.cell * left g.toHom (Cells.cell (linePass X F q η.parity).hom) := by
  rw [cell, whiskerRight, Cells.cell_comp, Cells.cell_comp, Cells.cell_comp, cell_associator_inv,
    cell_associator_hom, mul_one, one_mul, cell, left_cell, right_cell]

end OddHom

namespace OddArrow

/-- Whiskering on the left by a 1-morphism. -/
def whiskerLeft (p : x ⟶ y) : OddArrow X F y z ⥤ OddArrow X F x z where
  obj f := ⟨p ≫ f.toHom⟩
  map := OddHom.whiskerLeft p
  map_id f := OddHom.ext rfl <| by
    refine (OddHom.cell_whiskerLeft p _).trans ?_
    exact (congrArg (left p) (OddHom.cell_id (f := f))).trans
      ((left_comp_apply _ _ _).symm.trans (OddHom.cell_id (f := ⟨p ≫ f.toHom⟩)).symm)
  map_comp η θ := OddHom.ext rfl <| by
    refine (OddHom.cell_whiskerLeft p _).trans ?_
    refine Eq.trans ?_ (OddHom.cell_comp _ _).symm
    refine (congrArg (left p) (OddHom.cell_comp η θ)).trans ?_
    rw [OddHom.cell_whiskerLeft, OddHom.cell_whiskerLeft, map_mul, map_mul, left_right_apply,
      left_comp_apply]
    rfl

/-- Whiskering on the right by a 1-morphism. -/
def whiskerRight (q : y ⟶ z) : OddArrow X F x y ⥤ OddArrow X F x z where
  obj f := ⟨f.toHom ≫ q⟩
  map η := OddHom.whiskerRight η q
  map_id f := OddHom.ext rfl <| by
    refine (OddHom.cell_whiskerRight _ q).trans ?_
    refine (congrArg (right q · * _) (OddHom.cell_id (f := f))).trans ?_
    refine Eq.trans ?_ (OddHom.cell_id (f := ⟨f.toHom ≫ q⟩)).symm
    rw [← left_right_apply, left_comp_apply, ← linePass_lineOne, map_mul]
    rfl
  map_comp η θ := OddHom.ext rfl <| by
    refine (OddHom.cell_whiskerRight _ q).trans ?_
    refine Eq.trans ?_ (OddHom.cell_comp _ _).symm
    refine (congrArg (right q · * _) (OddHom.cell_comp η θ)).trans ?_
    rw [OddHom.cell_whiskerRight, OddHom.cell_whiskerRight]
    exact right_comp_line q _ _ _ _

end OddArrow

theorem exchange_line {f f' : x ⟶ y} {g g' : y ⟶ z} {a b c c' : ZMod 2} (p : b + a = c)
    (p' : a + b = c') (η : f ⟶ f' ≫ lineAt X F y a) (θ : g ⟶ g' ≫ lineAt X F z b) :
    right g (cell η) * left f' (cell (linePass X F g a).hom) *
        (right (lineAt X F z a) (left f' (cell θ)) * left (f' ≫ g') (cell (lineMul X F z p))) =
      left f (cell θ) * (right (lineAt X F z b)
        (right g' (cell η) * left f' (cell (linePass X F g' a).hom)) *
          left (f' ≫ g') (cell (sign (a * b) • lineMul X F z p'))) := by
  obtain rfl : c = c' := by rw [← p, ← p', add_comm]
  have e := exchange η θ
  rw [right_comp_apply, left_comp_apply] at e
  have e' : cell (linePass X F g a).hom * (right (lineAt X F z a) (cell θ) *
      left g' (cell (lineMul X F z p))) =
        left (lineAt X F y a) (cell θ) * (right (lineAt X F z b) (cell (linePass X F g' a).hom) *
          left g' (cell (sign (a * b) • lineMul X F z p'))) := by
    rw [← mul_assoc, ← linePass_natural, linePass_comp, mul_comm a b, ← linePass_lineAt X F z p p',
      map_mul]
    simp only [mul_assoc]
  have e'' := congrArg (left f') e'
  simp only [map_mul] at e''
  rw [map_mul, ← mul_assoc (left f _), ← mul_assoc (left f _), e, ← left_right_apply,
    ← left_right_apply, left_comp_apply, left_comp_apply]
  simp only [mul_assoc]
  rw [e'']

/-- The exchange law: two odd 2-morphisms anticommute. -/
theorem OddHom.exchange {f f' : OddArrow X F x y} {g g' : OddArrow X F y z} (η : OddHom f f')
    (θ : OddHom g g') : (η.whiskerRight g.toHom).comp (θ.whiskerLeft f'.toHom) =
      sign (η.parity * θ.parity) • (θ.whiskerLeft f.toHom).comp (η.whiskerRight g'.toHom) :=
  OddHom.ext (add_comm _ _) <| by
    rw [OddHom.cell_smul_comp, OddHom.cell_comp, OddHom.cell_whiskerLeft, OddHom.cell_whiskerLeft,
      OddHom.cell_whiskerRight, OddHom.cell_whiskerRight]
    exact exchange_line _ _ _ _

end StatementNotions
