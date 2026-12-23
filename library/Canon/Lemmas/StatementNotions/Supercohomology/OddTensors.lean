import Canon.Lemmas.StatementNotions.Supercohomology.OddArrows

/-!
# Tensor products of odd 2-morphisms with objects

Objects of a linear Gray category with a fermion act on the 2-morphisms of both parities.  On the
left the line stays at its place; on the right it passes the object by a half-braiding.

## Main definitions

* `StatementNotions.OddArrow.tensorLeft`, `StatementNotions.OddArrow.tensorRight`: the actions of an
  object, as functors.
-/

universe u v₁ u₁

open CategoryTheory Bicategory HigherFusion

noncomputable section

namespace StatementNotions

open FurtherProofs Cells RelativeProduct
open FurtherProofs.EmergentFermions (FermionLines sign)

variable {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear ℂ E]
  [MonoidalCategory E] [BraidedCategory E] (X : CentralCat.{0, u} ℂ ι E) (F : FermionLines E)
  {i j l m : ι}

/-- The action of a line on a tensor product. -/
theorem lineAt_tensor (a : X.toGrayCat.hom i j) (y : X.toGrayCat.hom j l) (s : ZMod 2) :
    lineAt X F (X.toGrayCat.tensor a y) s =
      ((X.toGrayCat.left a).map y y).obj (lineAt X F y s) :=
  X.toGrayCat.actLeft_tensor a y _

/-- Tensoring on the left respects the product of two lines. -/
theorem tensorLeft_lineMul (a : X.toGrayCat.hom i j) (y : X.toGrayCat.hom j l) {s t r : ZMod 2}
    (h : s + t = r) : tensorLeft X.toGrayCat a (cell (lineMul X F y h)) =
      cell (lineMul X F (X.toGrayCat.tensor a y) h) := by
  rw [cell_lineMul, cell_lineMul, tensorLeft_tensor]

/-- Tensoring on the left respects the line of zero. -/
theorem tensorLeft_lineOne (a : X.toGrayCat.hom i j) (y : X.toGrayCat.hom j l) :
    tensorLeft X.toGrayCat a (cell (lineOne X F y)) =
      cell (lineOne X F (X.toGrayCat.tensor a y)) := by
  rw [cell_lineOne, cell_lineOne, tensorLeft_tensor]

/-- The passage of a line past an object on its right. -/
def lineBraiding (y : X.toGrayCat.hom i j) (b : X.toGrayCat.hom j l) (s : ZMod 2) :
    ((X.toGrayCat.right b).map y y).obj (lineAt X F y s) ≅ lineAt X F (X.toGrayCat.tensor y b) s :=
  eqToIso (X.toGrayCat.act_middle y b _) ≪≫
    ((X.toGrayCat.left y).map b b).mapIso (X.central.halfBraiding (F.line s) b) ≪≫
    eqToIso (lineAt_tensor X F y b s).symm

theorem cell_lineBraiding (y : X.toGrayCat.hom i j) (b : X.toGrayCat.hom j l) (s : ZMod 2) :
    cell (lineBraiding X F y b s).hom = tensorLeft X.toGrayCat y (half X (F.line s) b) := by
  rw [lineBraiding, Iso.trans_hom, Iso.trans_hom, cell_comp, cell_comp, eqToIso.hom, eqToIso.hom,
    cell_eqToHom, cell_eqToHom, one_mul, mul_one]
  rfl

/-- Half-braidings respect the products of lines. -/
theorem half_line_mul (b : X.toGrayCat.hom j l) {s t r : ZMod 2} (h : s + t = r) :
    tensorRight X.toGrayCat b (cell (f := endo X (F.line s) j ≫ endo X (F.line t) j)
        (imageMul F (X.central.fn j) h)) * half X (F.line r) b =
      right ((X.toGrayCat.actRight b).obj (endo X (F.line t) j)) (half X (F.line s) b) *
        left ((X.toGrayCat.actLeft b).obj (endo X (F.line s) l)) (half X (F.line t) b) *
        tensorLeft X.toGrayCat b (cell (f := endo X (F.line s) l ≫ endo X (F.line t) l)
          (imageMul F (X.central.fn l) h)) := by
  refine (congrArg (tensorRight _ b · * _) (cell_comp _ _)).trans
    (Eq.trans ?_ (congrArg (_ * tensorLeft _ b ·) (cell_comp _ _)).symm)
  rw [map_mul, map_mul, mul_assoc]
  refine (congrArg (_ * ·) ((centralCore X.central).half_hom (F.mul h).hom b)).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  exact congrArg (· * _) (half_tensor' X _ _ b)

/-- Half-braidings respect the line of zero. -/
theorem half_line_one (b : X.toGrayCat.hom j l) :
    tensorRight X.toGrayCat b (cell (f := 𝟙 (X.toGrayCat.unit j))
        (imageOne F (X.central.fn j))) * half X (F.line 0) b =
      tensorLeft X.toGrayCat b (cell (f := 𝟙 (X.toGrayCat.unit l))
        (imageOne F (X.central.fn l))) := by
  refine (congrArg (tensorRight _ b · * _) (cell_comp _ _)).trans
    (Eq.trans ?_ (congrArg (tensorLeft _ b ·) (cell_comp _ _)).symm)
  rw [map_mul, map_mul, mul_assoc]
  refine (congrArg (_ * ·) ((centralCore X.central).half_hom F.unit.hom b)).trans ?_
  rw [← mul_assoc]
  exact congrArg (· * _) (half_unit X b)

/-- The passage of the line of zero. -/
theorem lineOne_lineBraiding (y : X.toGrayCat.hom i j) (b : X.toGrayCat.hom j l) :
    tensorRight X.toGrayCat b (cell (lineOne X F y)) * cell (lineBraiding X F y b 0).hom =
      cell (lineOne X F (X.toGrayCat.tensor y b)) := by
  rw [cell_lineOne, cell_lineOne, cell_lineBraiding, ← tensorLeft_tensorRight, ← map_mul,
    half_line_one, tensorLeft_tensor]

/-- The passage of a product of two lines. -/
theorem lineMul_lineBraiding (y : X.toGrayCat.hom i j) (b : X.toGrayCat.hom j l) {s t r : ZMod 2}
    (h : s + t = r) :
    tensorRight X.toGrayCat b (cell (lineMul X F y h)) * cell (lineBraiding X F y b r).hom =
      right (((X.toGrayCat.right b).map y y).obj (lineAt X F y t))
          (cell (lineBraiding X F y b s).hom) *
        left (lineAt X F (X.toGrayCat.tensor y b) s) (cell (lineBraiding X F y b t).hom) *
        cell (lineMul X F (X.toGrayCat.tensor y b) h) := by
  rw [cell_lineMul, cell_lineMul, cell_lineBraiding, cell_lineBraiding, cell_lineBraiding,
    ← tensorLeft_tensorRight, ← map_mul, half_line_mul, map_mul, map_mul, tensorLeft_tensor]
  refine congrArg (· * _) (congrArg₂ (· * ·) ?_ ?_)
  · refine (mapFun_right _ _ _).trans (congrArg (fun f => right f _) ?_)
    exact (X.toGrayCat.act_middle y b _).symm
  · refine (mapFun_left _ _ _).trans (congrArg (fun f => left f _) ?_)
    exact (lineAt_tensor X F y b s).symm

variable {X F}

section Left

variable {x y : X.toGrayCat.hom j l} {f g h : OddArrow X F x y}

/-- A 2-morphism with a parity, tensored with an object on its left. -/
def OddHom.tensorLeft (a : X.toGrayCat.hom i j) (η : OddHom f g) :
    OddHom (X := X) (F := F) ⟨((X.toGrayCat.left a).map x y).obj f.toHom⟩
      ⟨((X.toGrayCat.left a).map x y).obj g.toHom⟩ where
  parity := η.parity
  arrow := ((X.toGrayCat.left a).map x y).map η.arrow ≫
    eqToHom (((X.toGrayCat.left a).map_comp _ _).trans
      (congrArg (_ ≫ ·) (lineAt_tensor X F a y _).symm))

theorem OddHom.cell_tensorLeft (a : X.toGrayCat.hom i j) (η : OddHom f g) :
    (η.tensorLeft a).cell = Cells.tensorLeft X.toGrayCat a η.cell := by
  rw [cell, tensorLeft, Cells.cell_comp, cell_eqToHom, mul_one]
  rfl

/-- Tensoring with an object on the left. -/
def OddArrow.tensorLeft (a : X.toGrayCat.hom i j) (x y : X.toGrayCat.hom j l) :
    OddArrow X F x y ⥤ OddArrow X F (X.toGrayCat.tensor a x) (X.toGrayCat.tensor a y) where
  obj f := ⟨((X.toGrayCat.left a).map x y).obj f.toHom⟩
  map η := OddHom.tensorLeft a η
  map_id f := OddHom.ext rfl <| by
    refine (OddHom.cell_tensorLeft a _).trans ?_
    refine (congrArg _ OddHom.cell_id).trans (Eq.trans ?_ OddHom.cell_id.symm)
    rw [mapFun_left, ← mapFun_cell]
    exact congrArg _ (tensorLeft_lineOne X F a y)
  map_comp η θ := OddHom.ext rfl <| by
    refine (OddHom.cell_tensorLeft a _).trans ?_
    refine (congrArg _ (OddHom.cell_comp η θ)).trans (Eq.trans ?_ (OddHom.cell_comp _ _).symm)
    rw [map_mul, map_mul, OddHom.cell_tensorLeft, OddHom.cell_tensorLeft, OddHom.cell, OddHom.cell,
      mapFun_left, mapFun_right, ← mapFun_cell, ← mapFun_cell, tensorLeft_lineMul]
    exact congrArg (fun f => _ * (right f _ * _)) (lineAt_tensor X F a y _).symm

end Left

section Right

/-- The image of a composite of 2-morphisms with parities under a strict functor that carries lines
to lines. -/
theorem cell_comp_image {κ : Type} {Y : CentralCat.{0, u} ℂ κ E} {i' j' : κ}
    {G : X.toGrayCat.hom i j → Y.toGrayCat.hom i' j'}
    (Φ : LinearTwoFun (X.toGrayCat.hom i j) (Y.toGrayCat.hom i' j') G) {x y : X.toGrayCat.hom i j}
    {f g h : x ⟶ y} (L : ∀ s, (Φ.map y y).obj (lineAt X F y s) ≅ lineAt Y F (G y) s)
    {s t r : ZMod 2} (p : t + s = r)
    (hL : mapFun Φ (cell (lineMul X F y p)) * cell (L r).hom =
      right ((Φ.map y y).obj (lineAt X F y s)) (cell (L t).hom) *
        left (lineAt Y F (G y) t) (cell (L s).hom) * cell (lineMul Y F (G y) p))
    (η : f ⟶ g ≫ lineAt X F y s) (θ : g ⟶ h ≫ lineAt X F y t) :
    mapFun Φ (cell η * (right (lineAt X F y s) (cell θ) * left h (cell (lineMul X F y p)))) *
        left ((Φ.map x y).obj h) (cell (L r).hom) =
      mapFun Φ (cell η) * left ((Φ.map x y).obj g) (cell (L s).hom) *
        (right (lineAt Y F (G y) s)
            (mapFun Φ (cell θ) * left ((Φ.map x y).obj h) (cell (L t).hom)) *
          left ((Φ.map x y).obj h) (cell (lineMul Y F (G y) p))) := by
  have e := exchange ((Φ.map _ _).map θ) (L s).hom
  have e' := congrArg (left ((Φ.map x y).obj h)) (exchange (L t).hom (L s).hom)
  rw [← mapFun_cell, Φ.map_comp, left_comp_apply] at e
  rw [map_mul, map_mul] at e'
  simp only [map_mul, mul_assoc]
  rw [mapFun_right, mapFun_left, ← mapFun_cell, ← mapFun_cell, ← map_mul, hL, map_mul, map_mul,
    ← left_right_apply, ← mul_assoc (left _ _) (right _ (mapFun _ _)), e]
  refine congrArg (_ * ·) (Eq.trans ?_ (mul_assoc _ _ _).symm)
  rw [← mul_assoc (left _ (left _ _)), e', mul_assoc]

variable {x y : X.toGrayCat.hom i j} {f g h : OddArrow X F x y}

/-- A 2-morphism with a parity, tensored with an object on its right. -/
def OddHom.tensorRight (b : X.toGrayCat.hom j l) (η : OddHom f g) :
    OddHom (X := X) (F := F) ⟨((X.toGrayCat.right b).map x y).obj f.toHom⟩
      ⟨((X.toGrayCat.right b).map x y).obj g.toHom⟩ where
  parity := η.parity
  arrow := ((X.toGrayCat.right b).map x y).map η.arrow ≫
    eqToHom ((X.toGrayCat.right b).map_comp _ _) ≫ _ ◁ (lineBraiding X F y b _).hom

theorem OddHom.cell_tensorRight (b : X.toGrayCat.hom j l) (η : OddHom f g) :
    (η.tensorRight b).cell = Cells.tensorRight X.toGrayCat b η.cell *
      left (((X.toGrayCat.right b).map x y).obj g.toHom)
        (Cells.cell (lineBraiding X F y b η.parity).hom) := by
  rw [cell, tensorRight, Cells.cell_comp, Cells.cell_comp, cell_eqToHom, one_mul, left_cell]
  rfl

/-- Tensoring with an object on the right. -/
def OddArrow.tensorRight (b : X.toGrayCat.hom j l) (x y : X.toGrayCat.hom i j) :
    OddArrow X F x y ⥤ OddArrow X F (X.toGrayCat.tensor x b) (X.toGrayCat.tensor y b) where
  obj f := ⟨((X.toGrayCat.right b).map x y).obj f.toHom⟩
  map η := OddHom.tensorRight b η
  map_id f := OddHom.ext rfl <| by
    refine (OddHom.cell_tensorRight b (OddHom.id f)).trans (Eq.trans ?_ OddHom.cell_id.symm)
    rw [OddHom.cell_id, mapFun_left, ← mapFun_cell, ← map_mul]
    exact congrArg _ (lineOne_lineBraiding X F y b)
  map_comp {f g h} η θ := OddHom.ext rfl <| by
    refine (OddHom.cell_tensorRight b (OddHom.comp η θ)).trans
      (Eq.trans ?_ (OddHom.cell_comp _ _).symm)
    rw [OddHom.cell_comp, OddHom.cell_tensorRight, OddHom.cell_tensorRight]
    exact cell_comp_image (X.toGrayCat.right b) (lineBraiding X F y b) (add_comm _ _)
      (lineMul_lineBraiding X F y b _) η.arrow θ.arrow

end Right

end StatementNotions
