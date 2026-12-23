import Canon.Lemmas.StatementNotions.Supercohomology.OddWhiskers
import Canon.Lemmas.StatementNotions.Supercohomology.PassageMaps

/-!
# Images of odd 2-morphisms

Morphisms of linear Gray categories over a braided category with a fermion act on the 2-morphisms
of both parities.

## Main definitions

* `StatementNotions.OddHom.map Φ`: the image of a 2-morphism with a parity.
* `StatementNotions.OddCells.map Φ`: the homomorphism of words.
-/

universe u v₁ u₁

open CategoryTheory Bicategory HigherFusion

noncomputable section

namespace StatementNotions

open FurtherProofs Cells RelativeProduct KappaPassage
open FurtherProofs.EmergentFermions (FermionLines sign)
open FurtherProofs.MultifusionClassification (word_fn_left word_fn_right left_fn_left
  left_fn_right)
open UniversalMonoid (word word_comp word_eqToHom)

variable {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear ℂ E]
  [MonoidalCategory E] [BraidedCategory E] {X Y : CentralCat.{0, u} ℂ ι E} (F : FermionLines E)
  (Φ : X ⟶ Y) {i j l m : ι}

/-- The isomorphisms of a morphism respect the products of lines. -/
theorem compatIso_lineMul (j : ι) {s t r : ZMod 2} (h : s + t = r) :
    mapFun (Φ.functor.fn j j) (cell (f := endo X (F.line s) j ≫ endo X (F.line t) j)
        (imageMul F (X.central.fn j) h)) * cell (compatIso Φ j (F.line r)).hom =
      right ((Φ.functor.endMap j).obj (endo X (F.line t) j)) (cell (compatIso Φ j (F.line s)).hom) *
        left (endo Y (F.line s) j) (cell (compatIso Φ j (F.line t)).hom) *
        cell (f := endo Y (F.line s) j ≫ endo Y (F.line t) j) (imageMul F (Y.central.fn j) h) := by
  refine (congrArg (mapFun _ · * _) (cell_comp _ _)).trans
    (Eq.trans ?_ (congrArg (_ * ·) (cell_comp _ _)).symm)
  rw [map_mul, mul_assoc]
  refine (congrArg (_ * ·) (compatIso_natural Φ j (F.mul h).hom)).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  exact congrArg (· * _) (compatIso_mul Φ j _ _)

/-- The isomorphisms of a morphism respect the line of zero. -/
theorem compatIso_lineOne (j : ι) :
    mapFun (Φ.functor.fn j j) (cell (f := 𝟙 (X.toGrayCat.unit j)) (imageOne F (X.central.fn j))) *
        cell (compatIso Φ j (F.line 0)).hom =
      cell (f := 𝟙 (Y.toGrayCat.unit j)) (imageOne F (Y.central.fn j)) := by
  refine (congrArg (mapFun _ · * _) (cell_comp _ _)).trans (Eq.trans ?_ (cell_comp _ _).symm)
  rw [map_mul, mul_assoc]
  refine (congrArg (_ * ·) (compatIso_natural Φ j F.unit.hom)).trans ?_
  rw [← mul_assoc]
  exact congrArg (· * _) (compatIso_unit Φ j)

theorem right_map_lineAt (y : X.toGrayCat.hom i j) (s : ZMod 2) :
    right (((Φ.functor.fn i j).map y y).obj (lineAt X F y s)) =
      right (((Y.toGrayCat.left (Φ.functor.obj i j y)).map _ _).obj
        ((Φ.functor.endMap j).obj (endo X (F.line s) j))) :=
  (congrArg right (Functor.congr_obj (Φ.functor.actLeft_comp_fn y) _)).trans
    (Cells.right_castEnd _ _)

/-- The image of the product of two lines. -/
theorem lineMul_lineMap (y : X.toGrayCat.hom i j) {s t r : ZMod 2} (h : s + t = r) :
    mapFun (Φ.functor.fn i j) (cell (lineMul X F y h)) * cell (lineMap Φ F y r).hom =
      right (((Φ.functor.fn i j).map y y).obj (lineAt X F y t)) (cell (lineMap Φ F y s).hom) *
        left (lineAt Y F (Φ.functor.obj i j y) s) (cell (lineMap Φ F y t).hom) *
        cell (lineMul Y F (Φ.functor.obj i j y) h) := by
  rw [cell_lineMul, cell_lineMul, cell_lineMap, cell_lineMap, cell_lineMap,
    mapFun_tensorLeft, ← map_mul, compatIso_lineMul, map_mul, map_mul, right_map_lineAt,
    left_lineAt]
  exact congrArg (· * _) (congrArg₂ (· * ·) (mapFun_right _ _ _) (mapFun_left _ _ _))

/-- The image of the line of zero. -/
theorem lineOne_lineMap (y : X.toGrayCat.hom i j) :
    mapFun (Φ.functor.fn i j) (cell (lineOne X F y)) * cell (lineMap Φ F y 0).hom =
      cell (lineOne Y F (Φ.functor.obj i j y)) := by
  rw [cell_lineOne, cell_lineOne, cell_lineMap, mapFun_tensorLeft, ← map_mul, compatIso_lineOne]

theorem crossInv_castEnd_right {D : LinearGrayCat.{0, u} ℂ ι} {x y : D.hom j l} (h : x = y)
    {a b : D.hom i j} (f : a ⟶ b) (p : x ⟶ x) :
    crossInv D f ((LinearTwoCat.castEnd h).obj p) = crossInv D f p := by
  subst h; rfl

/-- The passage of a line past a 1-morphism is preserved. -/
theorem linePass_lineMap {y z : X.toGrayCat.hom i j} (q : y ⟶ z) (s : ZMod 2) :
    mapFun (Φ.functor.fn i j) (cell (linePass X F q s).hom) *
        left (((Φ.functor.fn i j).map y z).obj q) (cell (lineMap Φ F z s).hom) =
      right (((Φ.functor.fn i j).map y z).obj q) (cell (lineMap Φ F y s).hom) *
        cell (linePass Y F (((Φ.functor.fn i j).map y z).obj q) s).hom := by
  have h := crossInv_natural_right Y.toGrayCat (((Φ.functor.fn i j).map y z).obj q)
    (compatIso Φ j (F.line s)).hom
  rw [left_unit_right, GrayWords.right_unit_right] at h
  rw [cell_linePass, cell_linePass, cell_lineMap, cell_lineMap, mapFun_crossInv]
  exact (congrArg (· * _) (crossInv_castEnd_right _ _ _).symm).trans h.symm

/-- The image of a line on a tensor product. -/
theorem cell_lineMap_tensor (a : X.toGrayCat.hom i j) (y : X.toGrayCat.hom j l) (s : ZMod 2) :
    cell (lineMap Φ F (X.toGrayCat.tensor a y) s).hom =
      tensorLeft Y.toGrayCat (Φ.functor.obj i j a) (cell (lineMap Φ F y s).hom) := by
  rw [cell_lineMap, cell_lineMap, Φ.functor.obj_tensor, Cells.tensorLeft_tensor]

/-- The passage of a line past an object is preserved. -/
theorem lineBraiding_lineMap (y : X.toGrayCat.hom i j) (b : X.toGrayCat.hom j l) (s : ZMod 2) :
    mapFun (Φ.functor.fn i l) (cell (lineBraiding X F y b s).hom) *
        cell (lineMap Φ F (X.toGrayCat.tensor y b) s).hom =
      tensorRight Y.toGrayCat (Φ.functor.obj j l b) (cell (lineMap Φ F y s).hom) *
        cell (lineBraiding Y F (Φ.functor.obj i j y) (Φ.functor.obj j l b) s).hom := by
  have h := congrArg (tensorLeft Y.toGrayCat (Φ.functor.obj i j y))
    (compatIso_half Φ (F.line s) b)
  rw [map_mul, map_mul, ← Cells.tensorLeft_tensor, Cells.tensorLeft_tensorRight] at h
  rw [cell_lineBraiding, cell_lineBraiding, cell_lineMap, cell_lineMap, mapFun_tensorLeft,
    Φ.functor.obj_tensor]
  exact h

variable {F}

section

variable {x y : X.toGrayCat.hom i j} {f g h : OddArrow X F x y}

/-- The image of a 1-morphism. -/
abbrev OddArrow.image (f : OddArrow X F x y) :
    OddArrow Y F (Φ.functor.obj i j x) (Φ.functor.obj i j y) :=
  ⟨((Φ.functor.fn i j).map x y).obj f.toHom⟩

/-- The image of a 2-morphism with a parity. -/
def OddHom.map (η : OddHom f g) : OddHom (f.image Φ) (g.image Φ) where
  parity := η.parity
  arrow := ((Φ.functor.fn i j).map x y).map η.arrow ≫
    eqToHom ((Φ.functor.fn i j).map_comp _ _) ≫ _ ◁ (lineMap Φ F y η.parity).hom

theorem OddHom.cell_map (η : OddHom f g) : (η.map Φ).cell =
    mapFun (Φ.functor.fn i j) η.cell *
      left (g.image Φ).toHom (Cells.cell (lineMap Φ F y η.parity).hom) := by
  rw [cell, map, Cells.cell_comp, Cells.cell_comp, cell_eqToHom, one_mul, left_cell]
  rfl

theorem OddHom.map_id (f : OddArrow X F x y) : (OddHom.id f).map Φ = OddHom.id (f.image Φ) :=
  OddHom.ext rfl <| by
    refine (OddHom.cell_map Φ (OddHom.id f)).trans (Eq.trans ?_ OddHom.cell_id.symm)
    rw [OddHom.cell_id, mapFun_left, ← mapFun_cell, ← map_mul]
    exact congrArg _ (lineOne_lineMap F Φ y)

theorem OddHom.map_comp (η : OddHom f g) (θ : OddHom g h) :
    (η.comp θ).map Φ = (η.map Φ).comp (θ.map Φ) :=
  OddHom.ext rfl <| by
    refine (OddHom.cell_map Φ (η.comp θ)).trans (Eq.trans ?_ (OddHom.cell_comp _ _).symm)
    rw [OddHom.cell_comp, OddHom.cell_map, OddHom.cell_map]
    exact cell_comp_image (Φ.functor.fn i j) (lineMap Φ F y) (add_comm _ _)
      (lineMul_lineMap F Φ y _) η.arrow θ.arrow

end

namespace OddCells

/-- The action of a morphism on words of 2-morphisms with parities. -/
def map : OddCells X F i j →* OddCells Y F i j :=
  lift (fun η => (η.map Φ).word)
    (fun η θ => (congrArg OddHom.word (η.map_comp Φ θ)).trans (OddHom.word_comp _ _))
    (fun f => (congrArg OddHom.word (OddHom.map_id Φ f)).trans (OddHom.word_id _))

theorem map_word {x y : X.toGrayCat.hom i j} {f g : OddArrow X F x y} (η : OddHom f g) :
    map Φ η.word = (η.map Φ).word := rfl

/-- Morphisms respect tensoring on the left. -/
theorem map_tensorLeft (a : X.toGrayCat.hom i j) (ω : OddCells X F j l) :
    map Φ (tensorLeft a ω) = tensorLeft (Φ.functor.obj i j a) (map Φ ω) := by
  refine DFunLike.congr_fun (f := (map Φ).comp (tensorLeft a))
    (g := (tensorLeft (Φ.functor.obj i j a)).comp (map Φ)) (hom_ext fun {x y f g} η => ?_) ω
  refine OddHom.word_eq (Φ.functor.obj_tensor _ _) (Φ.functor.obj_tensor _ _)
    (word_fn_left Φ.functor a f.toHom) (word_fn_left Φ.functor a g.toHom) rfl ?_
  rw [OddHom.cell_map, OddHom.cell_tensorLeft, OddHom.cell_tensorLeft, OddHom.cell_map, map_mul,
    mapFun_tensorLeft, mapFun_left, ← mapFun_cell, ← cell_lineMap_tensor, ← left_fn_left]
  rfl

/-- Morphisms respect tensoring on the right. -/
theorem map_tensorRight (b : X.toGrayCat.hom j l) (ω : OddCells X F i j) :
    map Φ (tensorRight b ω) = tensorRight (Φ.functor.obj j l b) (map Φ ω) := by
  refine DFunLike.congr_fun (f := (map Φ).comp (tensorRight b))
    (g := (tensorRight (Φ.functor.obj j l b)).comp (map Φ)) (hom_ext fun {x y f g} η => ?_) ω
  refine OddHom.word_eq (Φ.functor.obj_tensor _ _) (Φ.functor.obj_tensor _ _)
    (word_fn_right Φ.functor b f.toHom) (word_fn_right Φ.functor b g.toHom) rfl ?_
  have h := congrArg (Cells.left (((Φ.functor.fn i l).map _ _).obj
    (((X.toGrayCat.right b).map x y).obj g.toHom))) (lineBraiding_lineMap F Φ y b η.parity)
  rw [OddHom.cell_map, OddHom.cell_tensorRight, OddHom.cell_tensorRight, OddHom.cell_map, map_mul,
    map_mul, mapFun_tensorRight, mapFun_left, mapFun_left, mul_assoc, mul_assoc, ← mapFun_cell,
    ← mapFun_cell, ← left_fn_right, ← map_mul, ← map_mul]
  exact congrArg (_ * ·) h

/-- Morphisms respect whiskering on the right. -/
theorem map_right {x y z : X.toGrayCat.hom i j} (q : y ⟶ z) {f g : OddArrow X F x y}
    (η : OddHom f g) :
    map Φ (right q η.word) = right (((Φ.functor.fn i j).map y z).obj q) (map Φ η.word) := by
  rw [right_word, map_word, map_word, right_word]
  refine OddHom.word_eq rfl rfl (congrArg word ((Φ.functor.fn i j).map_comp _ _))
    (congrArg word ((Φ.functor.fn i j).map_comp _ _)) rfl ?_
  have h := congrArg (Cells.left (((Φ.functor.fn i j).map x y).obj g.toHom))
    (linePass_lineMap F Φ q η.parity)
  rw [map_mul, map_mul, ← left_comp_apply, ← (Φ.functor.fn i j).map_comp] at h
  rw [OddHom.cell_map, OddHom.cell_whiskerRight, OddHom.cell_whiskerRight, OddHom.cell_map,
    map_mul, map_mul, OddHom.cell, mapFun_right, mapFun_left, ← mapFun_cell, ← mapFun_cell,
    ← left_right_apply, mul_assoc, mul_assoc]
  exact congrArg (_ * ·) h

end OddCells

end StatementNotions
