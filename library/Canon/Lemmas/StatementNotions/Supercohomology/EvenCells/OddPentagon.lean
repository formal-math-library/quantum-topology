import Canon.Lemmas.StatementNotions.Supercohomology.EvenCells.LineValues
import Canon.Lemmas.StatementNotions.Supercohomology.FiveVertices

/-!
# The pentagon at a vertex and its 2-morphisms with parities

Even cells are related at a vertex by a pentagon.  With the values of the central functor on the two
lines as names, its two outer sides are composites of associators, as 2-morphisms with parities.

## Main statements

* `StatementNotions.EvenCells.cell_sourceHom_lineValues`: the side with two associators.
* `StatementNotions.EvenCells.cell_targetHom_lineValues`: the side with three associators.
-/

open CategoryTheory Bicategory HigherFusion TensorCat

noncomputable section

namespace StatementNotions

open FurtherProofs Cells GrayWords RelativeProduct
open FurtherProofs.MultifusionClassification (PathObj word_paste)
open UniversalMonoid (word_comp word_eqToHom word_injective)

section

variable {B : Type*} [Bicategory B] [Bicategory.Strict B] {x y x' y' : B}

/-- Whiskering on the left by a 1-morphism does not depend on the names of its ends. -/
theorem left_of_word (hx : x = x') (hy : y = y') {f : x ⟶ y} {g : x' ⟶ y'}
    (h : UniversalMonoid.word f = UniversalMonoid.word g) (z : Cells B) :
    Cells.left f z = Cells.left g z := by
  subst hx hy
  rw [word_injective h]

/-- Whiskering on the right by a 1-morphism does not depend on the names of its ends. -/
theorem right_of_word (hx : x = x') (hy : y = y') {f : x ⟶ y} {g : x' ⟶ y'}
    (h : UniversalMonoid.word f = UniversalMonoid.word g) (z : Cells B) :
    Cells.right f z = Cells.right g z := by
  subst hx hy
  rw [word_injective h]

end

variable {ι : Type}

/-- An inverse interchange does not see identifications before its second 1-morphism. -/
theorem crossInv_eqToHom_comp_right {D : LinearGrayCat.{0, 0} ℂ ι} {i j l : ι} {a a' : D.hom i j}
    {b b' b'' : D.hom j l} (f : a ⟶ a') (h : b = b') (g : b' ⟶ b'') :
    crossInv D f (eqToHom h ≫ g) = crossInv D f g := by
  subst h
  rw [eqToHom_refl, Bicategory.Strict.id_comp]

namespace EvenCells

variable {X : CentralCat.{0, 0} ℂ ι (SuperVec ℂ).1} (c : EvenCells X superLines.line)
  (a b d e t : ι)

/-- The comparison of the multiplications at a vertex is an associator. -/
theorem cell_squareMul_lineValues : Cells.cell (c.squareMul (lineValues X t) a b d).iso.hom =
    Cells.cell (c.assoc a b d t).hom := by
  rw [cell_squareMul]
  exact (congrArg (_ * ·) ((congrArg _ (cell_id _)).trans (map_one _))).trans (mul_one _)

/-- The square of a cell is its multiplication, up to the names of its ends. -/
theorem word_arrow : UniversalMonoid.word (c.square t a b).arrow =
    UniversalMonoid.word (c.mul a b t) :=
  (word_comp _ _).trans ((congrArg (_ * ·) (word_eqToHom _)).trans (mul_one _))

/-- The side of the pentagon with two associators. -/
theorem cell_sourceHom_lineValues : Cells.cell (c.sourceHom (lineValues X t) a b d e).iso.hom =
    Cells.left (((X.toGrayCat.right (c.obj e t)).map _ _).obj
      (((X.toGrayCat.right (c.obj d e)).map _ _).obj (c.mul a b d)))
        (Cells.cell (c.assoc a d e t).hom) *
    Cells.right (lineAt X superLines (c.obj a t) (c.parity a d e t))
      (Cells.right (c.mul a d t) (cross X.toGrayCat (c.mul a b d) (c.mul d e t)) *
        Cells.left (((X.toGrayCat.left (X.toGrayCat.tensor (c.obj a b) (c.obj b d))).map _ _).obj
          (c.mul d e t)) (Cells.cell (c.assoc a b d t).hom)) := by
  rw [sourceHom, PathObj.Hom.cell_iso_comp, cell_squareMul_lineValues, PathObj.Hom.cell_iso_right,
    cell_squareMul_lineValues]
  refine congrArg₂ (· * ·) rfl ?_
  refine (right_of_word ?_ ?_ ?_ _).trans (congrArg _ (congrArg₂ (· * ·)
    ((right_of_word ?_ ?_ ?_ _).trans (congrArg _ (cross_comp_eqToHom_right _ _ _ _)))
    ((left_of_word ?_ ?_ ?_ _).trans (congrArg _ (tensorRight_unit _ _)))))
  · exact (congrArg _ (X.toGrayCat.unit_tensor _)).trans (X.toGrayCat.tensor_unit _)
  · exact X.toGrayCat.tensor_unit _
  · exact word_left_unit _ _ _
  · exact X.toGrayCat.tensor_unit _
  · exact (X.toGrayCat.tensor_unit _).trans (X.toGrayCat.tensor_unit _)
  · exact (word_unit_right _ _).trans (c.word_arrow a d _)
  · rfl
  · exact congrArg _ (X.toGrayCat.tensor_unit _)
  · simp only [square, PathObj.tensor, LinearTwoFun.map_comp, obj_eqToHom, word_comp, word_eqToHom,
      mul_one]

/-- Whiskering on the right by the square of a cell. -/
theorem right_arrow (z : Cells (X.toGrayCat.hom a t)) :
    Cells.right (c.square t a b).arrow z = Cells.right (c.mul a b t) z :=
  right_of_word rfl (X.toGrayCat.tensor_unit _) (c.word_arrow a b _) z

/-- The action of a line on an object, from its action on the unit. -/
theorem word_left_rightValue (s : ZMod 2) : UniversalMonoid.word
    (((X.toGrayCat.left (c.obj a t)).map _ _).obj
      (rightValue X (X.toGrayCat.unit t) (superLines.line s))) =
        UniversalMonoid.word (lineAt X superLines (c.obj a t) s) := by
  have h {y : X.toGrayCat.hom a t} (h : y = c.obj a t) :
      UniversalMonoid.word (lineAt X superLines y s) =
        UniversalMonoid.word (lineAt X superLines (c.obj a t) s) := by
    subst h
    rfl
  exact (congrArg UniversalMonoid.word (lineAt_tensor X superLines _ _ s)).symm.trans
    (h (X.toGrayCat.tensor_unit _))

/-- Whiskering on the right by the action of a line. -/
theorem right_line (s : ZMod 2) (z : Cells (X.toGrayCat.hom a t)) :
    Cells.right (((X.toGrayCat.left (c.obj a t)).map _ _).obj
      (rightValue X (X.toGrayCat.unit t) (superLines.line s))) z =
        Cells.right (lineAt X superLines (c.obj a t) s) z :=
  right_of_word (X.toGrayCat.tensor_unit _) (X.toGrayCat.tensor_unit _)
    (c.word_left_rightValue a t s) z

/-- Whiskering on the right by the action of two lines. -/
theorem right_line_line (s : ZMod 2) (z : Cells (X.toGrayCat.hom a t)) :
    Cells.right (((X.toGrayCat.left (c.obj a t)).map _ _).obj
      ((c.squareMul (lineValues X t) a b e).snd ≫
        rightValue X (X.toGrayCat.unit t) (superLines.line s))) z =
      Cells.right (lineAt X superLines (c.obj a t) s)
        (Cells.right (lineAt X superLines (c.obj a t) (c.parity a b e t)) z) := by
  rw [← right_comp_apply]
  refine right_of_word ?_ ?_ ?_ z
  · exact (congrArg _ (X.toGrayCat.unit_tensor _)).trans (X.toGrayCat.tensor_unit _)
  · exact X.toGrayCat.tensor_unit _
  · exact (congrArg UniversalMonoid.word ((X.toGrayCat.left (c.obj a t)).map_comp _ _)).trans
      ((word_comp _ _).trans ((congrArg₂ (· * ·) (word_left_unit _ _ _)
        (c.word_left_rightValue a t s)).trans (word_comp _ _).symm))

/-- The interchange of the square of a cell with a line. -/
theorem crossInv_line (s : ZMod 2) : crossInv X.toGrayCat (c.square t a e).arrow
      ((X.central.fn t).obj (superLines.line s)) =
        Cells.cell (linePass X superLines (c.mul a e t) s).hom := by
  rw [cell_linePass]
  exact crossInv_comp_eqToHom _ _ _ _

/-- Whiskering on the right by the square of a cell, after tensoring on the left. -/
theorem right_arrow_tensorLeft (z : Cells (X.toGrayCat.hom b t)) :
    Cells.right (((X.toGrayCat.right (c.square t b e).snd).map _ _).obj
        (c.square t a b).arrow) (tensorLeft X.toGrayCat (c.square t a b).fst z) =
      Cells.right (c.mul a b t) (tensorLeft X.toGrayCat (c.obj a b) z) := by
  refine right_of_word ?_ ?_ ?_ _
  · exact X.toGrayCat.tensor_unit _
  · exact (X.toGrayCat.tensor_unit _).trans (X.toGrayCat.tensor_unit _)
  · exact (word_unit_right _ _).trans (c.word_arrow a b _)

/-- The interchange of two squares, whiskered on the left by a third one. -/
theorem left_crossInv : Cells.left (((X.toGrayCat.left (c.square t a b).fst).map _ _).obj
        ((c.square t b d).tensor (c.square t d e)).arrow)
          (crossInv X.toGrayCat (c.square t a b).arrow (c.squareMul (lineValues X t) b d e).snd) =
      Cells.left (((X.toGrayCat.left (c.obj a b)).map _ _).obj
        (eqToHom (X.toGrayCat.tensor_assoc _ _ _) ≫ ((X.toGrayCat.left (c.obj b d)).map _ _).obj
          (c.mul d e t) ≫ c.mul b d t))
            (Cells.cell (linePass X superLines (c.mul a b t) (c.parity b d e t)).hom) := by
  rw [← crossInv_line]
  refine (left_of_word ?_ ?_ ?_ _).trans (congrArg _ (crossInv_eqToHom_comp_right _ _ _))
  · rfl
  · exact congrArg _ ((congrArg _ (X.toGrayCat.unit_tensor _)).trans (X.toGrayCat.tensor_unit _))
  · simp only [PathObj.tensor, square, ← leftWord_word, word_paste, word_comp, word_eqToHom,
      word_unit_right, one_mul, mul_one]

/-- Whiskering on the left by the target of an associator. -/
theorem left_target (z : Cells (X.toGrayCat.hom a t)) :
    Cells.left (((X.toGrayCat.right (c.obj e t)).map _ _).obj
      (eqToHom (X.toGrayCat.tensor_assoc _ _ _) ≫ ((X.toGrayCat.left (c.obj a b)).map _ _).obj
        (c.mul b d e) ≫ c.mul a b e)) z =
      Cells.left (((X.toGrayCat.right (c.obj e t)).map _ _).obj
        (((X.toGrayCat.left (c.obj a b)).map _ _).obj (c.mul b d e)))
          (Cells.left (((X.toGrayCat.right (c.obj e t)).map _ _).obj (c.mul a b e)) z) := by
  rw [← left_comp_apply]
  refine left_of_word ?_ rfl ?_ z
  · exact congrArg (X.toGrayCat.tensor · _) (X.toGrayCat.tensor_assoc _ _ _)
  · simp only [LinearTwoFun.map_comp, obj_eqToHom, word_comp, word_eqToHom, one_mul]

/-- The element of the first of three associators. -/
theorem cell_first : (((c.oddAssoc (F := superLines) a b d e).tensorRight (c.obj e t)).whiskerRight
      (c.mul a e t)).cell =
    Cells.right (c.mul a e t) (tensorRight X.toGrayCat (c.obj e t)
        (Cells.cell (c.assoc a b d e).hom)) *
      Cells.left (((X.toGrayCat.right (c.obj e t)).map _ _).obj
        (((X.toGrayCat.left (c.obj a b)).map _ _).obj (c.mul b d e)))
          (Cells.left (((X.toGrayCat.right (c.obj e t)).map _ _).obj (c.mul a b e))
            (Cells.right (c.mul a e t) (tensorLeft X.toGrayCat (c.obj a e)
              (half X (superLines.line (c.parity a b d e)) (c.obj e t))) *
              Cells.cell (linePass X superLines (c.mul a e t) (c.parity a b d e)).hom)) := by
  have h₁ := OddHom.cell_whiskerRight ((c.oddAssoc (F := superLines) a b d e).tensorRight
    (c.obj e t)) (c.mul a e t)
  have h₂ := OddHom.cell_tensorRight (c.obj e t) (c.oddAssoc (F := superLines) a b d e)
  have h₃ := cell_lineBraiding X superLines (c.obj a e) (c.obj e t) (c.parity a b d e)
  rw [h₁, h₂, cell_oddAssoc, map_mul, ← left_right_apply, mul_assoc, map_mul, map_mul]
  refine congrArg (_ * ·) (congrArg₂ (· * ·) ?_ ?_)
  · refine (c.left_target a b d e t _).trans ?_
    exact congrArg (fun z => Cells.left _ (Cells.left _ (Cells.right _ z))) h₃
  · exact c.left_target a b d e t _

/-- The element of the last of three associators. -/
theorem cell_third : (((c.oddAssoc (F := superLines) b d e t).tensorLeft (c.obj a b)).whiskerRight
      (c.mul a b t)).cell =
    Cells.right (c.mul a b t) (tensorLeft X.toGrayCat (c.obj a b)
        (Cells.cell (c.assoc b d e t).hom)) *
      Cells.left (((X.toGrayCat.left (c.obj a b)).map _ _).obj
        (eqToHom (X.toGrayCat.tensor_assoc _ _ _) ≫ ((X.toGrayCat.left (c.obj b d)).map _ _).obj
          (c.mul d e t) ≫ c.mul b d t))
            (Cells.cell (linePass X superLines (c.mul a b t) (c.parity b d e t)).hom) := by
  have h₁ := OddHom.cell_whiskerRight ((c.oddAssoc (F := superLines) b d e t).tensorLeft
    (c.obj a b)) (c.mul a b t)
  have h₂ := OddHom.cell_tensorLeft (c.obj a b) (c.oddAssoc (F := superLines) b d e t)
  rw [h₁, h₂, cell_oddAssoc]
  rfl

/-- The side of the pentagon with three associators. -/
theorem cell_targetHom_lineValues : Cells.right (c.square t a e).arrow
      (tensorRight X.toGrayCat (c.obj e t) (Cells.cell (c.assoc a b d e).hom)) *
        Cells.cell (c.targetHom (lineValues X t) a b d e).iso.hom =
    (((c.oddAssoc (F := superLines) a b d e).tensorRight (c.obj e t)).whiskerRight
      (c.mul a e t)).cell *
      Cells.right (lineAt X superLines (c.obj a t) (c.parity a b d e))
        (Cells.left (((X.toGrayCat.right (c.obj e t)).map _ _).obj
          (((X.toGrayCat.left (c.obj a b)).map _ _).obj (c.mul b d e)))
            (Cells.cell (c.assoc a b e t).hom) *
          Cells.right (lineAt X superLines (c.obj a t) (c.parity a b e t))
            (((c.oddAssoc (F := superLines) b d e t).tensorLeft (c.obj a b)).whiskerRight
              (c.mul a b t)).cell) := by
  rw [cell_iso_targetHom, right_line, right_line_line, PathObj.Hom.cell_iso_left,
    right_arrow_tensorLeft, left_crossInv, cell_squareMul_lineValues, cell_squareMul_lineValues,
    right_arrow, right_arrow, crossInv_line, ← cell_third, cell_first, map_mul (Cells.left _),
    left_right_apply, map_mul (Cells.right (lineAt X superLines (c.obj a t) _)), mul_assoc,
    mul_assoc]
  rfl

end EvenCells

end StatementNotions
