import Canon.Lemmas.StatementNotions.Supercohomology.EvenCellParity
import Canon.Lemmas.StatementNotions.Supercohomology.OddMaps
import Canon.Lemmas.StatementNotions.Supercohomology.PowerLaws
import Canon.Lemmas.StatementNotions.Supercohomology.ShiftedCells

/-!
# Images of shifted even cells

Morphisms that respect passages up to signs commute with the shifts of even cells, up to signs of
the associators.

## Main results

* `StatementNotions.EvenCells.map_act`: this statement.
-/

universe u v₁ u₁

open CategoryTheory Bicategory HigherFusion

noncomputable section

namespace StatementNotions

open FurtherProofs Cells RelativeProduct GrayWords KappaPassage
open FurtherProofs.EmergentFermions (FermionLines sign)
open FurtherProofs.MultifusionClassification (word_fn_left word_fn_right left_fn_left)
open UniversalMonoid (word word_comp word_eqToHom)

variable {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear ℂ E]
  [MonoidalCategory E] [BraidedCategory E] {X Y : CentralCat.{0, u} ℂ ι E} {F : FermionLines E}

theorem EvenCells.word_oddAssoc_map (c : EvenCells X F.line) (Φ : X ⟶ Y) (a b d e : ι) :
    ((c.map Φ).oddAssoc a b d e).word = OddCells.map Φ (c.oddAssoc a b d e).word := by
  rw [OddCells.map_word]
  refine OddHom.word_eq ?_ rfl ?_ ?_ rfl ?_
  · change Y.toGrayCat.tensor (Y.toGrayCat.tensor (Φ.functor.obj _ _ _) (Φ.functor.obj _ _ _))
      (Φ.functor.obj _ _ _) = _
    rw [Φ.functor.obj_tensor, Φ.functor.obj_tensor]
  · simp only [LinearTwoFun.map_comp, word_comp, word_fn_right, word_map_mul,
      ← rightWord_word]
    rfl
  · simp only [LinearTwoFun.map_comp, word_comp, word_fn_left, word_map_mul,
      ← leftWord_word, word_eqToHom, obj_eqToHom]
    rfl
  · have h : left (OddArrow.image (F := F) Φ ⟨eqToHom (X.toGrayCat.tensor_assoc _ _ _) ≫
        ((X.toGrayCat.left (c.obj a b)).map _ _).obj (c.mul b d e) ≫ c.mul a b e⟩).toHom =
        (left (((Y.toGrayCat.left (Φ.functor.obj a b (c.obj a b))).map _ _).obj
          (((Φ.functor.fn b e).map _ _).obj (c.mul b d e)))).comp
            (left (((Φ.functor.fn a e).map _ _).obj (c.mul a b e))) := by
      rw [← left_fn_left, ← left_comp, ← LinearTwoFun.map_comp]
      refine (congrArg left (LinearTwoFun.map_comp _ _ _)).trans ?_
      rw [obj_eqToHom, left_eqToHom_comp]
    rw [cell_oddAssoc, cell_map_assoc, OddHom.cell_map, cell_oddAssoc, cell_lineMap, h,
      lineCell_map]
    rfl

namespace OddHom

variable {i j : ι} {x y : X.toGrayCat.hom i j} {f g : OddArrow X F x y}

/-- The image of a 2-morphism, multiplied by a scalar. -/
theorem cell_smul_map (Φ : X ⟶ Y) (η : OddHom f g) (r : ℂ) : (r • η.map Φ).cell =
    mapFun (Φ.functor.fn i j) η.cell *
      Cells.left (g.image Φ).toHom (Cells.cell (r • (lineMap Φ F y η.parity).hom)) := by
  have h : r • η.map Φ = ⟨η.parity, ((Φ.functor.fn i j).map x y).map η.arrow ≫
      eqToHom ((Φ.functor.fn i j).map_comp _ _) ≫ _ ◁ (r • (lineMap Φ F y η.parity).hom)⟩ := by
    refine congrArg (OddHom.mk _) ?_
    rw [LocallyLinear.whiskerLeft_smul, Linear.comp_smul, Linear.comp_smul]
    rfl
  rw [h, cell, Cells.cell_comp, Cells.cell_comp, cell_eqToHom, one_mul, left_cell]
  rfl

end OddHom

namespace KappaPassage.IsMap

variable {w : ℂ} {P : KappaPassage X F w} {Q : KappaPassage Y F w} {q : ι → ZMod 2} {Φ : X ⟶ Y}
  (h : IsMap q P Q Φ) {i j : ι}

include h

theorem kappaPow (p : ZMod 2) (i : ι) : Φ.functor.obj i i (P.kappaPow p i) = Q.kappaPow p i := by
  obtain rfl | rfl := eq_zero_or_eq_one p
  · rw [kappaPow_zero, kappaPow_zero, Φ.functor.obj_unit]
  · rw [kappaPow_one, kappaPow_one, h.kappa]

variable {x y : X.toGrayCat.hom i j} (f : x ⟶ y)

theorem word_passHom : OddCells.map Φ (P.passHom f).word =
    (sign ((P.degree x + P.degree y) * q j) •
      Q.passHom (((Φ.functor.fn i j).map x y).obj f)).word := by
  let σ := sign ((P.degree x + P.degree y) * q j)
  have hk := Involutions.obj_tensor_kappa (i := i) (j := j) h.kappa
  have e : (Q.passHom (((Φ.functor.fn i j).map x y).obj f)).word = (σ • (P.passHom f).map Φ).word :=
    OddHom.word_eq (hk x).symm (hk y).symm (Involutions.word_map_after h.kappa f).symm
      (Involutions.word_map_before h.kappa f).symm (h.degree_add x y)
        (Eq.trans (h.pass f) (OddHom.cell_smul_map Φ (P.passHom f) σ).symm)
  refine Eq.trans ?_ (OddHom.smul_word_congr (hk x).symm (hk y).symm
    (Involutions.word_map_after h.kappa f).symm (Involutions.word_map_before h.kappa f).symm σ
      e).symm
  rw [smul_smul, ← EmergentFermions.sign_add, CharTwo.add_self_eq_zero, EmergentFermions.sign_zero,
    one_smul, OddCells.map_word]

theorem word_passPow (p : ZMod 2) : OddCells.map Φ (P.passPow f p).word =
    (sign (p * (P.degree x + P.degree y) * q j) •
      Q.passPow (((Φ.functor.fn i j).map x y).obj f) p).word := by
  obtain rfl | rfl := eq_zero_or_eq_one p
  · rw [word_passPow_zero, map_one, zero_mul, zero_mul, EmergentFermions.sign_zero, one_smul,
      word_passPow_zero]
  · rw [word_passPow_one, one_mul, h.word_passHom]
    refine OddHom.smul_word_congr ?_ ?_ ?_ ?_ _ (Q.word_passPow_one _).symm
    · rw [kappaPow_one]
    · rw [kappaPow_one]
    · simp only [word_comp, word_eqToHom, one_mul, mul_one, ← rightWord_word, kappaPow_one]
    · rw [kappaPow_one]

end KappaPassage.IsMap

namespace EvenCells

variable {w : ℂ} {P : KappaPassage X F w} {Q : KappaPassage Y F w} {q : ι → ZMod 2} {Φ : X ⟶ Y}
  {z : ι → ι → ZMod 2} (hz : ∀ a b c, z b c + z a c + z a b = 0)

theorem word_oddAssoc_scale (c : EvenCells X F.line) (r : ι → ι → ι → ι → ℂˣ) (a b d e : ι) :
    ((c.scale r).oddAssoc a b d e).word = ((r a b d e : ℂ) • c.oddAssoc a b d e).word :=
  congrArg (fun η => (OddHom.mk _ η).word) (Linear.smul_comp _ _ _ _ _ _)

/-- Multiples of the associators of shifted cells. -/
theorem word_smul_oddAssoc_act (c : EvenCells X F.line) (a b d e : ι) (r : ℂ) :
    (r • (c.act P hz).oddAssoc a b d e).word =
      OddCells.right ((c.act P hz).mul a d e) (OddCells.tensorLeft (P.kappaPow (z a d) a)
        (OddCells.tensorRight (c.obj d e) (r • P.passPow (c.mul a b d) (z d e)).word)) *
        OddCells.tensorLeft (P.kappaPow (z a e) a) (c.oddAssoc a b d e).word := by
  have h : (r • c.actPass P hz a b d e).word = OddCells.tensorLeft (P.kappaPow (z a d) a)
      (OddCells.tensorRight (c.obj d e) (r • P.passPow (c.mul a b d) (z d e)).word) := by
    rw [OddCells.tensorRight_word, OddCells.tensorLeft_word, OddCells.smul_tensorRight,
      OddCells.smul_tensorLeft]
    exact OddHom.smul_word_rename _ _ _ _ _ _
  have h' : (r • c.actAssoc P hz a b d e).word =
      OddCells.right (c.actMul P hz a d e) (r • c.actPass P hz a b d e).word *
        OddCells.tensorLeft (P.kappaPow (z a e) a) (c.oddAssoc a b d e).word := by
    rw [actAssoc, ← OddHom.smul_comp, ← OddCells.smul_whiskerRight, OddHom.word_comp,
      OddHom.word_rename, OddCells.right_word, OddCells.tensorLeft_word]
  rw [← h]
  exact (congrArg (fun η => (r • η).word) (c.oddAssoc_act P hz a b d e)).trans h'

/-- The image of shifted cells is the shift of the image, up to signs of the associators. -/
theorem map_act (h : IsMap q P Q Φ) (c : EvenCells X F.line) : (c.act P hz).map Φ =
    ((c.map Φ).act Q hz).scale fun a b d e => (-1) ^ (z d e * (P.degree
      (X.toGrayCat.tensor (c.obj a b) (c.obj b d)) + P.degree (c.obj a d)) * q d).val := by
  have ho a b : ((c.act P hz).map Φ).obj a b = ((c.map Φ).act Q hz).obj a b :=
    (Φ.functor.obj_tensor _ _).trans (congrArg (Y.toGrayCat.tensor · _) (h.kappaPow _ _))
  have hm a b d :
      word (((c.act P hz).map Φ).mul a b d) = word (((c.map Φ).act Q hz).mul a b d) := by
    rw [word_map_mul, word_act_mul, word_map_mul, leftWord_word, ← h.kappaPow, ← word_fn_left,
      ← mapWord_word, ← mapWord_word, ← leftWord_word, word_act_mul]
  refine ext_word ho hm fun a b d e => ?_
  have h₁ : OddCells.map Φ (OddCells.right ((c.act P hz).mul a d e) (c.actPass P hz a b d e).word) =
      OddCells.right (((c.map Φ).act Q hz).mul a d e)
        (OddCells.map Φ (c.actPass P hz a b d e).word) := by
    refine (OddCells.map_right Φ ((c.act P hz).mul a d e) (c.actPass P hz a b d e)).trans
      (DFunLike.congr_fun (OddCells.right_of_word ?_ (ho a e) ?_) _)
    · exact (Φ.functor.obj_tensor _ _).trans (congrArg₂ _ (ho a d) (ho d e))
    · exact (word_map_mul _ _ _ _ _).symm.trans (hm a d e)
  rw [word_oddAssoc_map, word_oddAssoc_scale, word_smul_oddAssoc_act, word_oddAssoc_act, map_mul,
    h₁, OddCells.map_tensorLeft, h.kappaPow, word_actPass, OddCells.map_tensorLeft,
    OddCells.map_tensorRight, h.word_passPow, h.kappaPow, word_oddAssoc_map, coe_neg_one_pow,
    Q.smul_passPow_of_word (Φ.functor.obj_tensor _ _) rfl (c.word_map_mul Φ a b d).symm]
  rfl

end EvenCells

end StatementNotions
