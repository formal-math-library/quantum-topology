import Canon.Lemmas.StatementNotions.Supercohomology.OddCrossings
import Canon.Lemmas.StatementNotions.Supercohomology.PowerLaws
import Canon.Lemmas.StatementNotions.Supercohomology.ShiftedCells
import Canon.StatementNotions.SupercohomologySpace

/-!
# Even cells on five vertices

The associators of even cells satisfy, up to a scalar, the pentagon equation on any five vertices.
It compares a composite of three associators with one of two associators and an interchange.  If the
cells are shifted by a cocycle of degree one, then the scalar changes by an explicit fourth root of
unity.

## Main definitions

* `StatementNotions.EvenCells.threeSides`, `StatementNotions.EvenCells.twoSides`: the two composites.

## Main results

* `StatementNotions.EvenCells.threeSides_act`: the equation of shifted cells.
-/

universe u v₁ u₁

open CategoryTheory Bicategory HigherFusion

noncomputable section

namespace StatementNotions

open FurtherProofs RelativeProduct
open FurtherProofs.EmergentFermions (FermionLines sign)
open Supercocycle (twist)
open UniversalMonoid (word word_comp word_eqToHom)

variable {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear ℂ E]
  [MonoidalCategory E] [BraidedCategory E] {Y : CentralCat.{0, u} ℂ ι E} {F : FermionLines E}

namespace OddCells

variable {i j l m : ι} {x y y' z : Y.toGrayCat.hom i j}

/-- The exchange law, for 2-morphisms whose common end has two names. -/
theorem exchange_of_eq (hy : y = y') {f f' : OddArrow Y F x y} {g g' : OddArrow Y F y' z}
    {r s r' s' : ℂ} (η : OddHom f f') (θ : OddHom g g')
    (e : r * s * sign (η.parity * θ.parity) = r' * s') :
    right g.toHom (r • η).word * left f'.toHom (s • θ).word =
      left f.toHom (s' • θ).word * right g'.toHom (r' • η).word := by
  subst hy
  exact exchange η θ e

/-- Whiskering by a composite is whiskering twice, for a common end with two names. -/
theorem right_comp_of_eq {t : Y.toGrayCat.hom i j} (hy : y = y') {f g : OddArrow Y F x y}
    (η : OddHom f g) (p : y' ⟶ z) (q : z ⟶ t) :
    right (p ≫ q) η.word = right q (right p η.word) := by
  subst hy
  exact right_comp p q η

/-- Whiskering on the right does not see identifications before its 1-morphism. -/
theorem right_eqToHom_comp (h : y = y') (q : y' ⟶ z) :
    right (F := F) (eqToHom h ≫ q) = right q := by
  subst h
  rw [eqToHom_refl, Bicategory.Strict.id_comp]

/-- Whiskering on the left commutes with whiskering on the right, for a common end with two
names. -/
theorem left_right_of_eq {t : Y.toGrayCat.hom i j} (hy : y = y') (p : x ⟶ y) (q : z ⟶ t)
    {f g : OddArrow Y F y' z} (η : OddHom f g) :
    left p (right q η.word) = right q (left p η.word) := by
  subst hy
  exact left_right p q η

/-- Tensoring on both sides preserves whiskering on the right. -/
theorem tensorLeft_tensorRight_right (k : Y.toGrayCat.hom l i) (e : Y.toGrayCat.hom j m)
    (q : y ⟶ z) {f g : OddArrow Y F x y} (η : OddHom f g) :
    tensorLeft k (tensorRight e (right q η.word)) =
      right (((Y.toGrayCat.left k).map _ _).obj (((Y.toGrayCat.right e).map _ _).obj q))
        (tensorLeft k (tensorRight e η.word)) := by
  rw [tensorRight_right, tensorRight_word, tensorLeft_right]

/-- Tensoring on both sides preserves whiskering on the left. -/
theorem tensorLeft_tensorRight_left (k : Y.toGrayCat.hom l i) (e : Y.toGrayCat.hom j m)
    (p : x ⟶ y) {f g : OddArrow Y F y z} (η : OddHom f g) :
    tensorLeft k (tensorRight e (left p η.word)) =
      left (((Y.toGrayCat.left k).map _ _).obj (((Y.toGrayCat.right e).map _ _).obj p))
        (tensorLeft k (tensorRight e η.word)) := by
  rw [tensorRight_left, tensorRight_word, tensorLeft_left]

end OddCells

namespace EvenCells

section Sides

variable (x : EvenCells Y F.line) (a b c d e : ι)

/-- The composite of three associators on five vertices. -/
def threeSides : OddCells Y F a e :=
  OddCells.right (x.mul a d e) (OddCells.tensorRight (x.obj d e) (x.oddAssoc a b c d).word) *
    OddCells.left (((Y.toGrayCat.right (x.obj d e)).map _ _).obj
      (((Y.toGrayCat.left (x.obj a b)).map _ _).obj (x.mul b c d))) (x.oddAssoc a b d e).word *
    OddCells.right (x.mul a b e) (OddCells.tensorLeft (x.obj a b) (x.oddAssoc b c d e).word)

/-- The composite of two associators on five vertices, with an interchange between them and a
multiple. -/
def twoSides (r : ℂ) : OddCells Y F a e :=
  OddCells.left (((Y.toGrayCat.right (x.obj d e)).map _ _).obj
      (((Y.toGrayCat.right (x.obj c d)).map _ _).obj (x.mul a b c))) (x.oddAssoc a c d e).word *
    OddCells.right (x.mul a c e) (OddCells.cross F (x.mul a b c) (x.mul c d e)) *
    OddCells.left (((Y.toGrayCat.left (Y.toGrayCat.tensor (x.obj a b) (x.obj b c))).map _ _).obj
      (x.mul c d e)) (r • x.oddAssoc a b c e).word

variable {a b c d e}

/-- An associator and a 2-morphism from the multiplication of the second and third cells may be
exchanged. -/
theorem assoc_mul_right {m : Y.toGrayCat.tensor (Y.toGrayCat.tensor (x.obj b c) (x.obj c d))
      (x.obj d e) ⟶ Y.toGrayCat.tensor (x.obj b d) (x.obj d e)}
    (η : OddHom (X := Y) (F := F) ⟨((Y.toGrayCat.right (x.obj d e)).map _ _).obj (x.mul b c d)⟩ ⟨m⟩)
    {r s : ℂ} (h : s = r * sign (η.parity * x.parity a b d e)) :
    OddCells.left (((Y.toGrayCat.right (x.obj d e)).map _ _).obj
        (((Y.toGrayCat.left (x.obj a b)).map _ _).obj (x.mul b c d))) (x.oddAssoc a b d e).word *
      OddCells.right (x.mul a b e) (OddCells.right (((Y.toGrayCat.left (x.obj a b)).map _ _).obj
        (x.mul b d e)) (OddCells.tensorLeft (x.obj a b) (r • η).word)) =
    OddCells.right (x.mul a d e) (OddCells.right (((Y.toGrayCat.right (x.obj d e)).map _ _).obj
        (x.mul a b d)) (OddCells.tensorLeft (x.obj a b) (s • η).word)) *
      OddCells.left (((Y.toGrayCat.left (x.obj a b)).map _ _).obj m) (x.oddAssoc a b d e).word := by
  have h₁ := OddCells.exchange_of_eq (r := s) (s := 1) (r' := r) (s' := 1)
    (Y.toGrayCat.tensor_assoc (x.obj a b) (x.obj b d) (x.obj d e)).symm (η.tensorLeft (x.obj a b))
    (x.oddAssoc a b d e) (by
      rw [h, mul_one, mul_one, mul_assoc]
      exact (congrArg (r * ·) (EmergentFermions.sign_mul_self _)).trans (mul_one r))
  have h₂ := OddCells.left_of_word (F := F)
    (Y.toGrayCat.tensor_assoc (x.obj a b) (Y.toGrayCat.tensor (x.obj b c) (x.obj c d)) (x.obj d e))
    (Y.toGrayCat.tensor_assoc (x.obj a b) (x.obj b d) (x.obj d e))
    (GrayWords.word_left_right Y.toGrayCat (x.obj a b) (x.obj d e) (x.mul b c d)).symm
  rw [one_smul, OddCells.right_comp_of_eq
    (Y.toGrayCat.tensor_assoc (x.obj a b) (x.obj b d) (x.obj d e)).symm,
    OddCells.right_eqToHom_comp, OddCells.right_comp] at h₁
  rw [h₂, OddCells.tensorLeft_word, OddCells.tensorLeft_word, OddCells.smul_tensorLeft,
    OddCells.smul_tensorLeft]
  exact h₁.symm

/-- A 2-morphism from the multiplication of the first two cells and an associator may be
exchanged. -/
theorem mul_assoc_left {m : Y.toGrayCat.tensor (Y.toGrayCat.tensor (x.obj a b) (x.obj b c))
      (Y.toGrayCat.tensor (x.obj c d) (x.obj d e)) ⟶
        Y.toGrayCat.tensor (x.obj a c) (Y.toGrayCat.tensor (x.obj c d) (x.obj d e))}
    (η : OddHom (X := Y) (F := F) ⟨((Y.toGrayCat.right (Y.toGrayCat.tensor (x.obj c d)
      (x.obj d e))).map _ _).obj (x.mul a b c)⟩ ⟨m⟩)
    {r s : ℂ} (h : s = r * sign (η.parity * x.parity a c d e)) :
    OddCells.right (x.mul a d e) (OddCells.right (((Y.toGrayCat.right (x.obj d e)).map _ _).obj
        (x.mul a c d)) (r • η).word) * OddCells.left m (x.oddAssoc a c d e).word =
      OddCells.left (((Y.toGrayCat.right (x.obj d e)).map _ _).obj
          (((Y.toGrayCat.right (x.obj c d)).map _ _).obj (x.mul a b c))) (x.oddAssoc a c d e).word *
        OddCells.right (x.mul a c e) (OddCells.right (((Y.toGrayCat.left (x.obj a c)).map _ _).obj
          (x.mul c d e)) (s • η).word) := by
  have h₁ := OddCells.exchange_of_eq (r := r) (s := 1) (r' := s) (s' := 1)
    (Y.toGrayCat.tensor_assoc (x.obj a c) (x.obj c d) (x.obj d e)).symm η
    (x.oddAssoc a c d e) (by rw [h, mul_one, mul_one]; rfl)
  have h₂ := OddCells.left_of_word (F := F)
    (Y.toGrayCat.tensor_assoc (Y.toGrayCat.tensor (x.obj a b) (x.obj b c)) (x.obj c d) (x.obj d e))
    (Y.toGrayCat.tensor_assoc (x.obj a c) (x.obj c d) (x.obj d e))
    (GrayWords.word_tensor_right Y.toGrayCat (x.obj c d) (x.obj d e) (x.mul a b c))
  rw [one_smul, OddCells.right_comp_of_eq
    (Y.toGrayCat.tensor_assoc (x.obj a c) (x.obj c d) (x.obj d e)).symm,
    OddCells.right_eqToHom_comp, OddCells.right_comp] at h₁
  rw [h₂]
  exact h₁

end Sides

section Passage

variable {w : ℂ} (P : KappaPassage Y F w) (x : EvenCells Y F.line) (a b c d e : ι)

/-- The change of the degree under a multiplication. -/
def defect : ZMod 2 := twist (fun a b => P.degree (x.obj a b)) a b c

theorem degree_mul : P.degree (Y.toGrayCat.tensor (x.obj a b) (x.obj b c)) + P.degree (x.obj a c) =
    x.defect P a b c := by
  rw [P.degree_tensor, defect, twist]
  ring

theorem bitPhase_ne_zero (hw : w ≠ 0) (r r' : ZMod 2) : bitPhase w r r' ≠ 0 := by
  rw [bitPhase]
  split_ifs
  · exact one_ne_zero
  · exact hw

/-- An associator passes powers of the involution. -/
theorem passPow_assoc (hw : w ≠ 0) (q : ZMod 2) {s t : ℂ}
    (h : t * bitPhase w (q * x.defect P b c d) (x.defect P a b d) =
      s * bitPhase w (q * x.defect P a b c) (x.defect P a c d) *
        sign (q * ((x.defect P a b c + x.defect P a c d) * x.parity a b c d))) :
    OddCells.tensorRight (P.kappaPow q d) (x.oddAssoc a b c d).word *
        (OddCells.right (P.afterPow q (x.mul a b d))
          (s • P.passPow (((Y.toGrayCat.left (x.obj a b)).map _ _).obj (x.mul b c d)) q).word *
        OddCells.left (P.beforePow q (((Y.toGrayCat.left (x.obj a b)).map _ _).obj (x.mul b c d)))
          (P.passPow (x.mul a b d) q).word) =
      OddCells.right (P.afterPow q (x.mul a c d))
          (t • P.passPow (((Y.toGrayCat.right (x.obj c d)).map _ _).obj (x.mul a b c)) q).word *
        OddCells.left (P.beforePow q (((Y.toGrayCat.right (x.obj c d)).map _ _).obj (x.mul a b c)))
          (P.passPow (x.mul a c d) q).word *
        OddCells.tensorLeft (P.kappaPow q a) (x.oddAssoc a b c d).word := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  have hp := bitPhase_ne_zero hw (q * x.defect P b c d) (x.defect P a b d)
  have e₁ : P.degree (Y.toGrayCat.tensor (x.obj a b) (Y.toGrayCat.tensor (x.obj b c) (x.obj c d))) +
      P.degree (Y.toGrayCat.tensor (x.obj a b) (x.obj b d)) = x.defect P b c d := by
    simp only [P.degree_tensor, defect, twist]
    linear_combination P.degree (x.obj a b) * h2
  have e₂ := x.degree_mul P a b d
  have e₃ : P.degree (Y.toGrayCat.tensor (Y.toGrayCat.tensor (x.obj a b) (x.obj b c)) (x.obj c d)) +
      P.degree (x.obj a d) = x.defect P a b c + x.defect P a c d := by
    simp only [P.degree_tensor, defect, twist]
    linear_combination -P.degree (x.obj a c) * h2
  have e₄ : P.degree (Y.toGrayCat.tensor (Y.toGrayCat.tensor (x.obj a b) (x.obj b c)) (x.obj c d)) +
      P.degree (Y.toGrayCat.tensor (x.obj a c) (x.obj c d)) = x.defect P a b c := by
    simp only [P.degree_tensor, defect, twist]
    linear_combination P.degree (x.obj c d) * h2
  have e₅ := x.degree_mul P a c d
  have h₁ := P.smul_passPow_comp q (((Y.toGrayCat.left (x.obj a b)).map _ _).obj (x.mul b c d))
    (x.mul a b d) (r := s / bitPhase w (q * x.defect P b c d) (x.defect P a b d)) (s := s) (t := 1)
    (by rw [e₁, e₂, div_mul_cancel₀ _ hp, mul_one])
  have h₂ := P.smul_passPow_of_word
    (Y.toGrayCat.tensor_assoc (x.obj a b) (x.obj b c) (x.obj c d)).symm
    rfl (f' := eqToHom (Y.toGrayCat.tensor_assoc _ _ _) ≫
      ((Y.toGrayCat.left (x.obj a b)).map _ _).obj (x.mul b c d) ≫ x.mul a b d)
    (f := ((Y.toGrayCat.left (x.obj a b)).map _ _).obj (x.mul b c d) ≫ x.mul a b d)
    (by rw [word_comp, word_comp (eqToHom _), word_eqToHom, one_mul, word_comp]) q
  have h₃ := P.natural_passPow q (x.oddAssoc a b c d)
    (r := s / bitPhase w (q * x.defect P b c d) (x.defect P a b d))
    (s := s / bitPhase w (q * x.defect P b c d) (x.defect P a b d) *
      sign (q * ((x.defect P a b c + x.defect P a c d) * x.parity a b c d))) (by
      rw [e₃]
      rfl)
  have h₄ := P.smul_passPow_comp q (((Y.toGrayCat.right (x.obj c d)).map _ _).obj (x.mul a b c))
    (x.mul a c d) (r := s / bitPhase w (q * x.defect P b c d) (x.defect P a b d) *
      sign (q * ((x.defect P a b c + x.defect P a c d) * x.parity a b c d))) (s := t) (t := 1) (by
      rw [e₄, e₅, mul_one, (eq_div_iff hp).2 h]
      ring)
  rw [one_smul] at h₁ h₄
  rw [← h₁, h₂, ← h₄]
  exact h₃

variable {z : ι → ι → ZMod 2} (hz : ∀ a b c, z b c + z a c + z a b = 0)

theorem obj_act : (x.act P hz).obj a b = Y.toGrayCat.tensor (P.kappaPow (z a b) a) (x.obj a b) :=
  (rfl)

variable {j : ι}

/-- A power of the involution passes a cell. -/
theorem obj_kappaPow (p : ZMod 2) : Y.toGrayCat.tensor (x.obj a b) (P.kappaPow p b) =
    Y.toGrayCat.tensor (P.kappaPow p a) (x.obj a b) := (P.comm_kappaPow p _).symm

/-- A power of the involution passes a cell. -/
theorem obj_kappaPow_tensor (p : ZMod 2) (y : Y.toGrayCat.hom b j) :
    Y.toGrayCat.tensor (x.obj a b) (Y.toGrayCat.tensor (P.kappaPow p b) y) =
      Y.toGrayCat.tensor (P.kappaPow p a) (Y.toGrayCat.tensor (x.obj a b) y) := by
  rw [← Y.toGrayCat.tensor_assoc, obj_kappaPow, Y.toGrayCat.tensor_assoc]

/-- The powers of the involution are multiplied. -/
theorem _root_.StatementNotions.KappaPassage.kappaPow_kappaPow_tensor (p q : ZMod 2)
    (y : Y.toGrayCat.hom a j) :
    Y.toGrayCat.tensor (P.kappaPow p a) (Y.toGrayCat.tensor (P.kappaPow q a) y) =
      Y.toGrayCat.tensor (P.kappaPow (p + q) a) y := by
  rw [← Y.toGrayCat.tensor_assoc, P.kappaPow_add]

attribute [local simp ←] leftWord_word rightWord_word leftWord_tensor OddCells.tensorLeft_tensor

attribute [local simp] word_act_mul word_actMul word_actMid word_comp word_eqToHom obj_act
  leftWord_rightWord rightWord_tensor OddCells.tensorRight_tensor OddCells.tensorLeft_tensorRight
  LinearGrayCat.tensor_assoc obj_kappaPow obj_kappaPow_tensor
  KappaPassage.kappaPow_kappaPow_tensor KappaPassage.kappaPow_add

/-- A multiple of the passage in the associator of the shifted cells. -/
theorem smul_word_actPass (r : ℂ) : (r • x.actPass P hz a b c d).word =
    OddCells.tensorLeft (P.kappaPow (z a c) a)
      (OddCells.tensorRight (x.obj c d) (r • P.passPow (x.mul a b c) (z c d)).word) := by
  rw [OddCells.tensorRight_word, OddCells.tensorLeft_word, OddCells.smul_tensorRight,
    OddCells.smul_tensorLeft]
  exact OddHom.smul_word_rename _ _ _ _ _ r

/-- An associator passes the powers of the involution in the multiplications of the shifted
cells. -/
theorem act_passPow_assoc (hw : w ≠ 0) {s t : ℂ}
    (h : t * bitPhase w (z d e * x.defect P b c d) (x.defect P a b d) =
      s * bitPhase w (z d e * x.defect P a b c) (x.defect P a c d) *
        sign (z d e * ((x.defect P a b c + x.defect P a c d) * x.parity a b c d)))
    {m : Y.toGrayCat.tensor (Y.toGrayCat.tensor ((x.act P hz).obj a b) ((x.act P hz).obj b c))
        (Y.toGrayCat.tensor ((x.act P hz).obj c d) ((x.act P hz).obj d e)) ⟶
      Y.toGrayCat.tensor ((x.act P hz).obj a c)
        (Y.toGrayCat.tensor ((x.act P hz).obj c d) ((x.act P hz).obj d e))}
    (hm : word m = leftWord Y.toGrayCat (P.kappaPow (z a e) a) (rightWord Y.toGrayCat (x.obj d e)
      (rightWord Y.toGrayCat (x.obj c d) (word (x.mul a b c))))) :
    OddCells.tensorRight ((x.act P hz).obj d e)
        (OddCells.tensorLeft (P.kappaPow (z a d) a) (x.oddAssoc a b c d).word) *
      (OddCells.right (((Y.toGrayCat.right ((x.act P hz).obj d e)).map _ _).obj
          ((x.act P hz).mul a b d))
          (OddCells.tensorLeft ((x.act P hz).obj a b) (s • x.actPass P hz b c d e).word) *
        OddCells.left (((Y.toGrayCat.left ((x.act P hz).obj a b)).map _ _).obj
          (x.actMid P hz b c d e)) (x.actPass P hz a b d e).word) =
    OddCells.right (((Y.toGrayCat.right ((x.act P hz).obj d e)).map _ _).obj
        ((x.act P hz).mul a c d)) (OddCells.tensorLeft (P.kappaPow (z a d) a)
          (OddCells.tensorRight (x.obj d e)
            (t • P.passPow (((Y.toGrayCat.right (x.obj c d)).map _ _).obj (x.mul a b c))
              (z d e)).word)) *
      OddCells.left m (x.actPass P hz a c d e).word *
      OddCells.tensorLeft (P.kappaPow (z a e) a)
        (OddCells.tensorRight (x.obj d e) (x.oddAssoc a b c d).word) := by
  have h₁ := congrArg (fun ω => OddCells.tensorLeft (P.kappaPow (z a d) a)
    (OddCells.tensorRight (x.obj d e) ω)) (x.passPow_assoc P a b c d hw (z d e) h)
  simp only [map_mul] at h₁
  rw [OddCells.tensorLeft_tensorRight_right, OddCells.tensorLeft_tensorRight_right,
    OddCells.tensorLeft_tensorRight_left, OddCells.tensorLeft_tensorRight_left] at h₁
  refine Eq.trans ?_ (h₁.trans ?_)
  · refine congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) ?_ ?_)
    · rw [OddCells.tensorLeft_tensorRight, OddCells.tensorLeft_tensorRight]
      exact OddCells.tensorRight_tensor _ _ _
    · rw [P.smul_passPow_left, smul_word_actPass]
      refine (DFunLike.congr_fun (OddCells.right_of_word ?_ ?_ ?_) _).trans (congrArg _ ?_) <;>
        simp [add_of_cocycle hz]
    · rw [word_actPass]
      refine DFunLike.congr_fun (OddCells.left_of_word ?_ ?_ ?_) _ <;> simp [add_of_cocycle hz]
  · refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
    · refine DFunLike.congr_fun (OddCells.right_of_word ?_ ?_ ?_) _ <;> simp [add_of_cocycle hz]
    · rw [word_actPass]
      refine DFunLike.congr_fun (OddCells.left_of_word ?_ ?_ ?_) _
      · simp [add_of_cocycle hz]
      · simp [add_of_cocycle hz]
      · rw [hm]
        simp [add_of_cocycle hz]
    · simp [add_of_cocycle hz]

/-- Three associators, tensored with a power of the involution. -/
theorem tensorLeft_threeSides :
    OddCells.tensorLeft (P.kappaPow (z a e) a) (x.threeSides a b c d e) =
      OddCells.right ((x.act P hz).mul a d e) (OddCells.tensorLeft (P.kappaPow (z a e) a)
          (OddCells.tensorRight (x.obj d e) (x.oddAssoc a b c d).word)) *
        OddCells.left (((Y.toGrayCat.left ((x.act P hz).obj a b)).map _ _).obj
          (x.actMid P hz b c d e))
            (OddCells.tensorLeft (P.kappaPow (z a e) a) (x.oddAssoc a b d e).word) *
        OddCells.right ((x.act P hz).mul a b e) (OddCells.tensorLeft ((x.act P hz).obj a b)
          (OddCells.tensorLeft (P.kappaPow (z b e) b) (x.oddAssoc b c d e).word)) := by
  rw [threeSides, map_mul, map_mul, OddCells.tensorRight_word, OddCells.tensorLeft_right,
    OddCells.tensorLeft_left, OddCells.tensorLeft_word (x.obj a b), OddCells.tensorLeft_right]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · refine DFunLike.congr_fun (OddCells.right_of_word ?_ ?_ ?_) _ <;> simp [add_of_cocycle hz]
  · refine DFunLike.congr_fun (OddCells.left_of_word ?_ ?_ ?_) _ <;> simp [add_of_cocycle hz]
  · rw [← OddCells.tensorLeft_word]
    refine (DFunLike.congr_fun (OddCells.right_of_word ?_ ?_ ?_) _).trans (congrArg _ ?_) <;>
      simp [add_of_cocycle hz]

/-- Two associators, tensored with a power of the involution. -/
theorem tensorLeft_twoSides (r : ℂ)
    {m : Y.toGrayCat.tensor (Y.toGrayCat.tensor ((x.act P hz).obj a b) ((x.act P hz).obj b c))
        (Y.toGrayCat.tensor ((x.act P hz).obj c d) ((x.act P hz).obj d e)) ⟶
      Y.toGrayCat.tensor ((x.act P hz).obj a c)
        (Y.toGrayCat.tensor ((x.act P hz).obj c d) ((x.act P hz).obj d e))}
    (hm : word m = leftWord Y.toGrayCat (P.kappaPow (z a e) a) (rightWord Y.toGrayCat (x.obj d e)
      (rightWord Y.toGrayCat (x.obj c d) (word (x.mul a b c))))) :
    OddCells.tensorLeft (P.kappaPow (z a e) a) (x.twoSides a b c d e r) =
      OddCells.left m (OddCells.tensorLeft (P.kappaPow (z a e) a) (x.oddAssoc a c d e).word) *
        OddCells.right ((x.act P hz).mul a c e) (OddCells.tensorLeft (P.kappaPow (z a e) a)
          (OddCells.cross F (x.mul a b c) (x.mul c d e))) *
        OddCells.left (((Y.toGrayCat.left (Y.toGrayCat.tensor ((x.act P hz).obj a b)
          ((x.act P hz).obj b c))).map _ _).obj ((x.act P hz).mul c d e))
          (OddCells.tensorLeft (P.kappaPow (z a e) a) (r • x.oddAssoc a b c e).word) := by
  rw [twoSides, map_mul, map_mul, OddCells.tensorLeft_left, OddCells.cross,
    OddCells.tensorLeft_right, OddCells.tensorLeft_left]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · refine DFunLike.congr_fun (OddCells.left_of_word ?_ ?_ ?_) _
    · simp [add_of_cocycle hz]
    · simp [add_of_cocycle hz]
    · rw [hm]
      simp
  · refine DFunLike.congr_fun (OddCells.right_of_word ?_ ?_ ?_) _ <;> simp [add_of_cocycle hz]
  · refine DFunLike.congr_fun (OddCells.left_of_word ?_ ?_ ?_) _ <;> simp [add_of_cocycle hz]

/-- The passage past the multiplication of the first two cells, before the last two. -/
theorem exists_pass_mul :
    ∃ (m : Y.toGrayCat.tensor
        (Y.toGrayCat.tensor ((x.act P hz).obj a b) ((x.act P hz).obj b c))
        (Y.toGrayCat.tensor ((x.act P hz).obj c d) ((x.act P hz).obj d e)) ⟶
          Y.toGrayCat.tensor ((x.act P hz).obj a c)
            (Y.toGrayCat.tensor ((x.act P hz).obj c d) ((x.act P hz).obj d e)))
      (ϑ : OddHom (X := Y) (F := F) ⟨((Y.toGrayCat.right (Y.toGrayCat.tensor
        ((x.act P hz).obj c d) ((x.act P hz).obj d e))).map _ _).obj ((x.act P hz).mul a b c)⟩ ⟨m⟩),
      word m = leftWord Y.toGrayCat (P.kappaPow (z a e) a) (rightWord Y.toGrayCat (x.obj d e)
        (rightWord Y.toGrayCat (x.obj c d) (word (x.mul a b c)))) ∧
      ϑ.parity = z c e * x.defect P a b c ∧
      ∀ r : ℂ, (r • ϑ).word = OddCells.tensorLeft (P.kappaPow (z a c) a)
        (OddCells.tensorRight (x.obj d e) (OddCells.tensorRight (x.obj c d)
          (r • P.passPow (x.mul a b c) (z c e)).word)) := by
  have h₁ : Y.toGrayCat.tensor (Y.toGrayCat.tensor ((x.act P hz).obj a b) ((x.act P hz).obj b c))
      (Y.toGrayCat.tensor ((x.act P hz).obj c d) ((x.act P hz).obj d e)) =
        Y.toGrayCat.tensor (P.kappaPow (z a e) a) (Y.toGrayCat.tensor (Y.toGrayCat.tensor
          (Y.toGrayCat.tensor (x.obj a b) (x.obj b c)) (x.obj c d)) (x.obj d e)) := by
    simp [add_of_cocycle hz]
  have h₂ : Y.toGrayCat.tensor ((x.act P hz).obj a c)
      (Y.toGrayCat.tensor ((x.act P hz).obj c d) ((x.act P hz).obj d e)) =
        Y.toGrayCat.tensor (P.kappaPow (z a e) a) (Y.toGrayCat.tensor (Y.toGrayCat.tensor
          (x.obj a c) (x.obj c d)) (x.obj d e)) := by
    simp [add_of_cocycle hz]
  refine ⟨eqToHom h₁ ≫ ((Y.toGrayCat.left (P.kappaPow (z a e) a)).map _ _).obj
    (((Y.toGrayCat.right (x.obj d e)).map _ _).obj (((Y.toGrayCat.right (x.obj c d)).map _ _).obj
      (x.mul a b c))) ≫ eqToHom h₂.symm,
    ((((P.passPow (x.mul a b c) (z c e)).tensorRight (x.obj c d)).tensorRight
      (x.obj d e)).tensorLeft (P.kappaPow (z a c) a)).rename ?_ ?_ ?_ ?_, ?_, ?_, fun r => ?_⟩
  · simp [add_of_cocycle hz]
  · simp [add_of_cocycle hz]
  · simp [add_of_cocycle hz]
  · simp [add_of_cocycle hz]
  · simp
  · exact (P.parity_passPow _ _).trans (congrArg _ (x.degree_mul P a b c))
  · rw [OddHom.smul_word_rename, OddCells.tensorRight_word, OddCells.tensorRight_word,
      OddCells.tensorLeft_word, OddCells.smul_tensorRight, OddCells.smul_tensorRight,
      OddCells.smul_tensorLeft]

/-- The passages of two cells past the multiplication of the first two cells. -/
theorem pass_mul_pass {t t' : ℂ}
    (h : t' = t * sign (z d e * (x.defect P a b c * P.degree (x.obj c d)))) :
    OddCells.tensorRight ((x.act P hz).obj d e) (x.actPass P hz a b c d).word *
      OddCells.tensorLeft (P.kappaPow (z a d) a) (OddCells.tensorRight (x.obj d e)
        (t • P.passPow (((Y.toGrayCat.right (x.obj c d)).map _ _).obj (x.mul a b c))
          (z d e)).word) =
      OddCells.tensorLeft (P.kappaPow (z a c) a)
        (OddCells.tensorRight (x.obj d e) (OddCells.tensorRight (x.obj c d)
          (t' • P.passPow (x.mul a b c) (z c e)).word)) := by
  have h₁ := P.smul_passPow_add (z c d) (z d e) (x.mul a b c) 1 t'
  rw [one_smul, one_mul, add_of_cocycle hz] at h₁
  have h₂ (ω : OddCells Y F a c) : OddCells.tensorRight (P.kappaPow (z d e) d)
      (OddCells.tensorRight (x.obj c d) ω) =
        OddCells.tensorRight (x.obj c d) (OddCells.tensorRight (P.kappaPow (z d e) c) ω) := by
    rw [← OddCells.tensorRight_tensor, ← OddCells.tensorRight_tensor, obj_kappaPow]
  rw [P.smul_passPow_right (z d e) (x.mul a b c) (x.obj c d) (s := t')
    (by rw [h, degree_mul]), ← h₁, word_actPass]
  simp only [map_mul]
  refine congrArg₂ (· * ·) ?_ ?_
  · simp [h₂]
  · simp [add_of_cocycle hz]

/-- The interchange of the shifted multiplications. -/
theorem pass_cross (t : ℂ) :
    OddCells.right (((Y.toGrayCat.left ((x.act P hz).obj a c)).map _ _).obj
        ((x.act P hz).mul c d e)) (OddCells.tensorLeft (P.kappaPow (z a c) a)
          (OddCells.tensorRight (x.obj d e) (OddCells.tensorRight (x.obj c d)
            (t • P.passPow (x.mul a b c) (z c e)).word))) *
      OddCells.tensorLeft (P.kappaPow (z a e) a) (OddCells.cross F (x.mul a b c) (x.mul c d e)) =
    OddCells.cross F ((x.act P hz).mul a b c) ((x.act P hz).mul c d e) *
      OddCells.left (((Y.toGrayCat.left (Y.toGrayCat.tensor ((x.act P hz).obj a b)
        ((x.act P hz).obj b c))).map _ _).obj ((x.act P hz).mul c d e))
          (t • x.actPass P hz a b c e).word := by
  have h₁ := congrArg (OddCells.tensorLeft (P.kappaPow (z a c) a))
    (OddCells.cross_natural_left (t • P.passPow (x.mul a b c) (z c e)) (x.mul c d e))
  rw [map_mul, map_mul, OddCells.tensorRight_word, OddCells.tensorLeft_right,
    OddCells.tensorRight_word, OddCells.tensorLeft_left, OddCells.tensorLeft_cross,
    OddCells.tensorLeft_cross] at h₁
  refine Eq.trans ?_ (h₁.trans ?_)
  · refine congrArg₂ (· * ·) ?_ ?_
    · rw [← OddCells.tensorRight_word]
      refine (DFunLike.congr_fun (OddCells.right_of_word ?_ ?_ ?_) _).trans (congrArg _ ?_) <;>
        simp [add_of_cocycle hz]
    · rw [OddCells.tensorLeft_cross]
      refine OddCells.cross_of_word ?_ ?_ rfl rfl ?_ rfl <;> simp [add_of_cocycle hz]
  · refine congrArg₂ (· * ·) ?_ ?_
    · refine (OddCells.cross_of_word ?_ ?_ rfl rfl ?_ rfl).trans
        ((OddCells.cross_middle (P.kappaPow (z c e) c) ((x.act P hz).mul a b c)
          (x.mul c d e)).trans (OddCells.cross_of_word rfl rfl ?_ ?_ rfl ?_)) <;>
            simp [add_of_cocycle hz]
    · rw [← OddCells.tensorRight_word, smul_word_actPass]
      refine DFunLike.congr_fun (OddCells.left_of_word ?_ ?_ ?_) _ <;> simp [add_of_cocycle hz]

/-- A multiple of the associator of the shifted cells. -/
theorem smul_word_oddAssoc_act (r s : ℂ) : ((r * s) • (x.act P hz).oddAssoc a b c d).word =
    OddCells.right ((x.act P hz).mul a c d) (r • x.actPass P hz a b c d).word *
      OddCells.tensorLeft (P.kappaPow (z a d) a) (s • x.oddAssoc a b c d).word := by
  have h₁ : OddCells.right ((x.act P hz).mul a c d) (r • x.actPass P hz a b c d).word =
      (r • (x.actPass P hz a b c d).whiskerRight (x.actMul P hz a c d)).word :=
    (OddCells.right_word _ _).trans (congrArg OddHom.word (OddCells.smul_whiskerRight r _ _))
  have h₂ : OddCells.right ((x.act P hz).mul a c d) (x.actPass P hz a b c d).word =
      ((x.actPass P hz a b c d).whiskerRight (x.actMul P hz a c d)).word := OddCells.right_word _ _
  have h₃ := x.word_oddAssoc_act P hz a b c d
  rw [h₂, OddCells.tensorLeft_word] at h₃
  rw [h₁, OddCells.tensorLeft_word, OddCells.smul_tensorLeft]
  refine (OddHom.smul_word_mul_smul_word ?_ ?_ ?_ ?_ ?_ ?_ ?_ h₃.symm r s).symm <;>
    simp [add_of_cocycle hz]

/-- Eleven moves in a monoid. -/
private theorem eleven_moves {M : Type*} [Monoid M]
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ n₁ n₂ n₃ n₄ n₅ n₆ n₂' n₅' X₂' m₁ m₂ k₁ k₂ k₃ t₁ t₂ t₃ y : M}
    (e₁ : X₁ = n₁ * n₂) (e₂ : X₃ = n₅ * n₆) (e₃ : X₂ * n₅ = n₅' * X₂') (e₄ : X₂' = n₃ * n₄)
    (e₅ : n₂ * (n₅' * n₃) = m₁ * m₂ * n₂') (e₆ : n₁ * m₁ = t₁)
    (e₇ : n₂' * n₄ * n₆ = k₁ * k₂ * k₃) (e₈ : m₂ * k₁ = y) (e₉ : t₁ * y = Y₁ * t₂)
    (e₁₀ : t₂ * k₂ = Y₂ * t₃) (e₁₁ : t₃ * k₃ = Y₃) : X₁ * X₂ * X₃ = Y₁ * Y₂ * Y₃ :=
  calc
    _ = n₁ * n₂ * (X₂ * n₅) * n₆ := by rw [e₁, e₂]; simp only [mul_assoc]
    _ = n₁ * (n₂ * (n₅' * n₃)) * n₄ * n₆ := by rw [e₃, e₄]; simp only [mul_assoc]
    _ = n₁ * m₁ * m₂ * (n₂' * n₄ * n₆) := by rw [e₅]; simp only [mul_assoc]
    _ = t₁ * (m₂ * k₁) * k₂ * k₃ := by rw [e₆, e₇]; simp only [mul_assoc]
    _ = Y₁ * (t₂ * k₂) * k₃ := by rw [e₈, e₉]; simp only [mul_assoc]
    _ = _ := by rw [e₁₀, ← e₁₁]; simp only [mul_assoc]

/-- **The five-vertex equation of the shifted cells.** -/
theorem threeSides_act (hw : w ≠ 0) {r t : ℂ}
    (h : t * bitPhase w (z d e * x.defect P b c d) (x.defect P a b d) =
      bitPhase w (z d e * x.defect P a b c) (x.defect P a c d) *
        sign (z d e * x.defect P b c d * (z d e * x.defect P a b d + x.parity a b d e) +
          z d e * ((x.defect P a b c + x.defect P a c d) * x.parity a b c d) +
          z d e * (x.defect P a b c * P.degree (x.obj c d)) +
          z c e * x.defect P a b c * (z d e * x.defect P a c d + x.parity a c d e)))
    (hx : x.threeSides a b c d e = x.twoSides a b c d e r) :
    (x.act P hz).threeSides a b c d e = (x.act P hz).twoSides a b c d e (t * r) := by
  obtain ⟨m, ϑ, hm, hϑ, hr⟩ := x.exists_pass_mul P a b c d e hz
  have hp := bitPhase_ne_zero hw (z d e * x.defect P b c d) (x.defect P a b d)
  have hs : sign (z d e * x.defect P b c d * (z d e * x.defect P a b d + x.parity a b d e)) =
      1 * sign ((x.actPass P hz b c d e).parity * (x.act P hz).parity a b d e) := by
    rw [one_mul, parity_act, degree_mul]
    exact congrArg sign (congrArg (· * _)
      ((P.parity_passPow _ _).trans (congrArg _ (x.degree_mul P b c d)))).symm
  obtain ⟨s, hs'⟩ : ∃ s, s * bitPhase w (z d e * x.defect P b c d) (x.defect P a b d) =
      sign (z d e * x.defect P b c d * (z d e * x.defect P a b d + x.parity a b d e)) *
        bitPhase w (z d e * x.defect P a b c) (x.defect P a c d) *
          sign (z d e * ((x.defect P a b c + x.defect P a c d) * x.parity a b c d)) :=
    ⟨_, div_mul_cancel₀ _ hp⟩
  have ht : t = s * sign (z d e * (x.defect P a b c * P.degree (x.obj c d))) *
      sign (ϑ.parity * (x.act P hz).parity a c d e) := by
    refine mul_right_cancel₀ hp ?_
    rw [h, hϑ, parity_act, degree_mul, EmergentFermions.sign_add, EmergentFermions.sign_add,
      EmergentFermions.sign_add]
    linear_combination -sign (z d e * (x.defect P a b c * P.degree (x.obj c d))) *
      sign (z c e * x.defect P a b c * (z d e * x.defect P a c d + x.parity a c d e)) * hs'
  have e₃ := (x.act P hz).assoc_mul_right (x.actPass P hz b c d e) hs
  have e₅ := x.act_passPow_assoc P a b c d e hz hw hs' hm
  have e₆ := x.pass_mul_pass P a b c d e hz (t := s) rfl
  have e₉ := (x.act P hz).mul_assoc_left ϑ ht
  have e₁₀ := x.pass_cross P a b c d e hz t
  have e₁₁ := x.smul_word_oddAssoc_act P a b c e hz t r
  have e₇ := (x.tensorLeft_threeSides P a b c d e hz).symm.trans
    ((congrArg (OddCells.tensorLeft (P.kappaPow (z a e) a)) hx).trans
      (x.tensorLeft_twoSides P a b c d e hz r hm))
  rw [← hr] at e₁₀
  have e₅' := congrArg (OddCells.right ((x.act P hz).mul a d e)) e₅
  have e₆' := congrArg (fun ω => OddCells.right ((x.act P hz).mul a d e)
    (OddCells.right (((Y.toGrayCat.right ((x.act P hz).obj d e)).map _ _).obj
      ((x.act P hz).mul a c d)) ω)) (e₆.trans (hr _).symm)
  have e₁₀' := congrArg (OddCells.right ((x.act P hz).mul a c e)) e₁₀
  simp only [map_mul] at e₅' e₆' e₁₀'
  refine eleven_moves ?_ ?_ e₃ ?_ e₅' e₆' e₇ ?_ e₉ e₁₀' ?_
  · rw [word_oddAssoc_act, map_mul, map_mul]
    exact congrArg (OddCells.right _ · * _) (OddCells.tensorRight_right _ _ _)
  · rw [word_oddAssoc_act, map_mul, map_mul]
    refine congrArg (OddCells.right _ · * _) ((OddCells.tensorLeft_right _ _ _).trans ?_)
    exact congrArg (fun η : OddHom _ _ => OddCells.right _ (OddCells.tensorLeft _ η.word))
      (one_smul ℂ (x.actPass P hz b c d e)).symm
  · rw [word_oddAssoc_act, map_mul]
    exact congrArg (· * _) (OddCells.left_right_of_eq (Y.toGrayCat.tensor_assoc _ _ _).symm _ _ _)
  · rw [word_oddAssoc_act, map_mul]
    exact congrArg (· * _)
      (OddCells.left_right_of_eq (Y.toGrayCat.tensor_assoc _ _ _).symm _ _ _).symm
  · rw [smul_word_oddAssoc_act, map_mul]
    exact congrArg (· * _) (OddCells.left_right_of_eq rfl _ _ _).symm

end Passage

end EvenCells

end StatementNotions
