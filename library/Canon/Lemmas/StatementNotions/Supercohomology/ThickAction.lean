import Canon.Lemmas.StatementNotions.Supercohomology.ShiftedMaps
import Canon.Lemmas.StatementNotions.Supercohomology.ShiftedRestrictions
import Canon.Lemmas.StatementNotions.Supercohomology.ThickCells
import Canon.Lemmas.StatementNotions.Supercohomology.Torsors

/-!
# The action of cocycles on thick cells

Cocycles of degree one with values in `ℤ/2` act on the thick cells of contexts with a passage: they
shift the even cells by powers of the endomorphisms of order two.

## Main definitions

* `StatementNotions.thickAction`: this action.
-/

universe u v₁ u₁

open CategoryTheory Opposite HigherFusion

noncomputable section

namespace StatementNotions

open FurtherProofs KappaPassage
open FurtherProofs.EmergentFermions (FermionLines)

theorem KappaPassage.degree_kappaPow {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
    [Linear ℂ E] [MonoidalCategory E] [BraidedCategory E] {X : CentralCat.{0, u} ℂ ι E}
    {F : FermionLines E} {w : ℂ} (P : KappaPassage X F w) (p : ZMod 2) (i : ι) :
    P.degree (P.kappaPow p i) = p := by
  obtain rfl | rfl := eq_zero_or_eq_one p
  · rw [kappaPow_zero, degree_unit]
  · rw [kappaPow_one, degree_kappa]

namespace EvenCells

variable {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear ℂ E]
  [MonoidalCategory E] [BraidedCategory E] {X Y : CentralCat.{0, u} ℂ ι E} {F : FermionLines E}
  {w : ℂ} {P : KappaPassage X F w} {Q : KappaPassage Y F w} {q : ι → ZMod 2} {Φ : X ⟶ Y}
  {z : ι → ι → ZMod 2} (hz : ∀ a b c, z b c + z a c + z a b = 0) (c : EvenCells X F.line)

/-- Shifts do not change multiples of the associators. -/
theorem scale_act (r : ι → ι → ι → ι → ℂˣ) : (c.scale r).act P hz = (c.act P hz).scale r := by
  refine ext_word (fun _ _ => rfl) (fun _ _ _ => rfl) fun a b d e => ?_
  have h : (((r a b d e : ℂ)) • c.actAssoc P hz a b d e).word =
      OddCells.right (c.actMul P hz a d e) (c.actPass P hz a b d e).word *
        OddCells.tensorLeft (P.kappaPow (z a e) a) ((r a b d e : ℂ) • c.oddAssoc a b d e).word := by
    rw [actAssoc, ← OddHom.comp_smul, OddHom.word_comp, OddHom.smul_word_rename,
      ← OddCells.smul_tensorLeft, OddCells.right_word, OddCells.tensorLeft_word]
  have h' : (((c.scale r).act P hz).oddAssoc a b d e).word =
      OddCells.right (c.actMul P hz a d e) (c.actPass P hz a b d e).word *
        OddCells.tensorLeft (P.kappaPow (z a e) a) ((c.scale r).oddAssoc a b d e).word :=
    (c.scale r).word_oddAssoc_act P hz a b d e
  rw [word_oddAssoc_scale, h', word_oddAssoc_scale, ← h]
  exact congrArg (fun η => ((r a b d e : ℂ) • η).word) (c.oddAssoc_act P hz a b d e).symm

theorem degree_act (a b : ι) : P.degree ((c.act P hz).obj a b) = z a b + P.degree (c.obj a b) :=
  (P.degree_tensor _ _).trans (congrArg (· + _) (P.degree_kappaPow _ a))

/-- The image of shifted cells is the shift of the image, with signs of the associators. -/
theorem scale_map_act (h : IsMap q P Q Φ) :
    ((c.act P hz).map Φ).scale (fun a b d e => (-1) ^
      (paritySign q (fun a b => P.degree ((c.act P hz).obj a b)) (c.act P hz).parity a b d e).val) =
    ((c.map Φ).scale fun a b d e =>
      (-1) ^ (paritySign q (fun a b => P.degree (c.obj a b)) c.parity a b d e).val).act Q hz := by
  rw [map_act hz h, scale_scale, scale_act]
  refine congrArg (scale · _) (funext fun a => funext fun b => funext fun d => funext fun e => ?_)
  rw [Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, ← Supersimplex.neg_one_pow_val_add]
  refine congrArg (fun s : ZMod 2 => (-1 : ℂˣ) ^ s.val) ?_
  have hb : Supercocycle.twist (fun a b => P.degree ((c.act P hz).obj a b)) a b d =
      Supercocycle.twist (fun a b => P.degree (c.obj a b)) a b d := by
    simp only [Supercocycle.twist, degree_act]
    linear_combination hz a b d
  have h2 : (2 : ZMod 2) = 0 := rfl
  have hq (t : ZMod 2) : t * t = t := by
    revert t
    decide
  rw [paritySign, paritySign, parity_act, hb, P.degree_tensor]
  have h₁ := hq (Supercocycle.twist (fun a b => P.degree (c.obj a b)) a b d)
  simp only [Supercocycle.twist] at h₁ ⊢
  linear_combination z d e * (q d + q e) * h₁ + z d e * (q d + q e) *
    (P.degree (c.obj b d) + P.degree (c.obj a d) + P.degree (c.obj a b)) * h2

end EvenCells

open PassageContext (mapCentral signs)

variable {w : ℂ} {n : SimplexCategoryᵒᵖ} {X Y : PassageContext w n}

/-- The action of a cocycle. -/
def ThickCell.act (z : Shifts n) (c : ThickCell X) : ThickCell X where
  cochain := c.cochain
  even := c.even.act X.passage z.2

/-- The action of cocycles on thick cells. -/
def thickAction (w : ℂ) : (thickCells w).ShiftAction where
  act z c := ThickCell.act z c
  act_zero _ := ThickCell.ext rfl (EvenCells.act_zero _ _ _)
  act_add _ _ _ := ThickCell.ext rfl (EvenCells.act_add _ _ _ _ _)
  push_act f z _ := ThickCell.ext rfl (EvenCells.scale_map_act z.2 _ f.2)
  pull_act _ _ _ _ := ThickCell.ext rfl (EvenCells.restrict_act _ _ _ _)

end StatementNotions
