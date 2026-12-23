import Canon.Lemmas.StatementNotions.Supercohomology.EvenCells.ScaledPhases
import Canon.Lemmas.StatementNotions.Supercohomology.InversePhases
import Canon.Lemmas.StatementNotions.Supercohomology.ThickCells

/-!
# The values of thick cells

A thick cell has a cocycle of Gu and Wen, that of its even cells with inverse phases, and two
cochains of degree one: its cochain and the degrees of its objects.  These are the same as a
supercohomology cocycle with a trivialisation of the Majorana layer.

## Main definitions

* `StatementNotions.ThickCell.value`: the supercohomology cocycle.

## Main results

* `StatementNotions.ThickCell.value_push`: the signs of morphisms translate the value.
-/

open CategoryTheory HigherFusion

noncomputable section

namespace StatementNotions.ThickCell

open PassageContext (signs)
open Supersimplex (neg_one_pow_val_add)

variable {w : ℂ} {m n : SimplexCategoryᵒᵖ} {X Y : PassageContext w n}

/-- The coboundary of signs. -/
theorem signs_coboundary (p q r s t : ZMod 2) : (-1 : ℂˣ) ^ p.val * (-1) ^ q.val * (-1) ^ r.val /
    ((-1) ^ s.val * (-1) ^ t.val) = (-1) ^ (r + t + q + s + p).val := by
  simp only [neg_one_pow_val_add, div_eq_mul_inv, mul_inv, inv_neg_one_pow_val]
  ac_rfl

/-- The cocycle of Gu and Wen of the even cells, with inverse phases. -/
def cocycle (c : ThickCell X) : GuWenCocycle (Fin (n.unop.len + 1)) :=
  (c.even.cocycle X.base.2.1).inv

/-- The value of a thick cell: a supercohomology cocycle with a trivialisation of the Majorana
layer. -/
def value (c : ThickCell X) : TrivialisedCocycle n where
  base := c.cocycle.toSupersimplex c.cochain c.degree
  cochain a b := c.cochain a b + c.degree a b
  majorana_eq := rfl

/-- The cocycle of Gu and Wen of the value. -/
theorem toGuWen_value (c : ThickCell X) : toGuWen.app n c.value = ⟨c.cocycle⟩ :=
  congrArg ULift.up GuWenCocycle.guWen_toSupersimplex

/-- The phases of the image of a thick cell. -/
theorem phase_push (f : X ⟶ Y) (c : ThickCell X) (a b d e t : Fin (n.unop.len + 1)) :
    (c.push f).cocycle.phase a b d e t = c.cocycle.phase a b d e t *
      (-1) ^ (paritySign (signs f) c.degree c.even.parity b d e t +
        paritySign (signs f) c.degree c.even.parity a d e t +
        paritySign (signs f) c.degree c.even.parity a b e t +
          paritySign (signs f) c.degree c.even.parity a b d t +
            paritySign (signs f) c.degree c.even.parity a b d e).val := by
  refine (congrArg (·⁻¹) (EvenCells.phase_cocycle_scale _ _ _ _ _ _ _ _)).trans
    ((mul_inv _ _).trans ?_)
  exact congrArg₂ (fun (y : GuWenCocycle _) z => (y.phase a b d e t)⁻¹ * z)
    (c.even.cocycle_map X.base.2.1 _ _)
      ((congrArg (·⁻¹) (signs_coboundary _ _ _ _ _)).trans (inv_neg_one_pow_val _))

/-- **Signs translate the value.** -/
theorem value_push (f : X ⟶ Y) (c : ThickCell X) :
    (c.push f).value = c.value.translate (signs f) := by
  refine TrivialisedCocycle.ext ?_ (funext fun a => funext fun b => ?_)
  · exact (congrArg (GuWenCocycle.toSupersimplex _ _) (c.degree_push f)).trans
      (GuWenCocycle.toSupersimplex_translate (signs f) rfl (c.phase_push f))
  · have h : (2 : ZMod 2) = 0 := rfl
    refine (congrArg (fun u : _ → _ → ZMod 2 => _ + u a b) (c.degree_push f)).trans ?_
    change c.cochain a b + (signs f a + signs f b) + (c.degree a b + (signs f a + signs f b)) =
      c.cochain a b + c.degree a b
    linear_combination (signs f a + signs f b) * h

/-- The value restricts to faces. -/
theorem value_restrict (φ : n ⟶ m) (c : ThickCell X) :
    ThickCell.value (X := (PassageContext.restrict φ).obj X) ((thickCells w).pull φ c) =
      c.value.restrict φ := by
  have h : ThickCell.cocycle (X := (PassageContext.restrict φ).obj X) ((thickCells w).pull φ c) =
      c.cocycle.pullback φ.unop.toOrderHom :=
    congrArg GuWenCocycle.inv (c.even.cocycle_restrict X.base.2.1 φ.unop.toOrderHom)
  exact TrivialisedCocycle.ext (congrArg (fun y : GuWenCocycle _ => y.toSupersimplex _ _) h) rfl

end StatementNotions.ThickCell
