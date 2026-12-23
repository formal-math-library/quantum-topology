import Canon.Lemmas.StatementNotions.Supercohomology.GuWenCocycle
import Canon.Lemmas.StatementNotions.Supercohomology.PassageContexts
import Canon.Lemmas.StatementNotions.Supercohomology.SimplicialCells

/-!
# Thick cells of contexts with a passage

A thick cell of a context with a passage consists of a cochain of degree one with values in `ℤ/2`
and of even cells.  Morphisms with signs change the cochain by the coboundary of the signs, and the
associators of the even cells by signs.

## Main definitions

* `StatementNotions.ThickCell`: the thick cells.
* `StatementNotions.thickCells`: the thick cells as cells on contexts with a passage.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherFusion

noncomputable section

namespace StatementNotions

open PassageContext (mapCentral signs)
open FurtherProofs.EmergentFermions (bit_cases)

variable {w : ℂ} {m n : SimplexCategoryᵒᵖ}

section

variable {ι : Type} (p q : ι → ZMod 2) (u : ι → ι → ZMod 2) (x : ι → ι → ι → ι → ZMod 2)

theorem paritySign_zero (a b d e : ι) : paritySign 0 u x a b d e = 0 := by
  simp [paritySign]

theorem paritySign_one (a b d e : ι) : paritySign 1 u x a b d e = x a b d e := by
  simp [paritySign, CharTwo.add_self_eq_zero]

theorem paritySign_add (a b d e : ι) : paritySign (p + q) u x a b d e =
    paritySign q (fun a b => u a b + (p a + p b)) x a b d e + paritySign p u x a b d e := by
  rw [paritySign, paritySign, paritySign, Supersimplex.twist_add, Pi.add_apply, Pi.add_apply]
  ring

end

/-- A cochain of degree one and even cells. -/
@[ext]
structure ThickCell (X : PassageContext w n) : Type 1 where
  /-- The cochain. -/
  cochain (a b : Fin (n.unop.len + 1)) : ZMod 2
  /-- The even cells. -/
  even : EvenCells X.central superLines.line

namespace ThickCell

variable {X Y Z : PassageContext w n}

/-- The degrees of the objects. -/
def degree (c : ThickCell X) (a b : Fin (n.unop.len + 1)) : ZMod 2 :=
  X.passage.degree (c.even.obj a b)

/-- The image of a thick cell under a morphism: the cochain changes by the coboundary of its signs,
and the associators by the signs that belong to these. -/
def push (f : X ⟶ Y) (c : ThickCell X) : ThickCell Y where
  cochain a b := c.cochain a b + (signs f a + signs f b)
  even := (c.even.map (mapCentral f)).scale fun a b d e =>
    (-1) ^ (paritySign (signs f) c.degree c.even.parity a b d e).val

/-- Morphisms without signs do not change the cochain. -/
theorem cochain_push {f : X ⟶ Y} (hf : signs f = 0) (c : ThickCell X) :
    (c.push f).cochain = c.cochain := by
  funext a b
  change c.cochain a b + (signs f a + signs f b) = _
  rw [hf, Pi.zero_apply, Pi.zero_apply, add_zero, add_zero]

/-- Morphisms without signs act on the even cells alone. -/
theorem even_push {f : X ⟶ Y} (hf : signs f = 0) (c : ThickCell X) :
    (c.push f).even = c.even.map (mapCentral f) := by
  refine Eq.trans (congrArg (EvenCells.scale · _) (funext fun a => funext fun b => funext fun d =>
    funext fun e => ?_)) (c.even.map (mapCentral f)).scale_one
  rw [hf, paritySign_zero]
  exact pow_zero _

theorem push_id (c : ThickCell X) : c.push (𝟙 X) = c :=
  ThickCell.ext (c.cochain_push rfl) ((c.even_push rfl).trans (EvenCells.map_id c.even))

theorem degree_push (f : X ⟶ Y) (c : ThickCell X) :
    (c.push f).degree = fun a b => c.degree a b + (signs f a + signs f b) :=
  funext fun _ => funext fun _ => f.2.degree _

theorem push_comp (f : X ⟶ Y) (g : Y ⟶ Z) (c : ThickCell X) :
    c.push (f ≫ g) = (c.push f).push g := by
  refine ThickCell.ext (funext fun a => funext fun b => ?_) ?_
  · change c.cochain a b + (signs f a + signs g a + (signs f b + signs g b)) =
      c.cochain a b + (signs f a + signs f b) + (signs g a + signs g b)
    ring
  · refine Eq.trans ?_ ((congrArg (EvenCells.scale _) (EvenCells.scale_map _ _ _)).trans
      (EvenCells.scale_scale _ _ _)).symm
    refine congrArg₂ EvenCells.scale (funext fun a => funext fun b => funext fun d =>
      funext fun e => ?_) (EvenCells.map_comp _ _ c.even)
    refine (congrArg (fun s : ZMod 2 => (-1 : ℂˣ) ^ s.val)
      (paritySign_add (signs f) (signs g) _ _ _ _ _ _)).trans
        ((Supersimplex.neg_one_pow_val_add _ _).trans ?_)
    rw [← degree_push]
    rfl

theorem push_parity (c : ThickCell X) : c.push ((PassageContext.parityAction w n).app X) = c := by
  refine ThickCell.ext (funext fun a => funext fun b => ?_) ?_
  · exact (congrArg (c.cochain a b + ·) (CharTwo.add_self_eq_zero (1 : ZMod 2))).trans (add_zero _)
  · refine (congrArg (EvenCells.scale _) (EvenCells.map_parity c.even)).trans
      ((EvenCells.scale_scale _ _ _).trans (Eq.trans ?_ c.even.scale_one))
    refine congrArg (EvenCells.scale · c.even) (funext fun a => funext fun b => funext fun d =>
      funext fun e => ?_)
    refine (congrArg (fun s : ZMod 2 => (-1 : ℂˣ) ^ s.val * (-1) ^ (c.even.parity a b d e).val)
      (paritySign_one _ _ _ _ _ _)).trans ?_
    rw [← Supersimplex.neg_one_pow_val_add, CharTwo.add_self_eq_zero]
    exact pow_zero _

end ThickCell

/-- Thick cells, as cells on contexts with a passage. -/
def thickCells (w : ℂ) : SimplicialCells (passageContexts w) where
  cells {n} X := ThickCell (n := n) X
  push f c := c.push f
  push_id c := c.push_id
  push_comp f g c := c.push_comp f g
  push_involution c := c.push_parity
  pull φ _ c :=
    { cochain := fun a b => c.cochain (φ.unop.toOrderHom a) (φ.unop.toOrderHom b)
      even := c.even.restrict φ.unop.toOrderHom }
  pull_push _ _ _ _ _ := rfl
  pull_id _ := HEq.rfl
  pull_comp _ _ _ _ := HEq.rfl

end StatementNotions
