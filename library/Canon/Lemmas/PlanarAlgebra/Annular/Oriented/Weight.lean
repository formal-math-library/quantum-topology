/-
Weights of oriented annular diagrams.
-/
import Canon.PlanarAlgebra.AnnularTL.Compose
import Canon.Lemmas.PlanarAlgebra.Annular.Structure.Elementary
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Weights of oriented annular diagrams

An orientation of a circle with `n` points says at each point whether a curve crosses it away
from the hole or towards it. A diagram with oriented boundaries whose curves can be oriented
accordingly has a weight: a factor `2` for each closed curve around the hole and a power of a
parameter `r` for the way each returning curve turns. The matrices of these weights are the
operators of the model in which a circle erased in a composite counts `r ^ 4 + r ^ (-4)`.

## Main definitions

* `AnnularTL.Oriented.op`: the matrix of weights of a diagram.
* `AnnularTL.Oriented.charge`: the flux of an orientation.

## Main results

* `AnnularTL.Oriented.op_adjoint`, `AnnularTL.Oriented.op_id`,
  `AnnularTL.Oriented.op_shiftInner`, `AnnularTL.Oriented.op_mul_rotation`.
* `AnnularTL.Oriented.charge_eq_of_op_ne_zero`: diagrams keep the flux.
-/

namespace AnnularTL.Oriented

open Winding (lift split lift_split translate_lift)

variable {n p : ℕ}

/-- Whether the oriented curve at a boundary point enters the annulus there, `f` and `g` giving
for the inner and outer points whether curves cross away from the hole. -/
def inward (f : Fin n → Bool) (g : Fin p → Bool) : Boundary n p → Bool :=
  Sum.elim (fun x => f x.2) fun x => !g x.2

/-- Translations keep the orientation. -/
theorem inward_translate (f : Fin n → Bool) (g : Fin p → Bool) (c : ℤ) (x : Boundary n p) :
    inward f g (x.translate c) = inward f g x := by
  rcases x with x | x <;> rfl

/-- Translations keep the side of a boundary point. -/
theorem isLeft_translate (c : ℤ) (x : Boundary n p) : (x.translate c).isLeft = x.isLeft := by
  rcases x with x | x <;> rfl

/-- Translations keep the order along the boundary. -/
theorem before_translate (c : ℤ) {x y : Boundary n p} :
    Boundary.Before (x.translate c) (y.translate c) ↔ Boundary.Before x y := by
  rcases x with x | x <;> rcases y with y | y <;>
    simp [Boundary.Before, Boundary.translate, Point.pos_translate]

/-- The curves of a diagram can be oriented to agree with the orientations of the boundaries:
each enters at one end and leaves at the other. -/
def Consistent (D : Diagram n p) (f : Fin n → Bool) (g : Fin p → Bool) : Prop :=
  ∀ i, inward f g (D.arc (lift 0 i)) = !inward f g (lift 0 i)

instance (D : Diagram n p) (f : Fin n → Bool) (g : Fin p → Bool) :
    Decidable (Consistent D f g) :=
  inferInstanceAs (Decidable (∀ _, _))

/-- A lifted point is a translate of the lift of its marked point. -/
theorem eq_translate_lift (x : Boundary n p) :
    x = (lift 0 (split x).1).translate (split x).2 := by
  rw [translate_lift, zero_add, lift_split]

/-- In an orientation of the curves every curve enters at one end and leaves at the other. -/
theorem Consistent.inward_arc {D : Diagram n p} {f : Fin n → Bool} {g : Fin p → Bool}
    (h : Consistent D f g) (x : Boundary n p) :
    inward f g (D.arc x) = !inward f g x := by
  rw [eq_translate_lift x, D.arc_translate, inward_translate, inward_translate]
  exact h _

/-- The turn of the curve at one of its ends: `1` or `-1` for a returning curve, as it is run
through with or against the order along the boundary, and `0` for a curve between the two
circles. -/
def endTurn (D : Diagram n p) (f : Fin n → Bool) (g : Fin p → Bool) (x : Boundary n p) : ℤ :=
  if (D.arc x).isLeft = x.isLeft then
    if inward f g x = decide (Boundary.Before x (D.arc x)) then 1 else -1
  else 0

/-- The turn is the same at all lifts. -/
theorem endTurn_translate (D : Diagram n p) (f : Fin n → Bool) (g : Fin p → Bool) (c : ℤ)
    (x : Boundary n p) : endTurn D f g (x.translate c) = endTurn D f g x := by
  simp only [endTurn, D.arc_translate, isLeft_translate, inward_translate,
    decide_eq_decide.2 (before_translate c (x := x) (y := D.arc x))]

/-- The turn at a lifted point is that at the lift of its marked point. -/
theorem endTurn_eq (D : Diagram n p) (f : Fin n → Bool) (g : Fin p → Bool) (x : Boundary n p) :
    endTurn D f g x = endTurn D f g (lift 0 (split x).1) := by
  conv_lhs => rw [eq_translate_lift x]
  exact endTurn_translate ..

/-- The sum of the turns at the ends of the curves. -/
def turn (D : Diagram n p) (f : Fin n → Bool) (g : Fin p → Bool) : ℤ :=
  ∑ i, endTurn D f g (lift 0 i)

/-- The weights of a diagram, as a matrix from the orientations of the inner circle to those of
the outer one. -/
noncomputable def op (r : ℝ) (D : Diagram n p) : Matrix (Fin p → Bool) (Fin n → Bool) ℝ :=
  Matrix.of fun g f => if Consistent D f g then 2 ^ D.loops * r ^ turn D f g else 0

/-- The value of a loop that bounds a disc in the model with parameter `r`. -/
noncomputable def loopValue (r : ℝ) : ℝ :=
  r ^ (4 : ℤ) + r ^ (-4 : ℤ)

/-- The loop value is not zero at a positive parameter. -/
theorem loopValue_ne_zero {r : ℝ} (hr : 0 < r) : loopValue r ≠ 0 :=
  (add_pos (zpow_pos hr _) (zpow_pos hr _)).ne'

/-- Reflection exchanges the orientations and turns outward into inward. -/
theorem inward_swap (f : Fin n → Bool) (g : Fin p → Bool) (x : Boundary p n) :
    inward f g x.swap = !inward g f x := by
  rcases x with x | x <;> simp [inward]

/-- Reflection keeps the turn at each end. -/
theorem endTurn_adjoint (D : Diagram n p) (f : Fin n → Bool) (g : Fin p → Bool)
    (x : Boundary n p) : endTurn D.adjoint g f x.swap = endTurn D f g x := by
  have harc : D.adjoint.arc x.swap = (D.arc x).swap := by simp [Diagram.adjoint]
  have hside : ((D.arc x).swap.isLeft = x.swap.isLeft) ↔ (D.arc x).isLeft = x.isLeft := by
    rcases x with a | a <;> rcases D.arc _ with b | b <;> simp
  have hbefore : Boundary.Before x.swap (D.arc x).swap ↔ ¬ Boundary.Before x (D.arc x) := by
    rw [Boundary.before_swap]
    refine ⟨fun h h' => Boundary.before_irrefl _ (Boundary.before_trans h h'), fun h => ?_⟩
    exact (Boundary.before_or_before (D.arc_ne x).symm).resolve_left h
  have hin : inward g f x.swap = !inward f g x := inward_swap g f x
  simp only [endTurn, harc, hside, hin, decide_eq_decide.2 hbefore, decide_not, Bool.not_inj_iff]

/-- Reflection transposes the weights. -/
theorem op_adjoint (r : ℝ) (D : Diagram n p) : op r D.adjoint = (op r D).transpose := by
  ext f g
  have key : ∀ x : Boundary n p, inward g f (D.adjoint.arc x.swap) = !inward g f x.swap ↔
      inward f g (D.arc x) = !inward f g x := fun x => by
    rw [show D.adjoint.arc x.swap = (D.arc x).swap by simp [Diagram.adjoint], inward_swap g f,
      inward_swap g f, Bool.not_inj_iff]
  have hc : Consistent D.adjoint g f ↔ Consistent D f g := by
    constructor
    · exact fun h i => (key _).1 (h.inward_arc _)
    · intro h i
      have := (key (lift 0 i).swap).2 (h.inward_arc _)
      rwa [Sum.swap_swap] at this
  have hturn : turn D.adjoint g f = turn D f g := by
    refine Fintype.sum_equiv (Equiv.sumComm _ _) _ _ fun i => ?_
    rw [← endTurn_adjoint D f g]
    congr 1
    rcases i with i | i <;> rfl
  simp [op, hc, hturn, show D.adjoint.loops = D.loops from rfl]

/-- The marked point that lies `c` steps after another. -/
def rotIndex (c : ℤ) (i : Fin n) : Fin n :=
  (Point.shift c (0, i)).2

/-- The marked point of a moved lift is the moved marked point. -/
theorem shift_snd (c : ℤ) (x : Point n) : (x.shift c).2 = rotIndex c x.2 := by
  have h := Point.shift_translate c x.1 ((0, x.2) : Point n)
  rw [show Point.translate x.1 ((0, x.2) : Point n) = x by simp [Point.translate]] at h
  rw [h]
  rfl

/-- Moving twice moves by the sum. -/
theorem rotIndex_rotIndex (a b : ℤ) (i : Fin n) :
    rotIndex a (rotIndex b i) = rotIndex (b + a) i := by
  calc rotIndex a (Point.shift b (0, i)).2
      = ((Point.shift b (0, i)).shift a).2 := (shift_snd _ _).symm
    _ = rotIndex (b + a) i := by rw [Point.shift_shift]; rfl

/-- Moving by whole turns changes no marked point. -/
theorem rotIndex_mul (c : ℤ) (i : Fin n) : rotIndex (c * n) i = i := by
  rw [rotIndex, Point.shift_mul_eq_translate]
  rfl

/-- Moving by nothing changes no marked point. -/
theorem rotIndex_zero (i : Fin n) : rotIndex 0 i = i := by
  simpa using rotIndex_mul 0 i

/-- Turning the inner circle turns the orientation there. -/
theorem op_shiftInner (r : ℝ) (c : ℤ) (D : Diagram n p) (g : Fin p → Bool) (f : Fin n → Bool) :
    op r (D.shiftInner c) g f = op r D g (f ∘ rotIndex (-c)) := by
  have hin : ∀ y : Boundary n p,
      inward f g (y.shiftInner (-c)) = inward (f ∘ rotIndex (-c)) g y := by
    rintro (y | y)
    · exact congrArg f (shift_snd _ _)
    · rfl
  have hback : ∀ x : Boundary n p, (x.shiftInner c).shiftInner (-c) = x := fun x => by
    rw [Boundary.shiftInner_shiftInner, add_neg_cancel, Boundary.shiftInner_zero]
  have hin' : ∀ x : Boundary n p,
      inward f g x = inward (f ∘ rotIndex (-c)) g (x.shiftInner c) := fun x => by
    rw [← hin, hback]
  have hc : Consistent (D.shiftInner c) f g ↔ Consistent D (f ∘ rotIndex (-c)) g := by
    constructor
    · intro h i
      have := h.inward_arc ((lift 0 i).shiftInner (-c))
      rw [show (D.shiftInner c).arc _ = _ from rfl, hin] at this
      simp only [Diagram.shiftInner, Boundary.shiftInner_shiftInner, neg_add_cancel,
        Boundary.shiftInner_zero, hin] at this
      exact this
    · intro h i
      rw [hin' (lift 0 i), ← h.inward_arc]
      exact hin _
  have hend : ∀ x, endTurn (D.shiftInner c) f g x =
      endTurn D (f ∘ rotIndex (-c)) g (x.shiftInner c) := by
    intro x
    have hl : ∀ (a : ℤ) (y : Boundary n p), (y.shiftInner a).isLeft = y.isLeft := by
      rintro a (y | y) <;> rfl
    have hb : Boundary.Before x ((D.shiftInner c).arc x) ↔
        Boundary.Before (x.shiftInner c) (D.arc (x.shiftInner c)) := by
      rw [← Boundary.before_shiftInner c]
      simp [Diagram.shiftInner, Boundary.shiftInner_shiftInner, Boundary.shiftInner_zero]
    simp only [endTurn, hin', decide_eq_decide.2 hb]
    simp only [Diagram.shiftInner, hl]
  have hturn : turn (D.shiftInner c) f g = turn D (f ∘ rotIndex (-c)) g := by
    let e : Fin n ≃ Fin n := ⟨rotIndex c, rotIndex (-c),
      fun i => by rw [rotIndex_rotIndex, add_neg_cancel, rotIndex_zero],
      fun i => by rw [rotIndex_rotIndex, neg_add_cancel, rotIndex_zero]⟩
    refine Fintype.sum_equiv (Equiv.sumCongr e (Equiv.refl _)) _ _ fun i => ?_
    rw [hend, endTurn_eq]
    congr 2
    rcases i with i | i <;> rfl
  simp [op, hc, hturn, show (D.shiftInner c).loops = D.loops from rfl]

/-- The radial diagram has the unit matrix. -/
theorem op_id (r : ℝ) : op r (Diagram.id n) = 1 := by
  ext g f
  have hc : Consistent (Diagram.id n) f g ↔ g = f := by
    constructor
    · intro h
      funext i
      simpa [Diagram.id, lift, inward] using h (Sum.inl i)
    · rintro rfl (i | i) <;> simp [Diagram.id, lift, inward]
  have ht : turn (Diagram.id n) f g = 0 := Finset.sum_eq_zero fun i _ => by
    rcases i with i | i <;> simp [endTurn, Diagram.id, lift]
  simp [op, hc, ht, show (Diagram.id n).loops = 0 from rfl, Matrix.one_apply]

/-- The matrix of a rotation permutes the orientations. -/
theorem op_rotation_apply (r : ℝ) (c : ℤ) (g f : Fin n → Bool) :
    op r (Diagram.rotation n c) g f = if g = f ∘ rotIndex (-c) then 1 else 0 := by
  rw [Diagram.rotation, op_shiftInner, op_id, Matrix.one_apply]

/-- Composing with a rotation on the inside multiplies the matrices. -/
theorem op_mul_rotation (r : ℝ) (D : Diagram n p) (c : ℤ) :
    op r D * op r (Diagram.rotation n c) = op r (D.shiftInner c) := by
  ext g f
  rw [Matrix.mul_apply, op_shiftInner, Finset.sum_eq_single (f ∘ rotIndex (-c))]
  · simp [op_rotation_apply]
  · intro b _ hb
    simp [op_rotation_apply, hb]
  · simp

/-- Closed curves around the hole count two each. -/
theorem op_eq_of_arc_eq (r : ℝ) {D D' : Diagram n p} {e : ℕ} (ha : D'.arc = D.arc)
    (hl : D'.loops = e + D.loops) : op r D' = (2 : ℝ) ^ e • op r D := by
  ext g f
  have hc : Consistent D' f g ↔ Consistent D f g := by simp only [Consistent, ha]
  have ht : turn D' f g = turn D f g := by simp only [turn, endTurn, ha]
  by_cases h : Consistent D f g <;> simp [op, hc, ht, hl, h, pow_add, mul_assoc]

/-- The flux through a circle: `1` for each curve crossing away from the hole, `-1` for each
crossing towards it. -/
def charge (f : Fin n → Bool) : ℤ :=
  ∑ i, if f i then 1 else -1

/-- Diagrams with nonzero weight keep the flux. -/
theorem charge_eq_of_op_ne_zero {r : ℝ} {D : Diagram n p} {g : Fin p → Bool} {f : Fin n → Bool}
    (h : op r D g f ≠ 0) : charge g = charge f := by
  have hc : Consistent D f g := by
    by_contra hc
    simp [op, hc] at h
  let w : Fin n ⊕ Fin p → ℤ := fun i => if inward f g (lift 0 i) then 1 else -1
  let σ : Fin n ⊕ Fin p → Fin n ⊕ Fin p := fun i => (Winding.wind D i).1
  have hσ : ∀ i, w i + w (σ i) = 0 := by
    intro i
    have h1 := hc i
    rw [Winding.arc_lift, zero_add, eq_translate_lift (lift _ _), inward_translate,
      Winding.split_lift] at h1
    simp only [w, σ, h1]
    cases inward f g (lift 0 i) <;> rfl
  have hsum : ∑ i, w i = 0 := by
    refine Finset.sum_involution (fun i _ => σ i) (fun i _ => hσ i) (fun i _ _ he => ?_)
      (fun i _ => Finset.mem_univ _)
      fun i _ => congrArg Prod.fst ((Winding.isPartial_wind D).symm i)
    exact Set.notMem_empty _ (((Winding.isPartial_wind D).fixed i).1 he)
  have hsplit : ∀ i, w (Sum.inl i) = (if f i then 1 else -1) := fun i => rfl
  have hneg : ∀ i, w (Sum.inr i) = -(if g i then 1 else -1) := fun i => by
    show (if (!g i) = true then (1 : ℤ) else -1) = _
    cases g i <;> rfl
  rw [Fintype.sum_sum_type, Finset.sum_congr rfl fun i _ => hsplit i,
    Finset.sum_congr rfl fun i _ => hneg i, Finset.sum_neg_distrib] at hsum
  simp only [charge]
  linarith

end AnnularTL.Oriented
