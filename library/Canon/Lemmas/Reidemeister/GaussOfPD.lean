/-
The signed Gauss code of an oriented diagram code.
-/
import Canon.Lemmas.Reidemeister.GaussCode

/-!
# The signed Gauss code of an oriented diagram code

Walking along an oriented diagram code `(P, o)` from crossing to crossing gives a signed Gauss
code `Reidemeister.gaussOfPD P o` on the crossings of `P`: the passage `(c, true)` is the upper
strand at `c` and `(c, false)` the lower one, the successor of a passage is the passage at which
the arc leaving it arrives, and the sign of a crossing is its local writhe.

The main results say that the arcs of this Gauss code are the arcs of `P` again, up to a rotation
of the labels of the darts at each crossing (`Reidemeister.edge_shiftDart`), and that the rotation
carries the orientation `o` to the directions of the Gauss code
(`Reidemeister.dartOut_gaussOfPD`).
-/

namespace Reidemeister

open Diagram

/-- The label, `0` or `1`, of a dart of the upper strand (`b = true`) or of the lower strand
(`b = false`) at a crossing whose over bit is `w`. -/
def strandSlot (w b : Bool) : ZMod 4 := if b == w then 1 else 0

/-- The direction bit of the dart `i` at a crossing, in terms of the direction bits `x₀`, `x₁` of
the darts `0` and `1`: opposite darts have opposite bits. -/
def localOut (x₀ x₁ : Bool) (i : ZMod 4) : Bool :=
  if i = 0 then x₀ else if i = 1 then x₁ else if i = 2 then !x₀ else !x₁

variable (P : PD) (o : P.Orientation)

/-- The direction bits at a crossing are determined by those of the darts `0` and `1`. -/
theorem out_eq_localOut (c : P.Crossing) (i : ZMod 4) :
    o.out (c, i) = localOut (o.out (c, 0)) (o.out (c, 1)) i := by
  have h0 : o.out (c, 2) = !o.out (c, 0) := o.out_opp (c, 0)
  have h1 : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
  fin_cases i
  · rfl
  · rfl
  · exact h0
  · exact h1

/-- The passage on which a dart lies: its crossing, and whether it is a dart of the upper
strand. -/
def pdPassage (d : P.Dart) : P.Crossing × Bool := (d.1, P.isOver d)

/-- The dart at which the passage `q` leaves its crossing. -/
def pdOutDart (q : P.Crossing × Bool) : P.Dart :=
  if o.out (q.1, strandSlot (P.oddOver q.1) q.2) then (q.1, strandSlot (P.oddOver q.1) q.2)
  else (q.1, strandSlot (P.oddOver q.1) q.2 + 2)

/-- The dart at which the passage `q` arrives at its crossing. -/
def pdInDart (q : P.Crossing × Bool) : P.Dart :=
  if o.out (q.1, strandSlot (P.oddOver q.1) q.2) then (q.1, strandSlot (P.oddOver q.1) q.2 + 2)
  else (q.1, strandSlot (P.oddOver q.1) q.2)

theorem out_pdOutDart (q : P.Crossing × Bool) : o.out (pdOutDart P o q) = true := by
  unfold pdOutDart
  split_ifs with h
  · exact h
  · have := o.out_opp (q.1, strandSlot (P.oddOver q.1) q.2)
    simp only [PD.opp] at this
    rw [this]
    simpa using h

theorem out_pdInDart (q : P.Crossing × Bool) : o.out (pdInDart P o q) = false := by
  unfold pdInDart
  split_ifs with h
  · have := o.out_opp (q.1, strandSlot (P.oddOver q.1) q.2)
    simp only [PD.opp] at this
    rw [this]
    simpa using h
  · simpa using h

theorem pdPassage_pdOutDart (q : P.Crossing × Bool) : pdPassage P (pdOutDart P o q) = q := by
  obtain ⟨c, b⟩ := q
  have key : ∀ w b : Bool, (decide (strandSlot w b = 1 ∨ strandSlot w b = 3) == w) = b ∧
      (decide (strandSlot w b + 2 = 1 ∨ strandSlot w b + 2 = 3) == w) = b := by decide
  unfold pdOutDart pdPassage
  split_ifs
  · exact Prod.ext rfl ((P.isOver_eq c _).trans (key (P.oddOver c) b).1)
  · exact Prod.ext rfl ((P.isOver_eq c _).trans (key (P.oddOver c) b).2)

theorem pdPassage_pdInDart (q : P.Crossing × Bool) : pdPassage P (pdInDart P o q) = q := by
  obtain ⟨c, b⟩ := q
  have key : ∀ w b : Bool, (decide (strandSlot w b = 1 ∨ strandSlot w b = 3) == w) = b ∧
      (decide (strandSlot w b + 2 = 1 ∨ strandSlot w b + 2 = 3) == w) = b := by decide
  unfold pdInDart pdPassage
  split_ifs
  · exact Prod.ext rfl ((P.isOver_eq c _).trans (key (P.oddOver c) b).2)
  · exact Prod.ext rfl ((P.isOver_eq c _).trans (key (P.oddOver c) b).1)

/-- A dart at which the strand leaves is the departure dart of its passage. -/
theorem pdOutDart_pdPassage (d : P.Dart) (h : o.out d = true) :
    pdOutDart P o (pdPassage P d) = d := by
  obtain ⟨c, i⟩ := d
  have key : ∀ (w x₀ x₁ : Bool) (i : ZMod 4), localOut x₀ x₁ i = true →
      (if localOut x₀ x₁ (strandSlot w (decide (i = 1 ∨ i = 3) == w)) = true then
        strandSlot w (decide (i = 1 ∨ i = 3) == w)
      else strandSlot w (decide (i = 1 ∨ i = 3) == w) + 2) = i := by decide
  obtain ⟨x₀, x₁, hloc⟩ : ∃ x₀ x₁, ∀ i, o.out (c, i) = localOut x₀ x₁ i :=
    ⟨_, _, out_eq_localOut P o c⟩
  rw [hloc] at h
  have h2 := key (P.oddOver c) x₀ x₁ i h
  unfold pdOutDart pdPassage
  simp only [hloc, PD.isOver_eq]
  split_ifs with h3
  · rw [if_pos h3] at h2
    exact Prod.ext rfl h2
  · rw [if_neg h3] at h2
    exact Prod.ext rfl h2

/-- A dart at which the strand arrives is the arrival dart of its passage. -/
theorem pdInDart_pdPassage (d : P.Dart) (h : o.out d = false) :
    pdInDart P o (pdPassage P d) = d := by
  obtain ⟨c, i⟩ := d
  have key : ∀ (w x₀ x₁ : Bool) (i : ZMod 4), localOut x₀ x₁ i = false →
      (if localOut x₀ x₁ (strandSlot w (decide (i = 1 ∨ i = 3) == w)) = true then
        strandSlot w (decide (i = 1 ∨ i = 3) == w) + 2
      else strandSlot w (decide (i = 1 ∨ i = 3) == w)) = i := by decide
  obtain ⟨x₀, x₁, hloc⟩ : ∃ x₀ x₁, ∀ i, o.out (c, i) = localOut x₀ x₁ i :=
    ⟨_, _, out_eq_localOut P o c⟩
  rw [hloc] at h
  have h2 := key (P.oddOver c) x₀ x₁ i h
  unfold pdInDart pdPassage
  simp only [hloc, PD.isOver_eq]
  split_ifs with h3
  · rw [if_pos h3] at h2
    exact Prod.ext rfl h2
  · rw [if_neg h3] at h2
    exact Prod.ext rfl h2

/-- The signed Gauss code of an oriented diagram code: the successor of a passage is the passage
at which the arc leaving it arrives; a crossing is positive when its local writhe is `1`; the
components without crossings are those of the code. -/
def gaussOfPD : GaussCode P.Crossing where
  nxt :=
    { toFun := fun q => pdPassage P (P.edge (pdOutDart P o q))
      invFun := fun q => pdPassage P (P.edge (pdInDart P o q))
      left_inv := fun q => by
        have h : o.out (P.edge (pdOutDart P o q)) = false := by
          rw [o.out_edge, out_pdOutDart]; rfl
        show pdPassage P (P.edge (pdInDart P o (pdPassage P (P.edge (pdOutDart P o q))))) = q
        rw [pdInDart_pdPassage P o _ h, P.edge_edge, pdPassage_pdOutDart]
      right_inv := fun q => by
        have h : o.out (P.edge (pdInDart P o q)) = true := by
          rw [o.out_edge, out_pdInDart]; rfl
        show pdPassage P (P.edge (pdOutDart P o (pdPassage P (P.edge (pdInDart P o q))))) = q
        rw [pdOutDart_pdPassage P o _ h, P.edge_edge, pdPassage_pdInDart] }
  sgn c := (o.out (c, 0) == o.out (c, 1)) != P.oddOver c
  loops := P.loops

@[simp] theorem gaussOfPD_nxt (q : P.Crossing × Bool) :
    (gaussOfPD P o).nxt q = pdPassage P (P.edge (pdOutDart P o q)) := rfl

@[simp] theorem gaussOfPD_nxt_symm (q : P.Crossing × Bool) :
    (gaussOfPD P o).nxt.symm q = pdPassage P (P.edge (pdInDart P o q)) := rfl

@[simp] theorem gaussOfPD_sgn (c : P.Crossing) :
    (gaussOfPD P o).sgn c = ((o.out (c, 0) == o.out (c, 1)) != P.oddOver c) := rfl

@[simp] theorem gaussOfPD_loops : (gaussOfPD P o).loops = P.loops := rfl

/-- The successor of the passage of a departing dart is the passage of the other end of its
arc. -/
theorem gaussOfPD_nxt_pdPassage (d : P.Dart) (h : o.out d = true) :
    (gaussOfPD P o).nxt (pdPassage P d) = pdPassage P (P.edge d) := by
  rw [gaussOfPD_nxt, pdOutDart_pdPassage P o d h]

/-- The predecessor of the passage of an arriving dart is the passage of the other end of its
arc. -/
theorem gaussOfPD_nxt_symm_pdPassage (d : P.Dart) (h : o.out d = false) :
    (gaussOfPD P o).nxt.symm (pdPassage P d) = pdPassage P (P.edge d) := by
  rw [gaussOfPD_nxt_symm, pdInDart_pdPassage P o d h]

/-- The rotation of the labels of the darts at the crossing `c` that turns the code `P` into the
diagram code of its Gauss code: the dart at which the lower strand arrives gets the label `0`. -/
def slotShift (c : P.Crossing) : ZMod 4 := -(pdInDart P o (c, false)).2

/-- The relabelled dart: the same crossing, the label rotated by `slotShift`. -/
def shiftDart (d : P.Dart) : P.Crossing × ZMod 4 := (d.1, d.2 + slotShift P o d.1)

/-- After the rotation of the labels, a dart of `P` is the departure dart or the arrival dart of
its passage in the diagram code of the Gauss code of `P`. -/
theorem shiftDart_eq (d : P.Dart) :
    shiftDart P o d = if o.out d = true then (gaussOfPD P o).outDart (pdPassage P d)
      else (gaussOfPD P o).inDart (pdPassage P d) := by
  obtain ⟨c, i⟩ := d
  have key : ∀ (w x₀ x₁ : Bool) (i : ZMod 4),
      i + -(if localOut x₀ x₁ (strandSlot w false) = true then strandSlot w false + 2
        else strandSlot w false) =
      if localOut x₀ x₁ i = true then
        GaussCode.outSlot ((x₀ == x₁) != w) (decide (i = 1 ∨ i = 3) == w)
      else GaussCode.inSlot ((x₀ == x₁) != w) (decide (i = 1 ∨ i = 3) == w) := by decide
  obtain ⟨x₀, x₁, hloc⟩ : ∃ x₀ x₁, ∀ i, o.out (c, i) = localOut x₀ x₁ i :=
    ⟨_, _, out_eq_localOut P o c⟩
  have h2 := key (P.oddOver c) x₀ x₁ i
  have h3 : slotShift P o c = -(if localOut x₀ x₁
      (strandSlot (P.oddOver c) false) = true then strandSlot (P.oddOver c) false + 2
        else strandSlot (P.oddOver c) false) := by
    unfold slotShift pdInDart
    simp only [hloc]
    split_ifs <;> rfl
  have h5 : (gaussOfPD P o).sgn c = ((x₀ == x₁) != P.oddOver c) := by
    rw [gaussOfPD_sgn, hloc 0, hloc 1]
    rfl
  unfold shiftDart
  simp only [h3, hloc i, GaussCode.outDart, GaussCode.inDart, pdPassage, h5, PD.isOver_eq]
  refine Prod.ext ?_ ?_
  · split_ifs <;> rfl
  · rw [apply_ite Prod.snd]
    exact h2

/-- The rotation of the labels carries the direction bits of `o` to those of the orientation of
the Gauss code. -/
theorem dartOut_gaussOfPD (d : P.Dart) :
    (gaussOfPD P o).dartOut (shiftDart P o d) = o.out d := by
  rw [shiftDart_eq]
  split_ifs with h
  · rw [GaussCode.dartOut_outDart, h]
  · rw [GaussCode.dartOut_inDart]
    simpa using h

/-- The rotation of the labels carries the passage of a dart of `P` to the passage of the
relabelled dart in the diagram code of the Gauss code. -/
theorem dartPassage_shiftDart (d : P.Dart) :
    GaussCode.dartPassage (shiftDart P o d) = pdPassage P d := by
  rw [shiftDart_eq]
  split_ifs
  · exact GaussCode.dartPassage_outDart _ _
  · exact GaussCode.dartPassage_inDart _ _

/-- The rotation of the labels carries the arcs of `P` to the arcs of the diagram code of its
Gauss code. -/
theorem edge_shiftDart (d : P.Dart) :
    (gaussOfPD P o).edge (shiftDart P o d) = shiftDart P o (P.edge d) := by
  cases h : o.out d
  · have h' : o.out (P.edge d) = true := by rw [o.out_edge, h]; rfl
    rw [shiftDart_eq P o d, shiftDart_eq P o (P.edge d), if_neg (by simp [h]), if_pos h',
      GaussCode.edge_inDart, gaussOfPD_nxt_symm_pdPassage P o d h]
  · have h' : o.out (P.edge d) = false := by rw [o.out_edge, h]; rfl
    rw [shiftDart_eq P o d, shiftDart_eq P o (P.edge d), if_pos h, if_neg (by simp [h']),
      GaussCode.edge_outDart, gaussOfPD_nxt_pdPassage P o d h]

end Reidemeister
