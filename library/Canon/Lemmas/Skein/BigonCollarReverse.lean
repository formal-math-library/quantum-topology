/-
The collar of a germ of a tangle of the bigon whose arcs are run backwards.
-/
import Canon.Lemmas.Skein.BigonBox

/-!
# The collar of a reversed arc

The collar of a germ of a tangle of the strip (`Skein.Bigon.collarArc`) treats the two ends of
an arc in the same way: the collar of an arc run backwards is the collar of the arc, run
backwards.

## Main results

* `Skein.Bigon.collarParam_one_sub`: the change of the parameter in the collar commutes with
  the reversal `t ↦ 1 - t`.
* `Skein.Bigon.collarArc_comp_reverse`, `Skein.Bigon.collarArc_comp_revParam`: the collar of
  an arc run backwards.
-/

open Set

noncomputable section

namespace Skein

namespace Bigon

/-- The smooth step from `0` to `1` is symmetric about the point `(1/2, 1/2)`. -/
theorem smoothTransition_one_sub (x : ℝ) :
    Real.smoothTransition (1 - x) = 1 - Real.smoothTransition x := by
  have h := Real.smoothTransition.pos_denom x
  unfold Real.smoothTransition
  rw [sub_sub_cancel, eq_sub_iff_add_eq, add_comm (expNegInvGlue (1 - x)), ← add_div,
    add_comm (expNegInvGlue (1 - x)), div_self h.ne']

/-- The step of the collar is symmetric under the reversal of the parameter. -/
theorem collarStep_one_sub (t : ℝ) : collarStep (1 - t) = 1 - collarStep t := by
  unfold collarStep
  rw [← smoothTransition_one_sub]
  congr 1
  ring

/-- The core step of the collar is symmetric under the reversal of the parameter. -/
theorem collarCore_one_sub (t : ℝ) : collarCore (1 - t) = 1 - collarCore t := by
  unfold collarCore
  rw [← smoothTransition_one_sub]
  congr 1
  ring

/-- The change of the parameter of an arc in the collar commutes with the reversal of the
parameter. -/
theorem collarParam_one_sub (δ θ t : ℝ) : collarParam δ θ (1 - t) = 1 - collarParam δ θ t := by
  unfold collarParam
  rw [collarStep_one_sub, collarCore_one_sub]
  ring

/-- **The collar of an arc run backwards** is the collar of the arc, run backwards. -/
theorem collarArc_comp_reverse (δ θ : ℝ) (a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    collarArc δ θ (fun p => a (1 - p.1, p.2)) = fun p => collarArc δ θ a (1 - p.1, p.2) := by
  funext p
  simp only [collarArc, collarParam_one_sub, sub_zero, sub_self, sub_sub_cancel]
  rw [add_comm (collarShift p.1 * _)]

/-- The collar of an arc which is run backwards when `b` is true. -/
theorem collarArc_comp_revParam (δ θ : ℝ) (a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (b : Bool) :
    collarArc δ θ (fun p => a (if b then 1 - p.1 else p.1, p.2)) =
      fun p => collarArc δ θ a (if b then 1 - p.1 else p.1, p.2) := by
  cases b
  · rfl
  · simpa using collarArc_comp_reverse δ θ a

end Bigon

end Skein
