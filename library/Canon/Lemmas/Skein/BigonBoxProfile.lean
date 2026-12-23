/-
The profile functions of the map of the thickened strip to the box.
-/
import Canon.Lemmas.Skein.BigonBox

/-!
# The profile functions of the box map

The map `Skein.Bigon.boxMap` of the thickened strip to the box is built from three functions of
one variable: the increasing diffeomorphisms `Skein.Bigon.boxTanh` of the line onto `(-1, 1)` and
`Skein.Bigon.boxSigmoid` onto `(0, 1)`, and the cut-off `Skein.Bigon.boxCut`, which is `1` near
the walls and `0` away from them.  This file has their smoothness, the signs of their
derivatives and their values.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Skein.Bigon

/-! ### The profile `boxTanh` -/

/-- The quantity under the root in `boxTanh` is positive. -/
theorem one_add_sq_pos (z : ℝ) : 0 < 1 + z ^ 2 := by positivity

/-- `boxTanh` is smooth. -/
theorem contDiff_boxTanh : ContDiff ℝ ∞ boxTanh := by
  have h1 : ContDiff ℝ ∞ fun z : ℝ => 1 + z ^ 2 := contDiff_const.add (contDiff_id.pow 2)
  exact contDiff_id.div (h1.sqrt fun z => (one_add_sq_pos z).ne')
    fun z => (Real.sqrt_pos.2 (one_add_sq_pos z)).ne'

/-- The derivative of `boxTanh`. -/
theorem hasDerivAt_boxTanh (z : ℝ) :
    HasDerivAt boxTanh (1 / Real.sqrt (1 + z ^ 2) ^ 3) z := by
  have hpos := one_add_sq_pos z
  have hr : 0 < Real.sqrt (1 + z ^ 2) := Real.sqrt_pos.2 hpos
  have hsq : Real.sqrt (1 + z ^ 2) ^ 2 = 1 + z ^ 2 := Real.sq_sqrt hpos.le
  have h1 : HasDerivAt (fun z : ℝ => 1 + z ^ 2) (2 * z) z := by
    simpa using ((hasDerivAt_id z).pow 2).const_add 1
  have h2 := (hasDerivAt_id z).div (h1.sqrt hpos.ne') hr.ne'
  have he : (1 * Real.sqrt (1 + z ^ 2) - id z * (2 * z / (2 * Real.sqrt (1 + z ^ 2)))) /
      Real.sqrt (1 + z ^ 2) ^ 2 = 1 / Real.sqrt (1 + z ^ 2) ^ 3 := by
    simp only [id]
    field_simp
    nlinarith [hsq]
  rw [← he]
  exact h2

/-- The derivative of `boxTanh` is positive. -/
theorem deriv_boxTanh_pos (z : ℝ) : 0 < deriv boxTanh z := by
  rw [(hasDerivAt_boxTanh z).deriv]
  have hr : 0 < Real.sqrt (1 + z ^ 2) := Real.sqrt_pos.2 (one_add_sq_pos z)
  positivity

/-- `boxTanh` is strictly increasing. -/
theorem strictMono_boxTanh : StrictMono boxTanh :=
  strictMono_of_deriv_pos deriv_boxTanh_pos

/-- `boxTanh` takes its values in `(-1, 1)`. -/
theorem abs_boxTanh_lt_one (z : ℝ) : |boxTanh z| < 1 := by
  have hr : 0 < Real.sqrt (1 + z ^ 2) := Real.sqrt_pos.2 (one_add_sq_pos z)
  rw [boxTanh, abs_div, abs_of_pos hr, div_lt_one hr]
  exact Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)

/-! ### The profile `boxSigmoid` -/

/-- `boxSigmoid` is smooth. -/
theorem contDiff_boxSigmoid : ContDiff ℝ ∞ boxSigmoid :=
  (contDiff_const.add contDiff_boxTanh).div_const 2

/-- The derivative of `boxSigmoid` is positive. -/
theorem deriv_boxSigmoid_pos (y : ℝ) : 0 < deriv boxSigmoid y := by
  have h : HasDerivAt boxSigmoid (deriv boxTanh y / 2) y :=
    (((contDiff_boxTanh.differentiable (by simp)) y).hasDerivAt.const_add 1).div_const 2
  rw [h.deriv]
  exact div_pos (deriv_boxTanh_pos y) two_pos

/-- `boxSigmoid` is strictly increasing. -/
theorem strictMono_boxSigmoid : StrictMono boxSigmoid :=
  strictMono_of_deriv_pos deriv_boxSigmoid_pos

/-- `boxSigmoid` takes its values in `(0, 1)`. -/
theorem boxSigmoid_mem_Ioo (y : ℝ) : boxSigmoid y ∈ Ioo (0 : ℝ) 1 := by
  have h := abs_lt.1 (abs_boxTanh_lt_one y)
  constructor <;> · rw [boxSigmoid]; linarith [h.1, h.2]

/-! ### The cut-off `boxCut` -/

/-- `boxCut` is smooth. -/
theorem contDiff_boxCut : ContDiff ℝ ∞ boxCut :=
  (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))).add
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

/-- `boxCut` is `1` near the left wall. -/
theorem boxCut_of_le {x : ℝ} (h : x ≤ 1 / 18) : boxCut x = 1 := by
  rw [boxCut, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- `boxCut` is `1` near the right wall. -/
theorem boxCut_of_ge {x : ℝ} (h : 17 / 18 ≤ x) : boxCut x = 1 := by
  rw [boxCut, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- `boxCut` is `0` away from the walls. -/
theorem boxCut_of_mem {x : ℝ} (h : x ∈ Icc (1 / 9 : ℝ) (8 / 9)) : boxCut x = 0 := by
  rw [boxCut, Real.smoothTransition.one_of_one_le (by linarith [h.1]),
    Real.smoothTransition.zero_of_nonpos (by linarith [h.2])]
  ring

/-- `boxCut` takes its values in `[0, 1]`. -/
theorem boxCut_mem_Icc (x : ℝ) : boxCut x ∈ Icc (0 : ℝ) 1 := by
  rcases le_or_gt (18 * x - 16) 0 with h | h
  · rw [boxCut, Real.smoothTransition.zero_of_nonpos h]
    constructor <;>
      linarith [Real.smoothTransition.nonneg (18 * x - 1),
        Real.smoothTransition.le_one (18 * x - 1)]
  · rw [boxCut, Real.smoothTransition.one_of_one_le (by linarith)]
    constructor <;>
      linarith [Real.smoothTransition.nonneg (18 * x - 16),
        Real.smoothTransition.le_one (18 * x - 16)]

end Skein.Bigon
