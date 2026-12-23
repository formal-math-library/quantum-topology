/-
The unit normal part of a framing vector with respect to a velocity.
-/
import Canon.Lemmas.RibbonGraph.Det3
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The unit normal part of a framing vector

When a ribbon is moved by a map of space, its framing vectors are moved by the derivative of the
map. The figure of a diagram keeps a framing vector only up to positive multiples and multiples
of the velocity, so the moved framing may be replaced by its part normal to the velocity, of
length one. This file sets up that normalisation for vectors of `ℝ × ℝ × ℝ`.

## Main definitions

* `RibbonGraphB.dot3`: the dot product of space, written out.
* `RibbonGraphB.normalPart v ν`: the vector `(v ⬝ v) ν - (ν ⬝ v) v`, a positive multiple of the
  part of `ν` normal to `v` (no division).
* `RibbonGraphB.imageFrame v ν g`: the vector `normalPart v ν` divided by the square root of
  its square plus `g`; for `g = 0` it is the unit normal part of `ν`.
* `RibbonGraphB.endGap`: a smooth function on the line that vanishes exactly on `[0, 1]` and is
  positive elsewhere.
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace RibbonGraphB

/-- The dot product of two vectors of space. -/
def dot3 (u v : ℝ × ℝ × ℝ) : ℝ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- The dot product of two vectors of space is symmetric. -/
theorem dot3_comm (u v : ℝ × ℝ × ℝ) : dot3 u v = dot3 v u := by
  simp only [dot3]
  ring

/-- The dot product of a vector with itself is nonnegative. -/
theorem dot3_self_nonneg (v : ℝ × ℝ × ℝ) : 0 ≤ dot3 v v := by
  simp only [dot3]
  nlinarith [mul_self_nonneg v.1, mul_self_nonneg v.2.1, mul_self_nonneg v.2.2]

/-- The dot product of a vector with itself vanishes if and only if the vector is zero. -/
theorem dot3_self_eq_zero {v : ℝ × ℝ × ℝ} : dot3 v v = 0 ↔ v = 0 := by
  constructor
  · intro h
    simp only [dot3] at h
    have e1 := mul_self_nonneg v.1
    have e2 := mul_self_nonneg v.2.1
    have e3 := mul_self_nonneg v.2.2
    have h1 : v.1 = 0 := by nlinarith
    have h2 : v.2.1 = 0 := by nlinarith
    have h3 : v.2.2 = 0 := by nlinarith
    exact Prod.ext h1 (Prod.ext h2 h3)
  · rintro rfl
    simp [dot3]

/-- The dot product of a nonzero vector with itself is positive. -/
theorem dot3_self_pos {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) : 0 < dot3 v v :=
  lt_of_le_of_ne (dot3_self_nonneg v) fun h => hv (dot3_self_eq_zero.1 h.symm)

/-- The vector `(v ⬝ v) ν - (ν ⬝ v) v`: the part of `ν` normal to `v`, multiplied by the square
of `v`. -/
def normalPart (v ν : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  dot3 v v • ν - dot3 ν v • v

/-- The normal part of a vector that is independent of the velocity does not vanish. -/
theorem normalPart_ne_zero {v ν : ℝ × ℝ × ℝ} (h : LinearIndependent ℝ ![v, ν]) :
    normalPart v ν ≠ 0 := by
  intro h0
  have h1 := LinearIndependent.pair_iff.1 h (-dot3 ν v) (dot3 v v) (by
    rw [normalPart] at h0
    rw [neg_smul, neg_add_eq_sub]
    exact h0)
  have hv : v ≠ 0 := h.ne_zero 0
  exact (dot3_self_pos hv).ne' h1.2

/-- The normal part of a vector that is independent of the velocity has a positive square. -/
theorem dot3_normalPart_self_pos {v ν : ℝ × ℝ × ℝ} (h : LinearIndependent ℝ ![v, ν]) :
    0 < dot3 (normalPart v ν) (normalPart v ν) :=
  dot3_self_pos (normalPart_ne_zero h)

/-- The determinant of two vectors with the normal part of a vector `ν` with respect to a
combination of the two is a multiple of their determinant with `ν`. -/
theorem det3_normalPart (a b ν : ℝ × ℝ × ℝ) (x y : ℝ) :
    det3 a b (normalPart (x • a + y • b) ν) =
      dot3 (x • a + y • b) (x • a + y • b) * det3 a b ν := by
  rw [normalPart, sub_eq_add_neg, ← neg_smul, det3_add_right, det3_smul_right, det3_smul_right,
    det3_combination, mul_zero, add_zero]

/-- The normal part of `ν` with respect to `v`, divided by the square root of its square plus
`g`. For `g = 0` and `ν` independent of `v` this is the vector of length one in the plane of
`v` and `ν` that is normal to `v` and on the side of `ν`. -/
def imageFrame (v ν : ℝ × ℝ × ℝ) (g : ℝ) : ℝ × ℝ × ℝ :=
  (Real.sqrt (dot3 (normalPart v ν) (normalPart v ν) + g))⁻¹ • normalPart v ν

/-- The scalar of `imageFrame` is positive. -/
theorem inv_sqrt_pos {v ν : ℝ × ℝ × ℝ} (h : LinearIndependent ℝ ![v, ν]) :
    0 < (Real.sqrt (dot3 (normalPart v ν) (normalPart v ν) + 0))⁻¹ := by
  rw [add_zero]
  exact inv_pos.2 (Real.sqrt_pos.2 (dot3_normalPart_self_pos h))

/-- The unit normal part of `ν` is a positive multiple of `ν` plus a multiple of `v`. -/
theorem imageFrame_eq_smul_add {v ν : ℝ × ℝ × ℝ} (h : LinearIndependent ℝ ![v, ν]) :
    ∃ β : ℝ, 0 < β ∧ ∃ γ : ℝ, imageFrame v ν 0 = β • ν + γ • v := by
  refine ⟨(Real.sqrt (dot3 (normalPart v ν) (normalPart v ν) + 0))⁻¹ * dot3 v v,
    mul_pos (inv_sqrt_pos h) (dot3_self_pos (h.ne_zero 0)),
    -((Real.sqrt (dot3 (normalPart v ν) (normalPart v ν) + 0))⁻¹ * dot3 ν v), ?_⟩
  rw [imageFrame, normalPart, smul_sub, smul_smul, smul_smul, neg_smul, sub_eq_add_neg]

/-- The velocity and the unit normal part of a vector independent of it are independent. -/
theorem linearIndependent_imageFrame {v ν : ℝ × ℝ × ℝ} (h : LinearIndependent ℝ ![v, ν]) :
    LinearIndependent ℝ ![v, imageFrame v ν 0] := by
  obtain ⟨β, hβ, γ, hγ⟩ := imageFrame_eq_smul_add h
  rw [hγ]
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h1 := LinearIndependent.pair_iff.1 h (a + b * γ) (b * β) (by
    rw [add_smul, mul_smul, mul_smul, ← hab, smul_add]
    abel)
  have hb : b = 0 := (mul_eq_zero.1 h1.2).resolve_right hβ.ne'
  refine ⟨?_, hb⟩
  have := h1.1
  rw [hb, zero_mul, add_zero] at this
  exact this

/-- The unit normal part of a vector `(b, 0, c)` with `b > 0`, with respect to a vertical
velocity, is the first coordinate vector. -/
theorem imageFrame_of_vertical {x b c : ℝ} (hx : x ≠ 0) (hb : 0 < b) :
    imageFrame (0, 0, x) (b, 0, c) 0 = (1, 0, 0) := by
  have hw : normalPart (0, 0, x) (b, 0, c) = (x * x * b, 0, 0) := by
    simp only [normalPart, dot3, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · simp
    · simp only [mul_zero, zero_add, add_zero]
      ring
  have hpos : 0 < x * x * b := mul_pos (mul_self_pos.2 hx) hb
  rw [imageFrame, hw]
  have hd : dot3 (x * x * b, 0, 0) (x * x * b, 0, 0) + 0 = (x * x * b) * (x * x * b) := by
    simp [dot3]
  rw [hd, Real.sqrt_mul_self hpos.le]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.smul_fst, smul_eq_mul]
    exact inv_mul_cancel₀ hpos.ne'
  · simp
  · simp

/-- The determinant of two vectors with the unit normal part of a vector `ν`, taken with respect
to a non-zero combination of the two, has the sign of their determinant with `ν`. -/
theorem det3_imageFrame_pos {a b ν : ℝ × ℝ × ℝ} {x y : ℝ} (hv : x • a + y • b ≠ 0) {g : ℝ}
    (hg : 0 < dot3 (normalPart (x • a + y • b) ν) (normalPart (x • a + y • b) ν) + g)
    (h : 0 < det3 a b ν) : 0 < det3 a b (imageFrame (x • a + y • b) ν g) := by
  rw [imageFrame, det3_smul_right, det3_normalPart]
  exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 hg)) (mul_pos (dot3_self_pos hv) h)

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If the maps `u` and `v` into space are of class `C^n` at a point, then so is their dot product
`y ↦ dot3 (u y) (v y)`. -/
theorem contDiffAt_dot3 {u v : E → ℝ × ℝ × ℝ} {x : E} {n : WithTop ℕ∞}
    (hu : ContDiffAt ℝ n u x) (hv : ContDiffAt ℝ n v x) :
    ContDiffAt ℝ n (fun y => dot3 (u y) (v y)) x := by
  unfold dot3
  exact ((hu.fst.mul hv.fst).add (hu.snd.fst.mul hv.snd.fst)).add (hu.snd.snd.mul hv.snd.snd)

/-- If the maps `v` and `ν` into space are of class `C^n` at a point, then so is the normal part `y
↦ normalPart (v y) (ν y)`. -/
theorem contDiffAt_normalPart {v ν : E → ℝ × ℝ × ℝ} {x : E} {n : WithTop ℕ∞}
    (hv : ContDiffAt ℝ n v x) (hν : ContDiffAt ℝ n ν x) :
    ContDiffAt ℝ n (fun y => normalPart (v y) (ν y)) x := by
  unfold normalPart
  exact ((contDiffAt_dot3 hv hv).smul hν).sub ((contDiffAt_dot3 hν hv).smul hv)

/-- The vector `imageFrame v ν g` depends smoothly on parameters where the square of the normal
part plus `g` is positive. -/
theorem contDiffAt_imageFrame {v ν : E → ℝ × ℝ × ℝ} {g : E → ℝ} {x : E} {n : WithTop ℕ∞}
    (hv : ContDiffAt ℝ n v x) (hν : ContDiffAt ℝ n ν x) (hg : ContDiffAt ℝ n g x)
    (hpos : 0 < dot3 (normalPart (v x) (ν x)) (normalPart (v x) (ν x)) + g x) :
    ContDiffAt ℝ n (fun y => imageFrame (v y) (ν y) (g y)) x := by
  unfold imageFrame
  have hw := contDiffAt_normalPart hv hν
  have h1 : ContDiffAt ℝ n
      (fun y => dot3 (normalPart (v y) (ν y)) (normalPart (v y) (ν y)) + g y) x :=
    (contDiffAt_dot3 hw hw).add hg
  exact ((h1.sqrt hpos.ne').inv (Real.sqrt_pos.2 hpos).ne').smul hw

end Smooth

/-- A smooth function on the line that vanishes on `[0, 1]` and is positive elsewhere. -/
def endGap (s : ℝ) : ℝ :=
  expNegInvGlue (-s) + expNegInvGlue (s - 1)

/-- The function `endGap` vanishes on the interval `[0, 1]`. -/
theorem endGap_eq_zero {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : endGap s = 0 := by
  rw [endGap, expNegInvGlue.zero_of_nonpos (by linarith [hs.1]),
    expNegInvGlue.zero_of_nonpos (by linarith [hs.2]), add_zero]

/-- The function `endGap` is positive outside the interval `[0, 1]`. -/
theorem endGap_pos {s : ℝ} (hs : s ∉ Icc (0 : ℝ) 1) : 0 < endGap s := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hs
  rcases hs with hs | hs
  · exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos (by linarith))
      (expNegInvGlue.nonneg _)
  · exact add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg _)
      (expNegInvGlue.pos_of_pos (by linarith))

/-- The function `endGap` is smooth. -/
theorem contDiff_endGap : ContDiff ℝ ∞ endGap := by
  unfold endGap
  exact (expNegInvGlue.contDiff.comp contDiff_neg).add
    (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const))

end RibbonGraphB

end
