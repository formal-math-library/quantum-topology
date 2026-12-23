/-
Following the direction of a curve of the upper half-plane that moves to the right.
-/
import Canon.Lemmas.Teichmuller.Moebius
import Canon.Teichmuller.HolonomyLift
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Curves of the upper half-plane that move to the right

The canonical lift of the holonomy along a closed curve is found by following the direction of
a lift of the curve to the upper half-plane (`Teichmuller.IsTangentLift`).  When the velocity of
the lift has a positive real part at every time, its argument is a continuous function with
values between `-π / 2` and `π / 2`, and the matrices that carry the point `i`, with the
direction of the positive real axis, to the points of the curve with their directions form a
continuous path.  So if the curve ends at the translate by `b` of its starting point, with the
same velocity, following its direction gives the matrix of the translation by `b`, and not its
opposite.

## Main statements

* `Teichmuller.frameMatrix`: the matrix that carries the point `i` with the direction of the
  positive real axis to a given point with a given direction.
* `Teichmuller.isTangentLift_of_re_deriv_pos`: following the direction of a continuously
  differentiable curve that moves to the right, from a point to its translate by `b`, gives the
  translation matrix `trans b`.
* `Teichmuller.stepCurve`, `Teichmuller.contDiff_stepCurve`: the curve that runs through the
  translates of one arc is continuously differentiable when the arc has the same velocity at its
  two ends.
-/

open UpperHalfPlane Topology
open scoped MatrixGroups

namespace Teichmuller

/-- The matrix that carries the point `i`, with the direction of the positive real axis, to the
point `z` with the direction of the non-zero vector `v`: a rotation about `i`, followed by a
dilation and a translation. -/
noncomputable def frameMatrix (z : ℍ) (v : ℂ) : SL(2, ℝ) :=
  trans z.re * dil (Real.log z.im / 2) * rot (Complex.arg v / 2)

/-- The matrix of a point and a direction carries the point `i` to this point. -/
theorem frameMatrix_smul_I (z : ℍ) (v : ℂ) : frameMatrix z v • UpperHalfPlane.I = z := by
  apply UpperHalfPlane.ext
  rw [frameMatrix, mul_smul, mul_smul, rot_smul_I, trans_smul_coe, dil_smul_coe,
    UpperHalfPlane.coe_I]
  have h : Real.exp (2 * (Real.log z.im / 2)) = z.im := by
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), Real.exp_log z.im_pos]
  rw [h]
  apply Complex.ext <;> simp

/-- The derivative at `i` of the matrix of the point `z` and the direction `v` is a positive
multiple of `v`: the square of the denominator of the matrix at `i`, times `Im z * v`, is the
norm of `v`. -/
theorem frameMatrix_denom_sq (z : ℍ) (v : ℂ) :
    (((frameMatrix z v 1 0 : ℝ) : ℂ) * Complex.I + ((frameMatrix z v 1 1 : ℝ) : ℂ)) ^ 2 *
      ((z.im : ℂ) * v) = (‖v‖ : ℂ) := by
  have e10 : frameMatrix z v 1 0 =
      -(Real.exp (-(Real.log z.im / 2)) * Real.sin (Complex.arg v / 2)) := by
    simp [frameMatrix, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      trans_apply, dil_apply, rot_apply]
  have e11 : frameMatrix z v 1 1 =
      Real.exp (-(Real.log z.im / 2)) * Real.cos (Complex.arg v / 2) := by
    simp [frameMatrix, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      trans_apply, dil_apply, rot_apply]
  have hy : Real.exp (-(Real.log z.im / 2)) ^ 2 * z.im = 1 := by
    rw [← Real.exp_nat_mul]
    have : ((2 : ℕ) : ℝ) * -(Real.log z.im / 2) = -Real.log z.im := by push_cast; ring
    rw [this, Real.exp_neg, Real.exp_log z.im_pos, inv_mul_cancel₀ z.im_pos.ne']
  have hrot : ((Real.cos (Complex.arg v / 2) : ℂ) -
      (Real.sin (Complex.arg v / 2) : ℂ) * Complex.I) ^ 2 *
        Complex.exp (Complex.arg v * Complex.I) = 1 := by
    have h1 : (Real.cos (Complex.arg v / 2) : ℂ) -
        (Real.sin (Complex.arg v / 2) : ℂ) * Complex.I =
          Complex.exp (-((Complex.arg v / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
        Complex.ofReal_sin]
      ring
    rw [h1, ← Complex.exp_nat_mul, ← Complex.exp_add]
    convert Complex.exp_zero using 2
    push_cast
    ring
  have hv := Complex.norm_mul_exp_arg_mul_I v
  rw [e10, e11, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_mul]
  have hy' : (Real.exp (-(Real.log z.im / 2)) : ℂ) ^ 2 * (z.im : ℂ) = 1 := by exact_mod_cast hy
  calc (-((Real.exp (-(Real.log z.im / 2)) : ℂ) * (Real.sin (Complex.arg v / 2) : ℂ)) *
          Complex.I +
        (Real.exp (-(Real.log z.im / 2)) : ℂ) * (Real.cos (Complex.arg v / 2) : ℂ)) ^ 2 *
        ((z.im : ℂ) * v)
      = ((Real.exp (-(Real.log z.im / 2)) : ℂ) ^ 2 * (z.im : ℂ)) *
          (((Real.cos (Complex.arg v / 2) : ℂ) -
            (Real.sin (Complex.arg v / 2) : ℂ) * Complex.I) ^ 2 * v) := by ring
    _ = ((Real.cos (Complex.arg v / 2) : ℂ) -
          (Real.sin (Complex.arg v / 2) : ℂ) * Complex.I) ^ 2 *
            ((‖v‖ : ℂ) * Complex.exp (Complex.arg v * Complex.I)) := by rw [hy', one_mul, hv]
    _ = (‖v‖ : ℂ) := by
        rw [mul_left_comm, hrot, mul_one]

/-- The algebra behind `isTangentLift_of_re_deriv_pos`: from the derivatives at `i` of the
matrices of two frames, the direction at the first frame is a positive multiple of the image of
the direction at the second by the derivative of the quotient of the two matrices. -/
theorem tangent_frame_aux (A B D d0 dt : ℂ) (y0 yt n0 nt : ℝ) (hy0 : 0 < y0) (hnt : 0 < nt)
    (hi : B * D = 1) (E1 : A ^ 2 * ((yt : ℂ) * dt) = nt)
    (E2 : D ^ 2 * ((y0 : ℂ) * d0) = n0) :
    d0 = ((n0 * yt / (y0 * nt) : ℝ) : ℂ) * (A * B) ^ 2 * dt := by
  have hD : D ≠ 0 := right_ne_zero_of_mul_eq_one hi
  have hB : B = D⁻¹ := eq_inv_of_mul_eq_one_left hi
  subst hB
  have hy0' : (y0 : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
  have hnt' : (nt : ℂ) ≠ 0 := by exact_mod_cast hnt.ne'
  push_cast
  field_simp
  linear_combination (nt : ℂ) * E2 - (n0 : ℂ) * E1

/-- The translation by `b` adds `b` to the abscissa. -/
theorem trans_smul_re (b : ℝ) (z : ℍ) : (trans b • z).re = z.re + b := by
  have h := congrArg Complex.re (trans_smul_coe b z)
  simpa using h

/-- A translation does not change the height. -/
theorem trans_smul_im (b : ℝ) (z : ℍ) : (trans b • z).im = z.im := by
  have h := congrArg Complex.im (trans_smul_coe b z)
  simpa using h

/-- A continuously differentiable curve of the upper half-plane whose velocity points to the
right at every time, and which at time `1` is at the translate by `b` of its position at time
`0`, with the same velocity: following its direction gives the matrix of the translation by
`b`. -/
theorem isTangentLift_of_re_deriv_pos (c : ℝ → ℍ) (hc : ContDiff ℝ 1 fun t => (c t : ℂ))
    (hpos : ∀ t, 0 < (deriv (fun s => (c s : ℂ)) t).re) (b : ℝ) (h1 : c 1 = trans b • c 0)
    (hd : deriv (fun s => (c s : ℂ)) 1 = deriv (fun s => (c s : ℂ)) 0) :
    IsTangentLift c (trans b) := by
  have hdc : Continuous fun t => deriv (fun s => (c s : ℂ)) t := hc.continuous_deriv le_rfl
  have hcc : Continuous fun t => (c t : ℂ) := hc.continuous
  have hdiff : Differentiable ℝ fun t => (c t : ℂ) := hc.differentiable (by norm_num)
  have hN : Continuous fun t => frameMatrix (c t) (deriv (fun s => (c s : ℂ)) t) := by
    have k1 : Continuous fun t => (c t).re := Complex.continuous_re.comp hcc
    have k2 : Continuous fun t => Real.log (c t).im / 2 :=
      ((Complex.continuous_im.comp hcc).log fun t => (c t).im_pos.ne').div_const 2
    have k3 : Continuous fun t => Complex.arg (deriv (fun s => (c s : ℂ)) t) / 2 := by
      refine Continuous.div_const ?_ 2
      rw [continuous_iff_continuousAt]
      intro t
      exact (Complex.continuousAt_arg (Or.inl (hpos t))).comp hdc.continuousAt
    exact ((continuous_trans.comp k1).mul (continuous_dil.comp k2)).mul (continuous_rot.comp k3)
  have hne : ∀ t, deriv (fun s => (c s : ℂ)) t ≠ 0 := fun t h => by
    have := hpos t
    rw [h] at this
    simp at this
  refine ⟨fun t => frameMatrix (c t) (deriv (fun s => (c s : ℂ)) t) *
      (frameMatrix (c 0) (deriv (fun s => (c s : ℂ)) 0))⁻¹, hN.mul continuous_const, by simp, ?_,
    fun t _ => ⟨?_, ?_⟩⟩
  · have e : frameMatrix (c 1) (deriv (fun s => (c s : ℂ)) 1) =
        trans b * frameMatrix (c 0) (deriv (fun s => (c s : ℂ)) 0) := by
      rw [hd, h1, frameMatrix, frameMatrix, trans_smul_re, trans_smul_im, add_comm, trans_add,
        mul_assoc, mul_assoc, mul_assoc]
    beta_reduce
    rw [e, mul_inv_cancel_right]
  · beta_reduce
    rw [mul_smul]
    nth_rw 2 [← frameMatrix_smul_I (c 0) (deriv (fun s => (c s : ℂ)) 0)]
    rw [inv_smul_smul, frameMatrix_smul_I]
  · have hinv : (frameMatrix (c 0) (deriv (fun s => (c s : ℂ)) 0))⁻¹ • c 0 =
        UpperHalfPlane.I := by
      nth_rw 2 [← frameMatrix_smul_I (c 0) (deriv (fun s => (c s : ℂ)) 0)]
      rw [inv_smul_smul]
    have hden := sl2_denom_mul (frameMatrix (c t) (deriv (fun s => (c s : ℂ)) t))
      (frameMatrix (c 0) (deriv (fun s => (c s : ℂ)) 0))⁻¹ (c 0)
    rw [hinv, UpperHalfPlane.coe_I] at hden
    have hi := sl2_denom_inv (frameMatrix (c 0) (deriv (fun s => (c s : ℂ)) 0)) UpperHalfPlane.I
    rw [frameMatrix_smul_I, UpperHalfPlane.coe_I] at hi
    have E1 := frameMatrix_denom_sq (c t) (deriv (fun s => (c s : ℂ)) t)
    have E2 := frameMatrix_denom_sq (c 0) (deriv (fun s => (c s : ℂ)) 0)
    refine ⟨‖deriv (fun s => (c s : ℂ)) 0‖ * (c t).im /
      ((c 0).im * ‖deriv (fun s => (c s : ℂ)) t‖), ?_, ?_⟩
    · have n0 := norm_pos_iff.2 (hne 0)
      have nt := norm_pos_iff.2 (hne t)
      have y0 := (c 0).im_pos
      have yt := (c t).im_pos
      positivity
    · beta_reduce
      rw [deriv_sl2_smul_eq_iff _ c (hdiff 0), hden]
      exact tangent_frame_aux _ _ _ _ _ _ _ _ _ (c 0).im_pos (norm_pos_iff.2 (hne t)) hi E1 E2

/-! ### The curve made of the translates of an arc -/

open Set

/-- The curve that runs through `f` on each unit interval and moves by `b` from one interval to
the next: at the time `s` it is at `⌊s⌋ * b + f (s - ⌊s⌋)`. -/
noncomputable def stepCurve (f : ℝ → ℂ) (b : ℂ) (s : ℝ) : ℂ :=
  (⌊s⌋ : ℂ) * b + f (Int.fract s)

/-- On the unit interval from the integer `n`, both ends included, the curve is the translate by
`n * b` of the arc, when the arc ends at the translate by `b` of its starting point. -/
theorem stepCurve_of_mem (f : ℝ → ℂ) {b : ℂ} (h1 : f 1 = f 0 + b) (n : ℤ) {s : ℝ}
    (hs : s ∈ Icc (n : ℝ) (n + 1)) : stepCurve f b s = (n : ℂ) * b + f (s - n) := by
  rcases hs.2.lt_or_eq with h | h
  · have hfl : ⌊s⌋ = n := Int.floor_eq_iff.2 ⟨hs.1, h⟩
    rw [stepCurve, Int.fract, hfl]
  · have hfl : ⌊s⌋ = n + 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    have e : s - n = 1 := by linarith
    rw [stepCurve, Int.fract, hfl, e, h1]
    have e' : s - ((n + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
    rw [e']
    push_cast
    ring

/-- One unit of time later the curve is at the translate by `b`. -/
theorem stepCurve_add_one (f : ℝ → ℂ) (b : ℂ) (s : ℝ) :
    stepCurve f b (s + 1) = stepCurve f b s + b := by
  rw [stepCurve, stepCurve, Int.floor_add_one, Int.fract_add_one]
  push_cast
  ring

/-- If the arc has the derivative `f'` on the closed unit interval, ends at the translate by `b`
of its starting point and has the same velocity at its two ends, the curve made of its
translates is differentiable at every time, the integers included. -/
theorem hasDerivAt_stepCurve {f f' : ℝ → ℂ} {b : ℂ}
    (hf : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' u) u) (h1 : f 1 = f 0 + b) (h1' : f' 1 = f' 0)
    (s : ℝ) : HasDerivAt (stepCurve f b) (f' (Int.fract s)) s := by
  have key : ∀ (n : ℤ) (x : ℝ), x ∈ Icc (n : ℝ) (n + 1) →
      HasDerivAt (fun y : ℝ => (n : ℂ) * b + f (y - n)) (f' (x - n)) x := by
    intro n x hx
    have h := hf (x - n) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact (h.comp_sub_const x n).const_add _
  have h0 := Int.floor_le s
  have h2 := Int.lt_floor_add_one s
  rcases h0.lt_or_eq with h | h
  · -- interior of a unit interval
    have hev : stepCurve f b =ᶠ[𝓝 s] fun y : ℝ => (⌊s⌋ : ℂ) * b + f (y - ⌊s⌋) := by
      filter_upwards [Ioo_mem_nhds h h2] with y hy
      exact stepCurve_of_mem f h1 ⌊s⌋ ⟨hy.1.le, hy.2.le⟩
    exact (key ⌊s⌋ s ⟨h0, h2.le⟩).congr_of_eventuallyEq hev
  · -- an integer time
    obtain ⟨n, rfl⟩ : ∃ n : ℤ, s = n := ⟨⌊s⌋, h.symm⟩
    rw [Int.fract_intCast]
    have hr : HasDerivWithinAt (stepCurve f b) (f' 0) (Ici (n : ℝ)) n := by
      have hk := key n n ⟨le_rfl, by linarith⟩
      rw [sub_self] at hk
      refine hk.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
      · have : Iio ((n : ℝ) + 1) ∈ 𝓝 (n : ℝ) := Iio_mem_nhds (by linarith)
        filter_upwards [inter_mem_nhdsWithin (Ici (n : ℝ)) this] with y hy
        exact stepCurve_of_mem f h1 n ⟨hy.1, hy.2.out.le⟩
      · exact stepCurve_of_mem f h1 n ⟨le_rfl, by linarith⟩
    have hl : HasDerivWithinAt (stepCurve f b) (f' 0) (Iic (n : ℝ)) n := by
      have hmem : (n : ℝ) ∈ Icc (((n - 1 : ℤ) : ℝ)) (((n - 1 : ℤ) : ℝ) + 1) := by
        push_cast
        constructor <;> linarith
      have hk := key (n - 1) n hmem
      have e : (n : ℝ) - ((n - 1 : ℤ) : ℝ) = 1 := by push_cast; ring
      rw [e, h1'] at hk
      refine hk.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
      · have : Ioi ((n : ℝ) - 1) ∈ 𝓝 (n : ℝ) := Ioi_mem_nhds (by linarith)
        filter_upwards [inter_mem_nhdsWithin (Iic (n : ℝ)) this] with y hy
        refine stepCurve_of_mem f h1 (n - 1) ⟨?_, ?_⟩
        · push_cast; linarith [hy.2.out]
        · push_cast; linarith [hy.1.out]
      · exact stepCurve_of_mem f h1 (n - 1) hmem
    have hu := hl.union hr
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu

/-- If the arc has a continuous derivative on the closed unit interval, ends at the translate by
`b` of its starting point and has the same velocity at its two ends, the curve made of its
translates is continuously differentiable. -/
theorem contDiff_stepCurve {f f' : ℝ → ℂ} {b : ℂ}
    (hf : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' u) u) (hf' : ContinuousOn f' (Icc 0 1))
    (h1 : f 1 = f 0 + b) (h1' : f' 1 = f' 0) : ContDiff ℝ 1 (stepCurve f b) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (hasDerivAt_stepCurve hf h1 h1' s).differentiableAt, ?_⟩
  have e : deriv (stepCurve f b) = f' ∘ Int.fract := by
    funext s
    exact (hasDerivAt_stepCurve hf h1 h1' s).deriv
  rw [e]
  exact hf'.comp_fract'' h1'.symm

end Teichmuller
