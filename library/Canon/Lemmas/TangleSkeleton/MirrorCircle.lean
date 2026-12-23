/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Kontsevich.RoundArcs

/-!
# The round circle seen in a mirror

`Kontsevich.RoundUnknot.mirrorCircT` is the round circle `circT` reflected in the line `x = 2`:
the same image, run the other way round.

## Main results

* `Kontsevich.RoundUnknot.circle_projection`: the pictures of the two circles.
-/

noncomputable section

open Set Real Function
open scoped ContDiff

namespace Kontsevich.RoundUnknot

/-- The point `(2 - re z, 0, 2 + im z)`. -/
def vmirror (z : Circle) : EuclideanSpace ℝ (Fin 3) := !₂[2 - (z : ℂ).re, 0, 2 + (z : ℂ).im]

/-- The derivative of the mirrored circle at the angle `θ`. -/
theorem hasDerivAt_vmirror_exp (θ : ℝ) :
    HasDerivAt (fun t => vmirror (Circle.exp t)) !₂[sin θ, 0, cos θ] θ := by
  have e : (fun t => vmirror (Circle.exp t)) = fun t => !₂[2 - cos t, 0, 2 + sin t] := by
    funext t
    simp only [vmirror, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [e]
  exact (hasDerivAt_vec ((hasDerivAt_cos θ).const_sub 2) (hasDerivAt_const θ (0 : ℝ))
    ((hasDerivAt_sin θ).const_add 2)).congr_deriv (by rw [neg_neg])

/-- The mirrored circle in the box `4 × 5`. -/
def mirrorCircT : Tangle (TangleSkeleton.ofLink 1) where
  width := 4
  height := 5
  width_pos := by norm_num
  height_pos := by norm_num
  circ _ := vmirror
  arc j := j.elim0
  circ_contDiff _ := by
    show ContDiff ℝ ∞ fun t => vmirror (Circle.exp t)
    simp only [vmirror, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    exact contDiff_vec (by fun_prop) contDiff_const (by fun_prop)
  arc_contDiff j := j.elim0
  circ_deriv_ne_zero _ t := by
    intro h
    rw [(hasDerivAt_vmirror_exp t).deriv] at h
    have h0 : sin t = 0 := congrArg (· 0) h
    have h2 : cos t = 0 := congrArg (· 2) h
    simpa [h0, h2] using sin_sq_add_cos_sq t
  arc_deriv_ne_zero j := j.elim0
  injective := by
    rintro (⟨i, z⟩ | ⟨j, _⟩) (⟨i', z'⟩ | ⟨j', _⟩) hq
    · have h0 := congrArg (· 0) hq
      have h2 := congrArg (· 2) hq
      simp only [Sum.elim_inl, vmirror, vec_zero, vec_two, sub_right_inj, add_right_inj] at h0 h2
      rw [Subsingleton.elim (α := Fin 1) i i', Circle.ext (Complex.ext h0 h2)]
    · exact j'.elim0
    · exact j.elim0
    · exact j.elim0
  topX k := k.elim0
  bottomX k := k.elim0
  topX_strictMono k := k.elim0
  bottomX_strictMono k := k.elim0
  topX_mem k := k.elim0
  bottomX_mem k := k.elim0
  arc_end j := j.elim0
  circ_mem _ z := by
    rw [← Circle.exp_arg z]
    simp only [vmirror, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    refine ⟨⟨?_, ?_⟩, ⟨by norm_num [vec_one], by norm_num [vec_one]⟩, ⟨?_, ?_⟩⟩
    · show 0 < 2 - cos _; linarith [cos_le_one (Complex.arg z)]
    · show 2 - cos _ < 4; linarith [neg_one_le_cos (Complex.arg z)]
    · show 0 < 2 + sin _; linarith [neg_one_le_sin (Complex.arg z)]
    · show 2 + sin _ < 5; linarith [sin_le_one (Complex.arg z)]
  arc_mem j := j.elim0

/-- The mirrored circle lies in the plane of the diagram, and so do its velocities. -/
theorem mirrorCircT_flat :
    (∀ p, mirrorCircT.toFun p 1 = 0) ∧
      ∀ i t, deriv (fun t => mirrorCircT.circ i (Circle.exp t)) t 1 = 0 := by
  refine ⟨?_, fun i t => ?_⟩
  · rintro (⟨i, z⟩ | ⟨j, _⟩)
    · rfl
    · exact j.elim0
  · show deriv (fun t => vmirror (Circle.exp t)) t 1 = 0
    rw [(hasDerivAt_vmirror_exp t).deriv]; rfl

/-- The projections of the two circles at the angle `θ`. -/
theorem circle_projection (i : Fin 1) (θ : ℝ) :
    circT.projection (.inl (i, Circle.exp θ)) = (2 + cos θ, 2 + sin θ) ∧
      mirrorCircT.projection (.inl (i, Circle.exp θ)) = (2 - cos θ, 2 + sin θ) := by
  constructor
  · show (vcirc (Circle.exp θ) 0, vcirc (Circle.exp θ) 2) = _
    rw [vcirc_exp]; rfl
  · show (vmirror (Circle.exp θ) 0, vmirror (Circle.exp θ) 2) = _
    simp only [vmirror, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rfl

end Kontsevich.RoundUnknot
