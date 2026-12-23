/-
A radial one-form with positive `α ∧ dα` that is differentiable only once.
-/
import Canon.Lemmas.Manifold3.RadialForm
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Tactic

/-!
# A radial form that is not smooth

The form `dz + g(s) (x dy - y dx)` with `g = 2 + (s - 1) |s - 1|` has `α ∧ dα > 0` and is not
twice differentiable along the cylinder `s = 1`.
-/

open scoped Manifold ContDiff
open Set Module Manifold

namespace Manifold3.RadialForm

/-- The function `u |u|` has derivative `2 |u|`. -/
theorem hasDerivAt_mul_abs (u : ℝ) : HasDerivAt (fun v : ℝ => v * |v|) (2 * |u|) u := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [abs_zero, mul_zero, zero_add, sub_zero, smul_zero]
    simpa using (Asymptotics.isBigO_refl (fun h : ℝ => h) (nhds 0)).mul_isLittleO
      ((Asymptotics.isLittleO_one_iff ℝ).2 (by simpa using (continuous_abs.tendsto (0 : ℝ))))
  · have := (hasDerivAt_id u).mul (hasDerivAt_abs hu)
    rcases lt_or_gt_of_ne hu with h | h
    · refine this.congr_deriv ?_
      simp [abs_of_neg h, h]
      ring
    · refine this.congr_deriv ?_
      simp [abs_of_pos h, h]
      ring

/-- The derivative of `2 + (s - 1) |s - 1|`. -/
theorem hasDerivAt_roughCoeff (s : ℝ) :
    HasDerivAt (fun s : ℝ => 2 + (s - 1) * |s - 1|) (2 * |s - 1|) s := by
  simpa using (((hasDerivAt_mul_abs (s - 1)).comp s ((hasDerivAt_id s).sub_const 1))).const_add 2

/-- `α ∧ dα` of the rough form is positive on every positive frame. -/
theorem wedge_roughForm_pos (x : Space3)
    (b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace 𝓘(ℝ, Space3) x))
    (hb : b.orientation = (Orientation.euclidean 3).toFun x) :
    0 < Manifold.wedgeOne 𝓘(ℝ, Space3) (ContinuousLinearMap.mul ℝ ℝ)
      (radialForm (fun _ => 1) fun s => 2 + (s - 1) * |s - 1|)
      (Manifold.extDeriv 𝓘(ℝ, Space3) (radialForm (fun _ => 1) fun s => 2 + (s - 1) * |s - 1|)) x
      (fun i => b (finCongr finrank_euclideanSpace_fin.symm i)) := by
  have hdet := (orientation_eq_euclidean_iff b x).1 hb
  rw [Matrix.det_fin_three] at hdet
  simp only [Matrix.of_apply] at hdet
  have hv : (fun i => b (finCongr finrank_euclideanSpace_fin.symm i)) =
      ![b (finCongr finrank_euclideanSpace_fin.symm 0),
        b (finCongr finrank_euclideanSpace_fin.symm 1),
        b (finCongr finrank_euclideanSpace_fin.symm 2)] := by
    funext i; fin_cases i <;> rfl
  rw [hv]
  have hpos : ∀ s : ℝ, 0 ≤ s → 0 < 2 * 1 * (2 + (s - 1) * |s - 1|) +
      2 * s * (1 * (2 * |s - 1|) - (2 + (s - 1) * |s - 1|) * 0) := fun s hs => by
    rcases abs_cases (s - 1) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> nlinarith
  refine lt_of_lt_of_eq (mul_pos (hpos _ (by positivity)) ?_)
    (wedge_radialForm x _ _ _ (hasDerivAt_const _ _) (hasDerivAt_roughCoeff _)).symm
  have key : ∀ u v w : Space3, 0 < u 0 * v 1 * w 2 - u 0 * w 1 * v 2 - v 0 * u 1 * w 2 +
      v 0 * w 1 * u 2 + w 0 * u 1 * v 2 - w 0 * v 1 * u 2 →
      0 < u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
        u 2 * (v 0 * w 1 - v 1 * w 0) := fun u v w h => lt_of_lt_of_eq h (by ring)
  exact key _ _ _ hdet

/-- The rough form is not smooth. -/
theorem not_isSmoothForm_roughForm :
    ¬ IsSmoothForm 𝓘(ℝ, Space3) (M := Space3)
      (radialForm (fun _ => 1) fun s => 2 + (s - 1) * |s - 1|) := fun h => by
  set u : Space3 := EuclideanSpace.single (1 : Fin 3) 1
  set e : Space3 := EuclideanSpace.single (0 : Fin 3) 1
  have hs : ContDiff ℝ 2 (radialForm (fun _ => 1) fun s => 2 + (s - 1) * |s - 1|) :=
    ((isSmoothForm_self_iff (V := ℝ) (k := 1) _).1 h).of_le (by norm_cast)
  set γ : ℝ → Space3 := fun t => Real.sqrt (1 + t) • e
  have hsq : ContDiffAt ℝ 2 (fun t : ℝ => Real.sqrt (1 + t)) 0 :=
    (contDiffAt_const.add contDiffAt_id).sqrt (by norm_num)
  have hF : ContDiffAt ℝ 2 (fun t => (ContinuousAlternatingMap.apply ℝ Space3 ℝ ![u])
      (radialForm (fun _ => 1) (fun s => 2 + (s - 1) * |s - 1|) (γ t)) / Real.sqrt (1 + t)) 0 :=
    (((ContinuousAlternatingMap.apply ℝ Space3 ℝ ![u]).contDiff.comp hs).contDiffAt.comp 0
      (hsq.smul contDiffAt_const)).div hsq (by norm_num)
  have heq : (fun t : ℝ => 2 + t * |t|) =ᶠ[nhds 0] fun t =>
      (ContinuousAlternatingMap.apply ℝ Space3 ℝ ![u])
        (radialForm (fun _ => 1) (fun s => 2 + (s - 1) * |s - 1|) (γ t)) / Real.sqrt (1 + t) := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
    have h1 : 0 < 1 + t := by linarith [mem_Ioi.1 ht]
    rw [eq_div_iff (Real.sqrt_pos.2 h1).ne']
    show _ = form _ _ ![u]
    simp [form_apply, radialCoeff, γ, u, e, Real.sq_sqrt h1.le]
  have hd : DifferentiableAt ℝ (deriv fun t : ℝ => 2 + t * |t|) 0 := by
    have h2 : ContDiffAt ℝ 2 (fun t : ℝ => 2 + t * |t|) 0 := hF.congr_of_eventuallyEq heq
    exact ((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const (1 : ℝ))
  rw [show deriv (fun t : ℝ => 2 + t * |t|) = fun t => 2 * |t| from
    funext fun t => ((hasDerivAt_mul_abs t).const_add 2).deriv] at hd
  exact not_differentiableAt_abs_zero (by simpa using hd.const_mul (2⁻¹ : ℝ))

end Manifold3.RadialForm
