/-
A square in space rolled up into an upright cylinder.
-/
import Canon.RibbonGraph.Boundary
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A rolled up coupon

The square `(x, y) ↦ (1 / 2 + cos (2πx) / 4, 1 / 2 + sin (2πx) / 4, 1 / 3 + y / 3)` runs once
around an upright cylinder in the open cube: it is a smooth immersion, injective on the open
square, and it glues the sides `x = 0` and `x = 1` of the closed square.
-/

open Set
open scoped ContDiff

noncomputable section

namespace RibbonGraphB

/-- The square rolled up into an upright cylinder. -/
def rolledPlaque (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + 1 / 4 * Real.cos (2 * Real.pi * q.1), 1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * q.1),
    1 / 3 + 1 / 3 * q.2)

theorem contDiff_rolledPlaque : ContDiff ℝ ∞ rolledPlaque := by
  unfold rolledPlaque
  fun_prop

/-- The derivative of the rolled square at `q`, applied to `v`. -/
theorem fderiv_rolledPlaque (q v : ℝ × ℝ) :
    fderiv ℝ rolledPlaque q v = (-(Real.pi / 2 * Real.sin (2 * Real.pi * q.1)) * v.1,
      Real.pi / 2 * Real.cos (2 * Real.pi * q.1) * v.1, 1 / 3 * v.2) := by
  have hd : HasFDerivAt rolledPlaque (fderiv ℝ rolledPlaque q) (q + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact (contDiff_rolledPlaque.differentiable (by simp) q).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => q + s • v) v 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
    simpa using h
  have h1 : HasDerivAt (fun s : ℝ => rolledPlaque (q + s • v))
      (fderiv ℝ rolledPlaque q v) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => q + s • v) (0 : ℝ) hd hline
  have hx : HasDerivAt (fun s : ℝ => 2 * Real.pi * (q + s • v).1) (2 * Real.pi * v.1) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add q.1).const_mul (2 * Real.pi)
  have hy : HasDerivAt (fun s : ℝ => (q + s • v).2) v.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add q.2
  refine h1.unique (HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ ?_))
  · refine ((hx.cos.const_mul (1 / 4)).const_add (1 / 2)).congr_deriv ?_
    simp
    ring
  · refine ((hx.sin.const_mul (1 / 4)).const_add (1 / 2)).congr_deriv ?_
    simp
    ring
  · exact (hy.const_mul (1 / 3)).const_add (1 / 3)

theorem fderiv_rolledPlaque_injective (q : ℝ × ℝ) :
    Function.Injective (fderiv ℝ rolledPlaque q) := by
  refine (injective_iff_map_eq_zero (fderiv ℝ rolledPlaque q)).2 fun v hv => ?_
  rw [fderiv_rolledPlaque] at hv
  have h1 : -(Real.pi / 2 * Real.sin (2 * Real.pi * q.1)) * v.1 = 0 :=
    congrArg (fun z : ℝ × ℝ × ℝ => z.1) hv
  have h2 : Real.pi / 2 * Real.cos (2 * Real.pi * q.1) * v.1 = 0 :=
    congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) hv
  have h3 : (1 / 3 : ℝ) * v.2 = 0 := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hv
  refine Prod.ext ?_ (by simpa using h3)
  have h4 : Real.pi / 2 * v.1 = 0 := by
    linear_combination Real.cos (2 * Real.pi * q.1) * h2 - Real.sin (2 * Real.pi * q.1) * h1 -
      Real.pi / 2 * v.1 * Real.sin_sq_add_cos_sq (2 * Real.pi * q.1)
  exact (mul_eq_zero.1 h4).resolve_left (by positivity)

theorem rolledPlaque_injOn : InjOn rolledPlaque openSquare := by
  rintro ⟨s, y⟩ ⟨hs, -⟩ ⟨s', y'⟩ ⟨hs', -⟩ h
  simp only [rolledPlaque, Prod.mk.injEq] at h
  obtain ⟨hc, hsn, hy⟩ := h
  refine Prod.ext ?_ (by linarith : y = y')
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (by linarith : Real.cos (2 * Real.pi * s) = _)
      (by linarith : Real.sin (2 * Real.pi * s) = _))
  have hk' : s - s' = k :=
    mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) (by linarith)
  have hlo : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hs.1, hs'.2]
  have hhi : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hs.2, hs'.1]
  have hk0 : k = 0 := by
    have := Int.cast_lt.1 hlo
    have := Int.cast_lt.1 hhi
    omega
  rw [hk0, Int.cast_zero] at hk'
  exact sub_eq_zero.1 hk'

theorem rolledPlaque_mem_openCube {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    rolledPlaque q ∈ openCube := by
  obtain ⟨-, h2, h3⟩ := hq
  have h4 := Real.neg_one_le_cos (2 * Real.pi * q.1)
  have h5 := Real.cos_le_one (2 * Real.pi * q.1)
  have h6 := Real.neg_one_le_sin (2 * Real.pi * q.1)
  have h7 := Real.sin_le_one (2 * Real.pi * q.1)
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> simp only [rolledPlaque] <;> linarith

/-- The rolled square glues the two lower corners. -/
theorem rolledPlaque_zero_eq_one : rolledPlaque (0, 0) = rolledPlaque (1, 0) := by
  simp [rolledPlaque, Real.cos_two_pi, Real.sin_two_pi]

end RibbonGraphB
