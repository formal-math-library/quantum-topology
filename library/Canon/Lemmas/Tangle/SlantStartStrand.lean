/-
A strand between the two middle points of the bottom and top faces of the unit box that leaves
the vertical line at its initial point and runs along it in its second half.
-/
import Canon.Lemmas.Tangle.StrandExamples
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A strand that is vertical near one end only

The curve `t ↦ (1/2 + t ψ(t), 0, 1 - t)`, where `ψ` is a smooth function that is positive for
`t < 1/4` and zero from `1/4` on, descends from `(1/2, 0, 1)` to `(1/2, 0, 0)`.  It leaves the
vertical line through these two points at once and stays on it from the parameter `1/4` on.  It
is the interval of the tangle `TangleB.slantStartStrand`.
-/

open Set
open scoped ContDiff

namespace TangleB

/-- The horizontal displacement `t ψ(t)` of the strand `TangleB.slantStartCurve`, where
`ψ(t)` is the smooth transition function at `1 - 4 t`. -/
noncomputable def slantStartShift (t : ℝ) : ℝ :=
  t * Real.smoothTransition (1 - 4 * t)

/-- The displacement is smooth. -/
theorem slantStartShift_contDiff : ContDiff ℝ ∞ slantStartShift :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id)))

/-- The displacement vanishes from the parameter `1/4` on. -/
theorem slantStartShift_of_le {t : ℝ} (ht : 1 / 4 ≤ t) : slantStartShift t = 0 := by
  rw [slantStartShift, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- The displacement is positive between the parameters `0` and `1/4`. -/
theorem slantStartShift_pos {t : ℝ} (ht : 0 < t) (ht' : t < 1 / 4) : 0 < slantStartShift t :=
  mul_pos ht (Real.smoothTransition.pos_of_pos (by linarith))

/-- The displacement is at most `1/4` in absolute value on the unit interval. -/
theorem abs_slantStartShift_le {t : ℝ} (ht : 0 ≤ t) : |slantStartShift t| ≤ 1 / 4 := by
  rcases le_or_gt (1 / 4) t with h | h
  · rw [slantStartShift_of_le h]
    norm_num
  · have h0 := Real.smoothTransition.nonneg (1 - 4 * t)
    have h1 := Real.smoothTransition.le_one (1 - 4 * t)
    rw [slantStartShift, abs_of_nonneg (mul_nonneg ht h0)]
    nlinarith

/-- The curve `t ↦ (1/2 + t ψ(t), 0, 1 - t)`: it descends from `(1/2, 0, 1)` to `(1/2, 0, 0)`,
leaves the vertical line through these points at once and stays on it from the parameter `1/4`
on. -/
noncomputable def slantStartCurve (t : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + slantStartShift t, 0, 1 - t)

/-- The curve is smooth. -/
theorem slantStartCurve_contDiff : ContDiff ℝ ∞ slantStartCurve :=
  (contDiff_const.add slantStartShift_contDiff).prodMk
    (contDiff_const.prodMk (contDiff_const.sub contDiff_id))

/-- The curve is nowhere stationary: its height decreases at unit speed. -/
theorem deriv_slantStartCurve_ne_zero (t : ℝ) : deriv slantStartCurve t ≠ 0 := by
  have hx : HasDerivAt (fun s => 1 / 2 + slantStartShift s) (deriv slantStartShift t) t :=
    ((slantStartShift_contDiff.differentiable (by simp)) t).hasDerivAt.const_add _
  have h : HasDerivAt slantStartCurve (deriv slantStartShift t, 0, -1) t :=
    hx.prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk ((hasDerivAt_id t).const_sub 1))
  rw [h.deriv]
  intro h0
  have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
  norm_num at this

/-- The curve is injective. -/
theorem slantStartCurve_injective : Function.Injective slantStartCurve := by
  intro s t hst
  have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hst
  simp only [slantStartCurve] at hz
  linarith

/-- The tangle with a single strand, in the box of unit width and unit height, that runs from
`(1/2, 0, 1)` to `(1/2, 0, 0)`, leaves the vertical line through these points at once and runs
along it from the parameter `1/4` on. -/
noncomputable def slantStartStrand : TangleB 1 0 :=
  ofStrands 1 1 one_pos one_pos (fun _ : Fin 1 => slantStartCurve)
    (fun _ => slantStartCurve_contDiff)
    (fun _ t _ => deriv_slantStartCurve_ne_zero t)
    (fun i i' t _ t' _ hst => ⟨Subsingleton.elim i i', slantStartCurve_injective hst⟩)
    (fun _ t ht => by
      have h := abs_le.1 (abs_slantStartShift_le ht.1.le)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [slantStartCurve] <;> linarith [ht.1, ht.2])
    (fun _ => by
      refine ⟨?_, ?_, rfl, Or.inr ?_⟩ <;> norm_num [slantStartCurve, slantStartShift])
    (fun _ => by
      refine ⟨?_, ?_, rfl, Or.inl ?_⟩ <;>
        norm_num [slantStartCurve, slantStartShift_of_le (by norm_num : (1 : ℝ) / 4 ≤ 1)])

/-- The box of `TangleB.slantStartStrand` has unit width. -/
@[simp] theorem slantStartStrand_width : slantStartStrand.width = 1 := rfl

/-- The box of `TangleB.slantStartStrand` has unit height. -/
@[simp] theorem slantStartStrand_height : slantStartStrand.height = 1 := rfl

/-- The arc of `TangleB.slantStartStrand`. -/
theorem slantStartStrand_arc (i : Fin 1) (t : ℝ) :
    slantStartStrand.arc i t = (1 / 2 + slantStartShift t, 0, 1 - t) := rfl

/-- The arc of `TangleB.slantStartStrand` starts at `(1/2, 0, 1)`. -/
theorem slantStartStrand_arc_zero (i : Fin 1) : slantStartStrand.arc i 0 = (1 / 2, 0, 1) := by
  simp [slantStartStrand_arc, slantStartShift]

/-- From the parameter `1/4` on, the arc of `TangleB.slantStartStrand` descends along the
vertical line over `(1/2, 0)`. -/
theorem slantStartStrand_arc_of_le (i : Fin 1) {t : ℝ} (ht : 1 / 4 ≤ t) :
    slantStartStrand.arc i t = (1 / 2, 0, 1 - t) := by
  rw [slantStartStrand_arc, slantStartShift_of_le ht, add_zero]

end TangleB
