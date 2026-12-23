import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.Circles
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Discs of the circles of the pieces

The circle of a piece lies in the plane, also where it goes round a hole. So the cone on it from
the origin is a disc on the side of the surface where the function is not negative, and the circle
misses the rims of the holes, which are above the plane.

## Main results

* `Canon.SurgeryDiagram.exists_disc_pieceCurve`: the disc;
* `Canon.SurgeryDiagram.pieceCurve_height`: the height of the circle.
-/

noncomputable section

open Real (smoothTransition)
open Set Filter Function
open scoped ContDiff Topology

namespace Canon

/-- A loop spans the cone on it from the origin. -/
theorem exists_coneDisc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ → E}
    (hc : Continuous γ) (hp : Periodic γ 1) :
    ∃ D : ℂ → E, Continuous D ∧ (∀ z, ∃ s t : ℝ, D z = s • γ t) ∧
      ∀ t : ℝ, D (Complex.exp (2 * Real.pi * Complex.I * t)) = γ t := by
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hp' : Periodic (fun a => γ (a / (2 * Real.pi))) (2 * Real.pi) := fun a => by
    show γ _ = γ _
    rw [add_div, div_self hπ, hp]
  set Γ : Real.Angle → E := hp'.lift
  have hΓ : Continuous Γ := continuous_coinduced_dom.2 (hc.comp (by fun_prop))
  obtain ⟨C, hC⟩ := (hp.compact_of_continuous one_ne_zero hc).isBounded.exists_norm_le
  refine ⟨fun z => ‖z‖ • Γ (Complex.arg z), continuous_iff_continuousAt.2 fun z => ?_,
    fun z => ⟨_, _, rfl⟩, fun t => ?_⟩
  · rcases eq_or_ne z 0 with rfl | hz
    · rw [ContinuousAt, norm_zero, zero_smul]
      refine squeeze_zero_norm (a := fun w : ℂ => ‖w‖ * C) (fun w => ?_) ?_
      · rw [norm_smul, norm_norm]
        exact mul_le_mul_of_nonneg_left (hC _ ⟨_, rfl⟩) (norm_nonneg w)
      · simpa using (continuous_norm.tendsto (0 : ℂ)).mul_const C
    · exact continuous_norm.continuousAt.smul
        (hΓ.continuousAt.comp (Complex.continuousAt_arg_coe_angle hz))
  · have he : Complex.exp (2 * Real.pi * Complex.I * t) =
        Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
      push_cast
      ring_nf
    dsimp only
    rw [he, Complex.norm_exp_ofReal_mul_I, one_smul, Complex.arg_exp_mul_I,
      Real.Angle.coe_toIocMod]
    show hp'.lift ((2 * Real.pi * t : ℝ) : AddCircle (2 * Real.pi)) = γ t
    rw [Periodic.lift_coe, mul_div_cancel_left₀ t hπ]

namespace SurgeryDiagram

variable {n : ℕ} (w : BraidWord (n + 1)) [NeZero w.length]

/-- The curve round the hole stays in the plane. -/
theorem capCurve_height (s p : ℝ) : (capCurve s p).2.2 = 0 := by
  show capY p - potential (capX p) (capY p) = 0
  refine sub_eq_zero.2 (potential_eq_self ?_).symm
  rcases le_or_gt (capY p) (3 / 8) with hY | hY
  · unfold holeDist
    nlinarith [sq_nonneg (capX p), three_tenths_le_capY p]
  unfold holeDist
  rcases le_or_gt |p| (1 / 6) with h | h
  · -- the first coordinate is already large
    have hp : 1 / 8 < |p| := by
      by_contra! h'
      rw [capY, capBlend_eq_zero (by linarith), ← sq_abs p] at hY
      nlinarith [abs_nonneg p]
    have hY' : capY p ≤ 2 / 5 := by
      rw [capY, capBlend_eq_zero (by linarith), ← sq_abs p]
      nlinarith [abs_nonneg p]
    have hS : 3 / 4 ≤ smoothTransition (3 * |p| + 1 / 2) := by
      refine le_trans ?_ (smoothTransition.monotone (show (7 / 8 : ℝ) ≤ _ by linarith))
      have h78 : expNegInvGlue (7 / 8) = Real.exp (-(8 / 7)) := by norm_num [expNegInvGlue]
      have h18 : expNegInvGlue (1 - 7 / 8) = Real.exp (-8) := by norm_num [expNegInvGlue]
      rw [smoothTransition, h78, h18, le_div_iff₀ (by positivity)]
      have h := Real.add_one_le_exp (48 / 7 : ℝ)
      rw [show (-(8 / 7) : ℝ) = -8 + 48 / 7 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (-8 : ℝ)]
    have hX : 2 / 5 ≤ capX |p| := by
      rw [capX, capBlend_eq_zero (by rw [abs_abs]; linarith)]
      linarith
    rcases abs_choice p with e | e <;> rw [e] at hX
    · nlinarith
    · rw [capX_neg] at hX
      nlinarith
  rcases le_or_gt |p| (2 / 3) with h2 | h2
  · have hx : capX |p| = 4 / 5 := by
      rw [capX, capBlend_eq_zero (by rwa [abs_abs]), smoothTransition.one_of_one_le (by linarith)]
      norm_num
    rcases abs_choice p with e | e <;> rw [e] at hx
    · nlinarith [sq_nonneg (capY p - 1)]
    · rw [capX_neg] at hx
      nlinarith [sq_nonneg (capY p - 1)]
  · have hY2 := le_capY p
    rw [min_eq_right h2.le] at hY2
    nlinarith [sq_nonneg (capX p)]

theorem pieceLoop_height (t : Fin (codeWord w).length) (r : ℝ) : (pieceLoop w t r).2.2 = 0 := by
  have h : ∀ k P, (toStrip w k P).2.2 = handleScale * P.2.2 := fun _ _ => rfl
  unfold pieceLoop pieceBody
  split_ifs
  · rw [capStart, h, capCurve_height, mul_zero]
  · rfl
  · rw [capStop, h, capCurve_height, mul_zero]
  · rfl

/-- The circle of a piece lies in the plane. -/
theorem pieceCurve_height (t : Fin (codeWord w).length) (θ : ℝ) :
    RegularFunction.incl (pieceCurve w t θ) 2 = 0 := by
  rw [incl_pieceCurve]
  simp [stripPoint, StrandSystem.sweep, pieceLoop_height]

omit [NeZero w.length] in
/-- At and below the plane the function is not negative. -/
theorem surfaceFun_nonneg {p : EuclideanSpace ℝ (Fin 3)} (hp : p 2 ≤ 0) : 0 ≤ surfaceFun w p :=
  add_nonneg (by linarith [capHeight_nonneg (‖p‖ ^ 2)])
    (mul_nonneg handleScale_pos.le (Finset.sum_nonneg fun k _ => handleBump_nonneg w k p))

/-- The circle of a piece bounds a disc where the function is not negative. -/
theorem exists_disc_pieceCurve (t : Fin (codeWord w).length) :
    ∃ D : ℂ → EuclideanSpace ℝ (Fin 3), Continuous D ∧ (∀ z, 0 ≤ surfaceFun w (D z)) ∧
      ∀ s : ℝ, D (Complex.exp (2 * Real.pi * Complex.I * s)) =
        RegularFunction.incl (pieceCurve w t s) := by
  obtain ⟨D, hD, hcone, hrim⟩ := exists_coneDisc
    (γ := fun s => RegularFunction.incl (pieceCurve w t s))
    (continuous_subtype_val.comp (pieceCurve w t).contMDiff_toFun.continuous)
    fun s => congrArg RegularFunction.incl ((pieceCurve w t).periodic s)
  refine ⟨D, hD, fun z => surfaceFun_nonneg w ?_, hrim⟩
  obtain ⟨s, r, h⟩ := hcone z
  simp [h, pieceCurve_height w t r]

end SurgeryDiagram

end Canon
