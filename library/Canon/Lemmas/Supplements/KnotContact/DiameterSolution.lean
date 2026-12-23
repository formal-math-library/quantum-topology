/-
Solutions of the linearised equation on the cylinder over a diameter of the round circle.
-/
import Canon.Lemmas.Supplements.KnotContact.CylinderEquation
import Canon.Lemmas.KnotContact.DiameterStrip

/-!
# The linearised equation over a diameter of the round circle

Along the cylinder over a diameter of the round circle, for `flowStructure`, the boundary values of
two coordinates are on fixed lines: that of translation in the symplectisation and that of the
rotation of the diameter.  Those of the third turn by a right angle.  So the linearised equation can
be solved if the solutions may tend to any vector at infinity.

## Main results

* `Supplements.DiameterFlow.exists_solution`: the solutions with any limits.
-/

noncomputable section

namespace Supplements.DiameterFlow

open KnotContact KnotContact.LongAxisCapping Set
open scoped RealInnerProductSpace
open Complex (I)

/-- The boundary condition at the two ends of the diameter. -/
theorem coneCondition_end {x : ℝ} (hx : x = 1 ∨ x = -1) (v : Fin 3 → ℝ) :
    coneCondition Knot.unknot flowStructure (!₂[x, 0, 0], !₂[-1, 0, 0]) v =
      ![v 2 * I, v 0 * I, v 1 * (1 - x * I)] := by
  have hex : ∃ t, Knot.unknot 0 t = !₂[x, 0, 0] := by
    rcases hx with h | h
    · exact ⟨0, by simp [h, Knot.unknot, Knot.unknotCurve]⟩
    · exact ⟨Real.pi, by simp [h, Knot.unknot, Knot.unknotCurve]⟩
  obtain ⟨h1, h2⟩ := circle_parameter_axis hex
  have hne : (!₂[-1, 0, 0] : Space) ≠ 0 := fun h => by
    simpa using congrArg (fun v : Space => v 0) h
  have hm : (!₂[x, 0, 0], !₂[-1, 0, 0]) ∈ conormalCone Knot.unknot :=
    ⟨hne, parameter Knot.unknot !₂[x, 0, 0], Function.invFun_eq hex, by
      rw [h1, inner_vec]; ring⟩
  have hxx : x * x = 1 := by rcases hx with h | h <;> simp [h]
  refine inverse_complexFrame_flowStructure hne ?_
  have hn : ‖(!₂[-1, 0, 0] : Space)‖ = 1 := norm_vec_eq_one (by norm_num)
  have hn' : ‖(!₂[0, x, 0] : Space)‖ = 1 := norm_vec_eq_one (by linarith)
  rw [complexFrame_flowStructure, flowStructure_horizontal, FurtherNotions.ConormalCone.coneFrame_eq hm]
  simp only [h1, h2, hn, hn', inner_vec, Fin.sum_univ_three]
  refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;>
    simp [horizontalRe, horizontalIm, cross, crossProduct, PiLp.inner_apply, Fin.sum_univ_three,
      hxx] <;> ring_nf
  linear_combination -(v 1) * hxx

/-- The boundary condition on the two rays. -/
theorem coneCondition_stripMap {s : ℝ} (hs : s ≠ 0) (v : Fin 3 → ℝ) :
    coneCondition Knot.unknot flowStructure (stripMap circleDiameter 0 s) v =
      ![v 2 * I, v 0 * I, v 1 * (1 - (if 0 < s then 1 else -1 : ℝ) * I)] := by
  have e : stripMap circleDiameter 0 s = ((stripMap circleDiameter 0 s).1,
      Real.exp (circleDiameter.length / Real.pi * (halfLog s).re) • circleDiameter.start.2) := by
    simp [stripMap, stripLine]
  rw [e]
  rcases lt_or_gt_of_ne hs with h | h
  · rw [if_neg (not_lt.2 h.le), ← coneCondition_end (Or.inr rfl), stripMap_fst_neg _ 0 h,
      show ((!₂[-1, 0, 0], !₂[-1, 0, 0]) : Phase) = circleDiameter.finish from
        Prod.ext circleDiameter_finish.symm rfl]
    exact congrArg (· v) (coneCondition_scale (FurtherNotions.ConormalCone.finish_mem circleDiameter)
      (Real.exp_pos _))
  · rw [if_pos h, ← coneCondition_end (Or.inl rfl), stripMap_fst_pos _ 0 h]
    exact congrArg (· v) (coneCondition_scale (FurtherNotions.ConormalCone.start_mem circleDiameter)
      (Real.exp_pos _))

/-- The square root on the boundary of the half plane. -/
theorem exp_half_halfLog {s : ℝ} (hs : s ≠ 0) : Complex.exp ((1 / 2 : ℝ) * halfLog s) =
    Real.exp (Real.log |s| / 2) * if 0 < s then 1 else I := by
  rcases lt_or_gt_of_ne hs with h | h
  · have e : (s : ℂ) = Complex.exp ((Real.log |s| : ℝ) + Real.pi * I) := by
      rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, abs_of_neg h,
        Real.exp_log (neg_pos.2 h)]
      simp
    rw [if_neg (not_lt.2 h.le), ← Complex.exp_pi_div_two_mul_I, Complex.ofReal_exp,
      ← Complex.exp_add]
    conv_lhs => rw [e, halfLog_exp (by simp [Real.pi_pos.le]) (by simp)]
    push_cast
    ring_nf
  · have e : (s : ℂ) = Complex.exp ((Real.log |s| : ℝ)) := by
      rw [← Complex.ofReal_exp, abs_of_pos h, Real.exp_log h]
    rw [if_pos h, mul_one, Complex.ofReal_exp]
    conv_lhs => rw [e, halfLog_exp (by simp) (by simp [Real.pi_pos.le])]
    push_cast
    ring_nf

/-- **Solutions with any limits**: over the diameter the linearised equation can be solved for every
right-hand side, if the solution may tend to any vector at infinity. -/
theorem exists_solution {k : ℕ} {x : Fin k → ℝ} (i₀ : Fin k) (hx : ∀ i, x i = 0) {f : ℂ → Vec}
    (hf : f ∈ discTargets x) : ∃ r : Vec, ∃ ξ ∈ discSections x (fun s =>
        coneCondition Knot.unknot flowStructure (stripMap circleDiameter 0 s)) r,
      dbarOperator x (linearPotential flowStructure (stripMap circleDiameter 0) upperHalf) ξ =
        f := by
  obtain ⟨ρ, -, ξ, hξ, h⟩ := CylinderEquation.exists_solution circleDiameter i₀ hx
    (a := ![0, 0, 1 / 2]) (l := ![I, I, 1 - I]) (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> simp [Complex.ext_iff])
    (fun s hs t => ⟨![t 1, t 2 * Real.exp (Real.log |s| / 2), t 0], funext fun i => by
      rw [coneCondition_stripMap hs]
      fin_cases i
      · simp
      · simp
      · have e := exp_half_halfLog hs
        simp only [Fin.reduceFinMk, Matrix.cons_val]
        rw [e]
        split_ifs
        · push_cast; ring
        · push_cast
          linear_combination (t 2 * Complex.exp (Real.log |s| / 2)) * Complex.I_mul_I⟩) hf
  exact ⟨_, ξ, hξ, h⟩

end Supplements.DiameterFlow

end
