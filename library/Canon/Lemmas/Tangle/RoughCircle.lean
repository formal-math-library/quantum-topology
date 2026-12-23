import Canon.Lemmas.Diagram.RoughPlaneCurve

/-!
# A circle in a box that is `C¹` and not `C²`

The closed curve `TangleB.roughCircle` is an oval in the vertical plane `y = 0`, centred at
`(1, 0, 1)` and made from `Diagram.roughPlaneCurve` with period `1`.  It is continuously
differentiable, injective modulo its period, nowhere at rest and inside the open box of width
and height `2`, but it is not smooth.
-/

open scoped ContDiff

noncomputable section

namespace TangleB

/-- The closed curve `t ↦ (1 + cos θ / 2, 0, 1 + (sin θ + sin θ * |sin θ|) / 4)`, `θ = 2πt`. -/
def roughCircle (t : ℝ) : ℝ × ℝ × ℝ :=
  (1 + 1 / 2 * Real.cos (2 * Real.pi * t), 0,
    1 + 1 / 4 * (Real.sin (2 * Real.pi * t) + Knot.roughHeight (2 * Real.pi * t)))

/-- The curve has period `1`. -/
theorem periodic_roughCircle : Function.Periodic roughCircle 1 := by
  intro t
  simp only [roughCircle, Knot.roughHeight, mul_add, mul_one, Real.cos_add_two_pi,
    Real.sin_add_two_pi]

/-- The curve is continuously differentiable. -/
theorem contDiff_one_roughCircle : ContDiff ℝ 1 roughCircle := by
  have h : ContDiff ℝ 1 fun t : ℝ => 2 * Real.pi * t := contDiff_const.mul contDiff_id
  exact (contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp h))).prodMk
    (contDiff_const.prodMk (contDiff_const.add (contDiff_const.mul
      ((Real.contDiff_sin.comp h).add (Knot.contDiff_one_roughHeight.comp h)))))

/-- The velocity of the curve vanishes nowhere. -/
theorem deriv_roughCircle_ne_zero (t : ℝ) : deriv roughCircle t ≠ 0 := by
  have h : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hd := (((h.cos.const_mul (1 / 2)).const_add 1).prodMk
    ((hasDerivAt_const t (0 : ℝ)).prodMk (((h.sin.add
      ((Knot.hasDerivAt_roughHeight _).comp t h)).const_mul (1 / 4)).const_add 1)))
  rw [show deriv roughCircle t = _ from hd.deriv]
  intro h0
  obtain ⟨h1, -, h2⟩ := by simpa only [Prod.mk_eq_zero] using h0
  have hpi := Real.pi_pos
  have hs : Real.sin (2 * Real.pi * t) = 0 := by
    have : Real.sin (2 * Real.pi * t) * Real.pi = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hpi.ne'
  rw [hs, abs_zero] at h2
  have hc : Real.cos (2 * Real.pi * t) = 0 := by
    have : Real.cos (2 * Real.pi * t) * Real.pi = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hpi.ne'
  have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  rw [hs, hc] at this
  norm_num at this

/-- The curve is injective on one period. -/
theorem roughCircle_injOn : Set.InjOn roughCircle (Set.Ico 0 1) := by
  intro s hs t ht h
  have h0 : Diagram.roughPlaneCurve (2 * Real.pi * s) = Diagram.roughPlaneCurve (2 * Real.pi * t) := by
    simp only [roughCircle, Prod.mk.injEq] at h
    have h1 : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * t) := by linarith [h.1]
    have h2 : Real.sin (2 * Real.pi * s) + Knot.roughHeight (2 * Real.pi * s) =
        Real.sin (2 * Real.pi * t) + Knot.roughHeight (2 * Real.pi * t) := by linarith [h.2.2]
    simp only [Diagram.roughPlaneCurve, h1, h2]
  obtain ⟨k, hk⟩ := Diagram.roughPlaneCurve_injective h0
  have hk' : s - t = k :=
    mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith : 2 * Real.pi * (s - t) = 2 * Real.pi * k)
  have hlo : (-1 : ℝ) < k := by linarith [hs.1, ht.2]
  have hhi : (k : ℝ) < 1 := by linarith [hs.2, ht.1]
  have : k = 0 := le_antisymm (Int.lt_add_one_iff.1 (by exact_mod_cast hhi))
    (Int.lt_iff_add_one_le.1 (by exact_mod_cast hlo))
  rw [this, Int.cast_zero] at hk'
  linarith

/-- The curve stays between the heights `1 / 2` and `3 / 2`, and `x` between `1 / 2` and
`3 / 2`. -/
theorem roughCircle_bounds (t : ℝ) :
    |(roughCircle t).1 - 1| ≤ 1 / 2 ∧ (roughCircle t).2.1 = 0 ∧
      |(roughCircle t).2.2 - 1| ≤ 1 / 2 := by
  refine ⟨?_, rfl, ?_⟩
  · simp only [roughCircle, add_sub_cancel_left, abs_mul]
    have := Real.abs_cos_le_one (2 * Real.pi * t)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  · simp only [roughCircle, Knot.roughHeight, add_sub_cancel_left, abs_mul]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have h1 := Real.abs_sin_le_one (2 * Real.pi * t)
    have h2 := abs_add_le (Real.sin (2 * Real.pi * t))
      (Real.sin (2 * Real.pi * t) * |Real.sin (2 * Real.pi * t)|)
    rw [abs_mul, abs_abs] at h2
    nlinarith [abs_nonneg (Real.sin (2 * Real.pi * t))]

/-- The curve is not smooth. -/
theorem not_contDiff_roughCircle : ¬ ContDiff ℝ ∞ roughCircle := fun h =>
  Knot.not_contDiff_two_roughHeight <| by
    have h1 : ContDiff ℝ 2 fun s : ℝ => (roughCircle (s / (2 * Real.pi))).2.2 :=
      (h.of_le (WithTop.coe_le_coe.2 le_top)).snd.snd.comp (contDiff_id.div_const _)
    have h2 : Knot.roughHeight =
        fun s : ℝ => 4 * ((roughCircle (s / (2 * Real.pi))).2.2 - 1) - Real.sin s := by
      funext s
      simp only [roughCircle, mul_div_cancel₀ s Real.two_pi_pos.ne']
      ring
    rw [h2]
    exact (contDiff_const.mul (h1.sub contDiff_const)).sub Real.contDiff_sin

end TangleB
