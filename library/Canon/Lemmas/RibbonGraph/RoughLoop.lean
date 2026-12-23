/-
A closed ribbon in the cube whose core, or whose framing, is continuously differentiable but not
smooth.
-/
import Canon.Lemmas.Knot.NonSmoothCurve

/-!
# A rough loop in the cube

* `RibbonGraphB.roughLoop`: the closed curve over the round circle of the plane of first
  coordinate `1 / 2` whose first coordinate is moved by a multiple of `Knot.roughHeight`; it is
  `C¹`, of period `1`, injective on a period, and not smooth.
* `RibbonGraphB.roundLoop`: the round circle under it, which is smooth.
* `RibbonGraphB.roughLoopFraming`: framing vectors towards the viewer of the same kind, of varying
  length.
-/

open Set
open scoped ContDiff

noncomputable section

namespace RibbonGraphB

/-- The closed curve `(1/2 + h/4, 1/2 + cos θ/4, 1/2 + sin θ/4)`, `θ = 2πs`, `h = sin θ |sin θ|`. -/
def roughLoop (s : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + 1 / 4 * (Real.sin (2 * Real.pi * s) * |Real.sin (2 * Real.pi * s)|),
    1 / 2 + 1 / 4 * Real.cos (2 * Real.pi * s), 1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * s))

/-- The round circle `(1/2, 1/2 + cos θ/4, 1/2 + sin θ/4)`, `θ = 2πs`. -/
def roundLoop (s : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, (roughLoop s).2)

/-- The framing vectors `(1 + sin θ |sin θ| / 2, 0, 0)`, `θ = 2πs`. -/
def roughLoopFraming (s : ℝ) : ℝ × ℝ × ℝ :=
  (1 + 1 / 2 * (Real.sin (2 * Real.pi * s) * |Real.sin (2 * Real.pi * s)|), 0, 0)

theorem periodic_roughLoop : Function.Periodic roughLoop 1 := by
  intro s
  simp only [roughLoop, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem periodic_roundLoop : Function.Periodic roundLoop 1 := fun s => by
  simp only [roundLoop, periodic_roughLoop s]

theorem contDiff_roundLoop : ContDiff ℝ ∞ roundLoop := by
  unfold roundLoop roughLoop
  fun_prop

theorem periodic_roughLoopFraming : Function.Periodic roughLoopFraming 1 := by
  intro s
  simp only [roughLoopFraming, mul_add, mul_one, Real.sin_add_two_pi]

theorem contDiff_one_roughLoop : ContDiff ℝ 1 roughLoop := by
  have h : ContDiff ℝ 1 fun t : ℝ => 2 * Real.pi * t := contDiff_const.mul contDiff_id
  exact (contDiff_const.add (contDiff_const.mul (Knot.contDiff_one_roughHeight.comp h))).prodMk
    ((contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp h))).prodMk
      (contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp h))))

theorem contDiff_one_roughLoopFraming : ContDiff ℝ 1 roughLoopFraming := by
  have h : ContDiff ℝ 1 fun t : ℝ => 2 * Real.pi * t := contDiff_const.mul contDiff_id
  exact (contDiff_const.add (contDiff_const.mul (Knot.contDiff_one_roughHeight.comp h))).prodMk
    contDiff_const

theorem abs_mul_abs_sin_le (x : ℝ) : |(Real.sin x * |Real.sin x|)| ≤ 1 := by
  rw [abs_mul, abs_abs]
  exact mul_le_one₀ (Real.abs_sin_le_one x) (abs_nonneg _) (Real.abs_sin_le_one x)

theorem roughLoop_bounds (s : ℝ) :
    (0 < (roughLoop s).1 ∧ (roughLoop s).1 < 1) ∧
      (0 < (roughLoop s).2.1 ∧ (roughLoop s).2.1 < 1) ∧
        (0 < (roughLoop s).2.2 ∧ (roughLoop s).2.2 < 1) := by
  have h1 := abs_le.1 (abs_mul_abs_sin_le (2 * Real.pi * s))
  have h2 := abs_le.1 (Real.abs_cos_le_one (2 * Real.pi * s))
  have h3 := abs_le.1 (Real.abs_sin_le_one (2 * Real.pi * s))
  simp only [roughLoop]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem roughLoopFraming_fst_pos (s : ℝ) : 0 < (roughLoopFraming s).1 := by
  have h1 := abs_le.1 (abs_mul_abs_sin_le (2 * Real.pi * s))
  simp only [roughLoopFraming]
  linarith

/-- Parameters of `[0, 1]` with the same point of the circle are equal or are the two ends. -/
theorem roughLoop_eq_iff {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : (roughLoop s).2 = (roughLoop t).2) : s = t ∨ |s - t| = 1 := by
  simp only [roughLoop, Prod.mk.injEq] at h
  obtain ⟨k, hk⟩ := Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq
    (a := 2 * Real.pi * s) (b := 2 * Real.pi * t) (by linarith [h.1]) (by linarith [h.2])
  have hk' : s - t = k :=
    mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith : 2 * Real.pi * (s - t) = 2 * Real.pi * k)
  have h1 : (-1 : ℝ) ≤ k := by linarith [hs.1, ht.2]
  have h2 : (k : ℝ) ≤ 1 := by linarith [hs.2, ht.1]
  have h1' : (-1 : ℤ) ≤ k := by exact_mod_cast h1
  have h2' : k ≤ 1 := by exact_mod_cast h2
  obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  · exact Or.inr (by rw [hk']; norm_num)
  · exact Or.inl (by simpa [sub_eq_zero] using hk')
  · exact Or.inr (by rw [hk']; norm_num)

/-- The velocity of a curve over the round circle and a vector with nonzero first coordinate and
no others are independent. -/
theorem linearIndependent_deriv_roughLoop (s : ℝ) {v : ℝ × ℝ × ℝ} (hv : v.1 ≠ 0)
    (hv' : v.2 = 0) : LinearIndependent ℝ ![deriv roughLoop s, v] := by
  have hl : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
  have hd := (((Knot.hasDerivAt_roughHeight _).comp s hl).const_mul (1 / 4)).const_add (1 / 2)
    |>.prodMk (((hl.cos.const_mul (1 / 4)).const_add (1 / 2)).prodMk
      ((hl.sin.const_mul (1 / 4)).const_add (1 / 2)))
  rw [show deriv roughLoop s = _ from hd.deriv, LinearIndependent.pair_iff]
  intro a b hab
  have h2 := congrArg (fun z => z.2.1) hab
  have h3 := congrArg (fun z => z.2.2) hab
  simp only [Prod.snd_add, Prod.smul_snd, hv', smul_zero, add_zero, Prod.fst_zero, Prod.snd_zero,
    smul_eq_mul, Prod.smul_fst] at h2 h3
  have hpi := Real.pi_pos
  have hs2 : a * Real.sin (2 * Real.pi * s) = 0 := by
    have : Real.pi * (a * Real.sin (2 * Real.pi * s)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hpi.ne'
  have hc2 : a * Real.cos (2 * Real.pi * s) = 0 := by
    have : Real.pi * (a * Real.cos (2 * Real.pi * s)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hpi.ne'
  have ha : a = 0 := by
    linear_combination Real.sin (2 * Real.pi * s) * hs2 + Real.cos (2 * Real.pi * s) * hc2 -
      a * Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  refine ⟨ha, ?_⟩
  have h1 := congrArg (fun z => z.1) hab
  simp only [ha, zero_smul, zero_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at h1
  exact (mul_eq_zero.1 h1).resolve_right hv

theorem linearIndependent_deriv_roundLoop (s : ℝ) {v : ℝ × ℝ × ℝ} (hv : v.1 ≠ 0)
    (hv' : v.2 = 0) : LinearIndependent ℝ ![deriv roundLoop s, v] := by
  have hr : HasDerivAt roughLoop (deriv roughLoop s) s :=
    (contDiff_one_roughLoop.differentiable one_ne_zero s).hasDerivAt
  have hd : HasDerivAt roundLoop ((0 : ℝ), (deriv roughLoop s).2) s :=
    (hasDerivAt_const s (1 / 2 : ℝ)).prodMk hr.snd
  have h := linearIndependent_deriv_roughLoop s hv hv'
  rw [hd.deriv, LinearIndependent.pair_iff]
  intro a b hab
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, hv',
    smul_zero, add_zero, Prod.fst_zero, Prod.snd_zero, smul_eq_mul, mul_zero, zero_add] at hab
  obtain ⟨h1, h2⟩ := hab
  have hb : b = 0 := (mul_eq_zero.1 h1).resolve_right hv
  refine ⟨?_, hb⟩
  by_contra ha
  have h2' : (deriv roughLoop s).2 = 0 := (smul_eq_zero.1 (Prod.ext h2.1 h2.2)).resolve_left ha
  have h0 := (LinearIndependent.pair_iff.1 h) 1 (-(deriv roughLoop s).1 / v.1) (by
    refine Prod.ext ?_ ?_
    · simp [smul_eq_mul, div_mul_cancel₀ _ hv]
    · simp [h2', hv'])
  exact one_ne_zero h0.1

theorem not_contDiff_roughLoop : ¬ ContDiff ℝ ∞ roughLoop := fun h =>
  Knot.not_contDiff_two_roughHeight <| by
    have h1 : ContDiff ℝ 2 fun t : ℝ => (roughLoop (t / (2 * Real.pi))).1 :=
      (h.of_le (WithTop.coe_le_coe.2 le_top)).fst.comp (contDiff_id.div_const _)
    have h2 : Knot.roughHeight =
        fun t : ℝ => 4 * ((roughLoop (t / (2 * Real.pi))).1 - 1 / 2) := by
      funext t
      simp only [roughLoop, Knot.roughHeight, mul_div_cancel₀ t Real.two_pi_pos.ne']
      ring
    rw [h2]
    exact contDiff_const.mul (h1.sub contDiff_const)

theorem not_contDiff_roughLoopFraming : ¬ ContDiff ℝ ∞ roughLoopFraming := fun h =>
  Knot.not_contDiff_two_roughHeight <| by
    have h1 : ContDiff ℝ 2 fun t : ℝ => (roughLoopFraming (t / (2 * Real.pi))).1 :=
      (h.of_le (WithTop.coe_le_coe.2 le_top)).fst.comp (contDiff_id.div_const _)
    have h2 : Knot.roughHeight =
        fun t : ℝ => 2 * ((roughLoopFraming (t / (2 * Real.pi))).1 - 1) := by
      funext t
      simp only [roughLoopFraming, Knot.roughHeight, mul_div_cancel₀ t Real.two_pi_pos.ne']
      ring
    rw [h2]
    exact contDiff_const.mul (h1.sub contDiff_const)

end RibbonGraphB
