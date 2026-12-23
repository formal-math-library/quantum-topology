import Canon.Lemmas.Topology.RibbonTangle.CrossingTwist

/-!
# The sign of a crossing

The cores of two ribbons that cross, seen from the front, have a sign there. This file finds it for
the strips of a standard crossing, whose cores cross half-way.

## Main definitions

* `ComparisonTheorems.RibbonTangleFunctor.CrossingSign.core`: the core of a band, for all real parameters.
* `ComparisonTheorems.RibbonTangleFunctor.CrossingSign.crossingDet`: the determinant whose sign is that
  of a crossing.

## Main results

* `ComparisonTheorems.RibbonTangleFunctor.CrossingSign.crossingDet_of_strips`: its value for two standard
  strips.
-/

open Filter Set Real unitInterval

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor.CrossingSign

universe w

variable {Lab : Type w} {ε : Bool}

/-- The middle of the unit interval. -/
def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The sign `1` or `-1`. -/
def sgn (d : Bool) : ℝ := if d then 1 else -1

/-- The core of the band `b`; it rests before the time `0` and after the time `1`. -/
def core (K : RibbonTangle Lab) (b : Fin K.bands) (t : ℝ) : ℝ × ℝ × ℝ :=
  K.toFun (.inl (b, projIcc 0 1 zero_le_one t, half))

/-- The determinant of three vectors. -/
def det (u v w : ℝ × ℝ × ℝ) : ℝ :=
  Matrix.det !![u.1, u.2.1, u.2.2; v.1, v.2.1, v.2.2; w.1, w.2.1, w.2.2]

/-- The determinant of the velocities of the bands `b` and `c` at the times `t` and `u` and of the
vector from the second to the first. If the two points lie behind each other, then its sign is that
of the crossing. -/
def crossingDet (K : RibbonTangle Lab) (b c : Fin K.bands) (t u : ℝ) : ℝ :=
  det (deriv (core K b) t) (deriv (core K c) u) (core K b t - core K c u)

/-- The function from which the smooth step is built, at positive numbers. -/
theorem expNegInvGlue_of_pos {t : ℝ} (h : 0 < t) : expNegInvGlue t = Real.exp (-t⁻¹) :=
  if_neg (not_le.2 h)

/-- The cores of a standard crossing cross only half-way. -/
theorem eq_half_of_cos {z : ℝ} (h : cos (RibbonTangle.stdCrossAngle z) = 0) : z = 1 / 2 := by
  rw [RibbonTangle.stdCrossAngle] at h
  have h' : π * Real.smoothTransition (3 * z - 1) = π / 2 :=
    Real.injOn_cos ⟨mul_nonneg pi_pos.le (Real.smoothTransition.nonneg _),
      mul_le_of_le_one_right pi_pos.le (Real.smoothTransition.le_one _)⟩
      ⟨pi_div_two_pos.le, half_le_self pi_pos.le⟩ (h.trans cos_pi_div_two.symm)
  have hs : Real.smoothTransition (3 * z - 1) = 1 / 2 :=
    mul_left_cancel₀ pi_ne_zero (h'.trans (mul_one_div π 2).symm)
  have h0 : 0 < 3 * z - 1 := by
    by_contra hx
    rw [Real.smoothTransition.zero_of_nonpos (not_lt.1 hx)] at hs
    norm_num at hs
  have h1 : 3 * z - 1 < 1 := by
    by_contra hx
    rw [Real.smoothTransition.one_of_one_le (not_lt.1 hx)] at hs
    norm_num at hs
  rw [Real.smoothTransition, expNegInvGlue_of_pos h0, expNegInvGlue_of_pos (sub_pos.2 h1),
    div_eq_div_iff (by positivity) two_ne_zero] at hs
  have he : Real.exp (-(3 * z - 1)⁻¹) = Real.exp (-(1 - (3 * z - 1))⁻¹) := by linarith
  have := inv_inj.1 (neg_inj.1 (Real.exp_eq_exp.1 he))
  linarith

/-- The step of a standard crossing is `1/2` half-way, and its slope is `6` there. -/
theorem throughStep_half : RibbonTangle.throughStep (1 / 2) = 1 / 2 ∧
    HasDerivAt RibbonTangle.throughStep 6 (1 / 2) := by
  have h0 : HasDerivAt expNegInvGlue (Real.exp (-2) * 4) (1 / 2) := by
    have h : HasDerivAt (fun t : ℝ => -t⁻¹) 4 (1 / 2) :=
      (hasDerivAt_inv (show (1 / 2 : ℝ) ≠ 0 by norm_num)).neg.congr_deriv (by norm_num)
    refine (h.exp.congr_of_eventuallyEq ?_).congr_deriv (by norm_num)
    filter_upwards [Ioi_mem_nhds one_half_pos] with t ht using expNegInvGlue_of_pos ht
  have h1 {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' (1 / 2)) (h : f (1 / 2) = 1 / 2) :
      HasDerivAt (fun t => expNegInvGlue (f t)) (Real.exp (-2) * 4 * f') (1 / 2) := by
    rw [← h] at h0
    exact h0.comp (1 / 2) hf
  have h2 : HasDerivAt (fun t : ℝ => 3 * t - 1) 3 (1 / 2) :=
    (((hasDerivAt_id' (1 / 2 : ℝ)).const_mul 3).sub_const 1).congr_deriv (by norm_num)
  have h3 : HasDerivAt (fun t : ℝ => 1 - (3 * t - 1)) (-3) (1 / 2) := h2.const_sub 1
  have ha : HasDerivAt (fun t : ℝ => expNegInvGlue (3 * t - 1)) (Real.exp (-2) * 4 * 3) (1 / 2) :=
    h1 h2 (by norm_num)
  have hb : HasDerivAt (fun t : ℝ => expNegInvGlue (1 - (3 * t - 1)))
      (Real.exp (-2) * 4 * (-3)) (1 / 2) := h1 h3 (by norm_num)
  have hd : HasDerivAt (fun t : ℝ => expNegInvGlue (3 * t - 1) + expNegInvGlue (1 - (3 * t - 1)))
      0 (1 / 2) := (ha.add hb).congr_deriv (by ring)
  have e1 : expNegInvGlue (3 * (1 / 2) - 1) = Real.exp (-2) := by
    rw [expNegInvGlue_of_pos (by norm_num)]
    norm_num
  have e2 : expNegInvGlue (1 - (3 * (1 / 2) - 1)) = Real.exp (-2) := by
    rw [expNegInvGlue_of_pos (by norm_num)]
    norm_num
  constructor
  · rw [RibbonTangle.throughStep, Real.smoothTransition, e1, e2,
      div_eq_div_iff (by positivity) two_ne_zero]
    ring
  · show HasDerivAt (fun t : ℝ => expNegInvGlue (3 * t - 1) /
      (expNegInvGlue (3 * t - 1) + expNegInvGlue (1 - (3 * t - 1)))) 6 (1 / 2)
    refine (ha.div hd ?_).congr_deriv ?_
    · simp only [e1, e2]
      positivity
    · simp only [e1, e2]
      rw [div_eq_iff (by positivity)]
      ring

/-- The point and the velocity of the core of a standard strip half-way. -/
theorem stdCrossPoint_half (i : Fin 2) (d : Bool) :
    RibbonTangle.stdCrossPoint ε i d (half, half) =
        (1 / 2, sgn ε * sgn (decide (i = 1)) / 2, 1 / 2) ∧
      HasDerivAt
        (fun u : ℝ => RibbonTangle.stdCrossPoint ε i d (projIcc 0 1 zero_le_one u, half))
        (-sgn (decide (i = 1)) * (3 * π) * sgn d, 0, sgn d) (1 / 2) := by
  have h4 (z : I) : RibbonTangle.stdCrossPoint ε i d (z, half) =
      (1 / 2 + sgn (decide (i = 1)) *
          cos (RibbonTangle.stdCrossAngle (RibbonTangle.stdCrossHeight d (z : ℝ))) / 2,
        sgn ε * sgn (decide (i = 1)) *
          sin (RibbonTangle.stdCrossAngle (RibbonTangle.stdCrossHeight d (z : ℝ))) / 2,
        RibbonTangle.stdCrossHeight d (z : ℝ)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> fin_cases i <;> cases ε <;> cases d <;>
      simp [RibbonTangle.stdCrossPoint, RibbonTangle.stdCrossHeight, RibbonTangle.stdCrossAngle,
        RibbonTangle.stdOffset, half, sgn] <;> ring
  have h0 : RibbonTangle.stdCrossHeight d (1 / 2) = 1 / 2 := by
    cases d <;> norm_num [RibbonTangle.stdCrossHeight]
  have h1 : HasDerivAt (RibbonTangle.stdCrossHeight d) (sgn d) (1 / 2) :=
    RibbonTangle.hasDerivAt_stdCrossHeight d (1 / 2)
  have h2 : HasDerivAt (fun u => RibbonTangle.stdCrossAngle (RibbonTangle.stdCrossHeight d u))
      (π * (6 * sgn d)) (1 / 2) := by
    have := throughStep_half.2
    rw [← h0] at this
    exact (this.comp (1 / 2) h1).const_mul π
  have h3 : RibbonTangle.stdCrossAngle (1 / 2) = π / 2 := by
    rw [show RibbonTangle.stdCrossAngle (1 / 2) = π * RibbonTangle.throughStep (1 / 2) from rfl,
      throughStep_half.1, mul_one_div]
  have hc := h2.cos
  have hs := h2.sin
  rw [h0, h3, sin_pi_div_two] at hc
  rw [h0, h3, cos_pi_div_two, zero_mul] at hs
  constructor
  · rw [h4, show (half : ℝ) = 1 / 2 from rfl, h0, h3, cos_pi_div_two, sin_pi_div_two]
    simp
  · refine ((HasDerivAt.prodMk (((hc.const_mul (sgn (decide (i = 1)))).div_const 2).const_add
      (1 / 2)) (HasDerivAt.prodMk ((hs.const_mul (sgn ε * sgn (decide (i = 1)))).div_const 2)
        h1)).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Icc_mem_nhds one_half_pos one_half_lt_one] with u hu
      have hu' : ((projIcc 0 1 zero_le_one u : I) : ℝ) = u :=
        congrArg Subtype.val (projIcc_of_mem zero_le_one hu)
      have := h4 (projIcc 0 1 zero_le_one u)
      rw [hu'] at this
      exact this
    · exact congrArg₂ Prod.mk (by ring) (congrArg₂ Prod.mk (by ring) rfl)

/-- **The sign of the crossing of two standard strips.** -/
theorem crossingDet_of_strips {K : RibbonTangle Lab} {b c : Fin K.bands} {i j : Fin 2} {d d' : Bool}
    (hb : ∀ p : I × I, K.toFun (.inl (b, p)) = RibbonTangle.stdCrossPoint ε i d (p.1, p.2))
    (hc : ∀ p : I × I, K.toFun (.inl (c, p)) = RibbonTangle.stdCrossPoint ε j d' (p.1, p.2))
    (hij : i ≠ j) : crossingDet K b c (1 / 2) (1 / 2) = 6 * π * sgn ε * sgn d * sgn d' := by
  have h {b : Fin K.bands} {i : Fin 2} {d : Bool} (hb : ∀ p : I × I, K.toFun (.inl (b, p)) =
      RibbonTangle.stdCrossPoint ε i d (p.1, p.2)) (u : ℝ) :
      core K b u = RibbonTangle.stdCrossPoint ε i d (projIcc 0 1 zero_le_one u, half) :=
    hb (projIcc 0 1 zero_le_one u, half)
  have h' {b : Fin K.bands} {i : Fin 2} {d : Bool} (hb : ∀ p : I × I, K.toFun (.inl (b, p)) =
      RibbonTangle.stdCrossPoint ε i d (p.1, p.2)) : deriv (core K b) (1 / 2) = _ :=
    HasDerivAt.deriv ((stdCrossPoint_half (ε := ε) i d).2.congr_of_eventuallyEq
      (Eventually.of_forall (h hb)))
  have hm : projIcc 0 1 zero_le_one (1 / 2 : ℝ) = half :=
    projIcc_of_mem zero_le_one (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  rw [crossingDet, h' hb, h' hc, h hb, h hc, hm, (stdCrossPoint_half ..).1,
    (stdCrossPoint_half ..).1]
  have h0 : sgn false = -1 := rfl
  have h1 : sgn true = 1 := rfl
  match i, j with
  | 0, 0 | 1, 1 => exact absurd rfl hij
  | 0, 1 | 1, 0 =>
    simp [det, Matrix.det_fin_three, h0, h1]
    ring

end ComparisonTheorems.RibbonTangleFunctor.CrossingSign

end
