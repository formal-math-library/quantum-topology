/-
The twists of the holed torus are Dehn twists along curves.
-/
import Canon.Lemmas.HomologyCylinder.BoundaryTwist
import Canon.Published3.Surface.DehnTwistAlong

/-!
# The twists of the holed torus are Dehn twists

The library has two homeomorphisms of the holed torus `S¹ × S¹ ∖ D`: the twist of the collar of the
boundary, and the map `(z, w) ↦ (z k(w), w)` for a map `k` of degree one which is `1` near `1`.
Both are Dehn twists along a curve in the sense of `Published3.IsDehnTwistAlong`.  For the second
one the heights of the annulus have to be chosen so that `k` turns uniformly.

## Main results

* `Published3.Links.HoledTorusTwist.isDehnTwistAlong_boundaryTwist`: the twist of the collar is the
  Dehn twist along the circle of radius `3 / 2` of the chart.
* `Published3.Links.HoledTorusTwist.isDehnTwistAlong_twist`: the other one is the Dehn twist along
  the curve `z ↦ (z, -1)`.
-/

open Set Metric Topology

noncomputable section

namespace Published3.Links.HoledTorusTwist

open HomologyCylinder.HoledTorus
open HomologyCylinder.Disc (rotVec)

/-! ### The twist of the collar -/

/-- The rotation of a multiple of a point of the unit circle. -/
theorem rotVec_smul_circlePlane (θ r : ℝ) (z : Circle) :
    rotVec θ (r • Surface.circlePlane z) = r • Surface.circlePlane (Circle.exp θ * z) := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [rotVec, Surface.circlePlane, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] <;> ring

/-- The norm of a multiple of a point of the unit circle. -/
theorem norm_smul_circlePlane {r : ℝ} (hr : 0 ≤ r) (z : Circle) :
    ‖r • Surface.circlePlane z‖ = r := by
  rw [norm_smul, Surface.norm_circlePlane, mul_one, Real.norm_of_nonneg hr]

/-- The points of the chart outside the open unit disc lie in the holed torus. -/
theorem chart_mem_holed {v : Plane} (hv : 1 ≤ ‖v‖) : chart v ∈ holed := by
  rw [mem_holed_iff]
  rintro ⟨w, hw, e⟩
  rw [isOpenEmbedding_chart.injective e, mem_ball_zero_iff] at hw
  exact absurd hv (not_le.2 hw)

/-- The annulus `1 ≤ ‖v‖ ≤ 2` of the chart, with the radius `2 - t` at the height `t`. -/
def collarAnnulus (p : unitInterval × Circle) : ↥holed :=
  ⟨chart ((2 - (p.1 : ℝ)) • Surface.circlePlane p.2), chart_mem_holed <| by
    rw [norm_smul_circlePlane (by linarith [p.1.2.2])]
    linarith [p.1.2.2]⟩

/-- The circle of radius `3 / 2` of the chart. -/
def collarCircle (z : Circle) : ↥holed :=
  ⟨chart ((3 / 2 : ℝ) • Surface.circlePlane z), chart_mem_holed <| by
    rw [norm_smul_circlePlane (by norm_num)]
    norm_num⟩

/-- The annulus of the chart is embedded. -/
theorem isEmbedding_collarAnnulus : IsEmbedding collarAnnulus := by
  refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
  · refine (isOpenEmbedding_chart.continuous.comp ?_).subtype_mk _
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (Surface.continuous_circlePlane.comp continuous_snd)
  · rintro ⟨t, z⟩ ⟨t', z'⟩ h
    have h1 := isOpenEmbedding_chart.injective (congrArg Subtype.val h)
    have h2 := congrArg norm h1
    simp only at h2
    rw [norm_smul_circlePlane (by linarith [t.2.2]),
      norm_smul_circlePlane (by linarith [t'.2.2])] at h2
    obtain rfl : t = t' := Subtype.ext (by linarith)
    have h3 := smul_right_injective Plane (show 2 - (t : ℝ) ≠ 0 by linarith [t.2.2]) h1
    exact Prod.ext rfl (Surface.injective_circlePlane h3)

/-- The twist of the collar of the holed torus is the Dehn twist along the circle of radius
`3 / 2` of the chart. -/
theorem isDehnTwistAlong_boundaryTwist : IsDehnTwistAlong collarCircle boundaryTwist := by
  refine ⟨collarAnnulus, isEmbedding_collarAnnulus, fun z => Subtype.ext ?_, fun t z =>
    Subtype.ext ?_, fun p hp => Subtype.ext ?_⟩
  · change chart ((2 - (1 / 2 : ℝ)) • _) = chart ((3 / 2 : ℝ) • _)
    norm_num
  · change turnTorus (2 * Real.pi) (chart ((2 - (t : ℝ)) • Surface.circlePlane z)) =
      chart ((2 - (t : ℝ)) • Surface.circlePlane (Circle.exp (2 * Real.pi * t) * z))
    rw [turnTorus_chart, norm_smul_circlePlane (by linarith [t.2.2]), sub_sub_cancel,
      max_eq_right t.2.1, rotVec_smul_circlePlane]
  · refine turnTorus_eq_self _ ?_
    rintro ⟨v, hv, e⟩
    have hv1 : 1 ≤ ‖v‖ := not_lt.1 fun h =>
      (mem_holed_iff _).1 p.2 ⟨v, mem_ball_zero_iff.2 h, e⟩
    have hv2 : ‖v‖ ≤ 2 := mem_closedBall_zero_iff.1 hv
    have hs : ‖v‖⁻¹ • v ∈ range Surface.circlePlane := by
      rw [Surface.range_circlePlane, mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (by linarith)]
    obtain ⟨z, hz⟩ := hs
    refine hp ⟨(⟨2 - ‖v‖, by linarith, by linarith⟩, z), Subtype.ext ?_⟩
    change chart ((2 - (2 - ‖v‖)) • Surface.circlePlane z) = p
    rw [hz, sub_sub_cancel, smul_inv_smul₀ (by linarith), e]

/-! ### The map of degree one -/

/-- Two points `(c, s)` and `(c', s')` of the unit circle with `c ≤ 1 / 2` for which the vectors
`(c, s (1 / 2 - c))` and `(c', s' (1 / 2 - c'))` differ by a factor `1 ≤ l` have the factor `1`. -/
theorem factor_eq_one {c s c' s' l : ℝ} (h : c ^ 2 + s ^ 2 = 1) (h' : c' ^ 2 + s' ^ 2 = 1)
    (hc : c ≤ 1 / 2) (hl : 1 ≤ l) (h1 : c = l * c')
    (h2 : s * (1 / 2 - c) = l * (s' * (1 / 2 - c'))) : l = 1 := by
  by_contra hne
  have hl' : 1 < l := lt_of_le_of_ne hl (Ne.symm hne)
  have hl2 : 0 < l ^ 2 - 1 := sub_pos.2 (one_lt_pow₀ hl' two_ne_zero)
  have e : (1 - c ^ 2) * (1 / 2 - c) ^ 2 = l ^ 2 * ((1 - c' ^ 2) * (1 / 2 - c') ^ 2) := by
    rw [show 1 - c ^ 2 = s ^ 2 by linarith, show 1 - c' ^ 2 = s' ^ 2 by linarith, ← mul_pow, h2,
      mul_pow, mul_pow]
  have hq : 0 ≤ 1 - c ^ 2 := by linarith [sq_nonneg s]
  have hp : 1 - c' ^ 2 = 1 - c ^ 2 + (l ^ 2 - 1) * c' ^ 2 := by
    rw [h1]
    ring
  rcases le_or_gt c' 0 with hc0 | hc0
  · have a : (1 / 2 - c) ^ 2 ≤ l ^ 2 * (1 / 2 - c') ^ 2 := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by linarith) ?_ 2
      rw [h1, mul_sub]
      linarith
    have d : 0 < l ^ 2 * (1 / 2 - c') ^ 2 :=
      mul_pos (by positivity) (pow_pos (by linarith) 2)
    have f : 1 - c' ^ 2 ≤ 1 - c ^ 2 := by
      refine le_of_mul_le_mul_right ?_ d
      linarith [mul_le_mul_of_nonneg_left a hq]
    have k : c' = 0 := by
      by_contra hk
      have : 0 < (l ^ 2 - 1) * c' ^ 2 := by positivity
      linarith
    rw [h1, k, mul_zero] at e
    linarith
  · have hcc : c' < c := h1 ▸ lt_mul_of_one_lt_left hc0 hl'
    have d : 0 < (1 / 2 - c') ^ 2 := pow_pos (by linarith) 2
    have f : 1 - c ^ 2 < 1 - c' ^ 2 := by
      have : 0 < (l ^ 2 - 1) * c' ^ 2 := by positivity
      linarith
    have g : 0 < (1 - c' ^ 2) * (1 / 2 - c') ^ 2 := mul_pos (hq.trans_lt f) d
    have a : (1 / 2 - c) ^ 2 ≤ (1 / 2 - c') ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith [mul_le_mul_of_nonneg_left a hq, mul_lt_mul_of_pos_right f d,
      lt_mul_of_one_lt_left g (one_lt_pow₀ hl' two_ne_zero)]

/-- Left of `1 / 2` the map `band` is injective, up to the two points over `1 / 2`. -/
theorem eq_or_of_band_eq {w w' : Circle} (hw : (w : ℂ).re ≤ 1 / 2) (hw' : (w' : ℂ).re ≤ 1 / 2)
    (h : band w = band w') : w = w' ∨ ((w : ℂ).re = 1 / 2 ∧ (w' : ℂ).re = 1 / 2) := by
  have hn : ∀ w : Circle, (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := fun w => by
    rw [sq, sq, ← Complex.normSq_apply]
    exact Circle.normSq_coe w
  have hv : ∀ w : Circle, (w : ℂ).re ≤ 1 / 2 → (bandVec 0 w).re = (w : ℂ).re ∧
      (bandVec 0 w).im = (w : ℂ).im * (1 / 2 - (w : ℂ).re) := fun w hw => by
    rw [bandVec, min_eq_left hw, max_eq_right (by linarith)]
    simp
  have key : ∀ {w w' : Circle}, (w : ℂ).re ≤ 1 / 2 → (w' : ℂ).re ≤ 1 / 2 → band w = band w' →
      ‖bandVec 0 w'‖ ≤ ‖bandVec 0 w‖ →
      w = w' ∨ ((w : ℂ).re = 1 / 2 ∧ (w' : ℂ).re = 1 / 2) := by
    intro w w' hw hw' h hle
    have p := norm_pos_iff.2 (bandVec_ne_zero 0 w)
    have p' := norm_pos_iff.2 (bandVec_ne_zero 0 w')
    rw [Set.Icc.coe_zero] at p p'
    set l := ‖bandVec 0 w‖ / ‖bandVec 0 w'‖ with hl
    have e : bandVec 0 w = (l : ℂ) * bandVec 0 w' := by
      have e := congrArg Subtype.val h
      change bandVec 0 w / (‖bandVec 0 w‖ : ℂ) = bandVec 0 w' / (‖bandVec 0 w'‖ : ℂ) at e
      rw [div_eq_iff (Complex.ofReal_ne_zero.2 p.ne')] at e
      rw [e, hl]
      push_cast
      ring
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    rw [Complex.re_ofReal_mul, (hv w hw).1, (hv w' hw').1] at e1
    rw [Complex.im_ofReal_mul, (hv w hw).2, (hv w' hw').2] at e2
    have hl1 : l = 1 := factor_eq_one (hn w) (hn w') hw ((one_le_div p').2 hle) e1 e2
    rw [hl1, one_mul] at e1 e2
    rw [← e1] at e2
    rcases mul_eq_mul_right_iff.1 e2 with h3 | h3
    · exact Or.inl (Circle.ext (Complex.ext e1 h3))
    · exact Or.inr ⟨by linarith, by linarith⟩
  rcases le_total ‖bandVec 0 w'‖ ‖bandVec 0 w‖ with hle | hle
  · exact key hw hw' h hle
  · exact (key hw' hw h.symm hle).imp Eq.symm And.symm

/-- The cosine of `2 π / 3`. -/
theorem cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

/-- The arc of the points of the circle left of `1 / 2`, from `exp (i π / 3)` through `-1` to
`exp (5 i π / 3)`. -/
def arcPoint (s : unitInterval) : Circle :=
  Circle.exp (Real.pi + 4 * Real.pi / 3 * ((s : ℝ) - 1 / 2))

/-- The arc is continuous. -/
theorem continuous_arcPoint : Continuous arcPoint :=
  Circle.exp.continuous.comp (by fun_prop)

/-- The real part of a point of the arc. -/
theorem re_arcPoint (s : unitInterval) :
    (arcPoint s : ℂ).re = -Real.cos (4 * Real.pi / 3 * |(s : ℝ) - 1 / 2|) := by
  rw [arcPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, add_comm, Real.cos_add_pi,
    ← Real.cos_abs, abs_mul, abs_of_pos (by positivity)]

/-- The imaginary part of a point of the arc. -/
theorem im_arcPoint (s : unitInterval) :
    (arcPoint s : ℂ).im = -Real.sin (4 * Real.pi / 3 * ((s : ℝ) - 1 / 2)) := by
  rw [arcPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, add_comm, Real.sin_add_pi]

/-- A point of the interval is at most `1 / 2` away from the middle. -/
theorem abs_sub_half_le (s : unitInterval) : |(s : ℝ) - 1 / 2| ≤ 1 / 2 :=
  abs_le.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩

/-- The arc lies left of `1 / 2`. -/
theorem re_arcPoint_le (s : unitInterval) : (arcPoint s : ℂ).re ≤ 1 / 2 := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (x := 4 * Real.pi / 3 * |(s : ℝ) - 1 / 2|)
    (y := 2 * Real.pi / 3) (by positivity) (by linarith [Real.pi_pos])
    (by nlinarith [Real.pi_pos, abs_sub_half_le s])
  rw [cos_two_pi_div_three] at h
  rw [re_arcPoint]
  linarith

/-- Only the end points of the arc have the real part `1 / 2`. -/
theorem re_arcPoint_eq_half_iff (s : unitInterval) :
    (arcPoint s : ℂ).re = 1 / 2 ↔ s = 0 ∨ s = 1 := by
  have hp := Real.pi_pos
  rw [re_arcPoint, neg_eq_iff_eq_neg, ← cos_two_pi_div_three]
  constructor
  · intro h
    have h1 := Real.injOn_cos (x₁ := 4 * Real.pi / 3 * |(s : ℝ) - 1 / 2|)
      (x₂ := 2 * Real.pi / 3) ⟨by positivity, by nlinarith [abs_sub_half_le s]⟩
      ⟨by positivity, by linarith⟩ h
    have h2 : 4 * Real.pi / 3 * (|(s : ℝ) - 1 / 2| - 1 / 2) = 0 := by linarith
    have h3 : |(s : ℝ) - 1 / 2| = 1 / 2 := by
      rcases mul_eq_zero.1 h2 with h4 | h4 <;> linarith
    rcases (abs_eq (by norm_num)).1 h3 with h4 | h4
    · exact Or.inr (Subtype.ext (by rw [Set.Icc.coe_one]; linarith))
    · exact Or.inl (Subtype.ext (by rw [Set.Icc.coe_zero]; linarith))
  · rintro (rfl | rfl)
    · rw [Set.Icc.coe_zero, zero_sub, abs_neg, abs_of_pos (by norm_num)]
      ring_nf
    · rw [Set.Icc.coe_one, abs_of_pos (by norm_num)]
      ring_nf

/-- The arc does not meet itself. -/
theorem injective_arcPoint : Function.Injective arcPoint := by
  intro s t h
  have h' := congrArg (fun z : Circle => z * Circle.exp (-Real.pi)) h
  simp only [arcPoint, ← Circle.exp_add] at h'
  have hs := abs_le.1 (abs_sub_half_le s)
  have ht := abs_le.1 (abs_sub_half_le t)
  have hp := Real.pi_pos
  have e := congrArg (fun z : Circle => Complex.arg (z : ℂ)) h'
  rw [Circle.arg_exp (by nlinarith) (by nlinarith), Circle.arg_exp (by nlinarith) (by nlinarith)]
    at e
  have e2 : 4 * Real.pi / 3 * ((s : ℝ) - t) = 0 := by linarith
  rcases mul_eq_zero.1 e2 with h3 | h3
  · linarith
  · exact Subtype.ext (by linarith)

/-- Each point of the circle left of `1 / 2` lies on the arc. -/
theorem exists_arcPoint_eq {w : Circle} (hw : (w : ℂ).re ≤ 1 / 2) : ∃ s, arcPoint s = w := by
  have hp := Real.pi_pos
  set u := Complex.arg ((w * Circle.exp (-Real.pi) : Circle) : ℂ) with hu
  have e : Circle.exp u = w * Circle.exp (-Real.pi) := Circle.exp_arg _
  have hre : Real.cos u = -(w : ℂ).re := by
    have := congrArg (fun z : Circle => (z : ℂ).re) e
    simp only [Circle.coe_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at this
    rw [this]
    simp [Complex.exp_neg, Complex.exp_pi_mul_I]
  have hul : |u| ≤ 2 * Real.pi / 3 := by
    by_contra hlt
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 2 * Real.pi / 3) (y := |u|) (by positivity)
      (Complex.abs_arg_le_pi _) (not_le.1 hlt)
    rw [cos_two_pi_div_three, Real.cos_abs, hre] at this
    linarith
  have hk : |3 / (4 * Real.pi) * u| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left hul (by positivity)).trans_eq ?_
    field_simp
    norm_num
  refine ⟨⟨1 / 2 + 3 / (4 * Real.pi) * u, by linarith [(abs_le.1 hk).1],
    by linarith [(abs_le.1 hk).2]⟩, ?_⟩
  rw [arcPoint, show Real.pi + 4 * Real.pi / 3 * (1 / 2 + 3 / (4 * Real.pi) * u - 1 / 2) =
    u + Real.pi by field_simp; ring, Circle.exp_add, e, mul_assoc, ← Circle.exp_add,
    neg_add_cancel, Circle.exp_zero, mul_one]

/-- A point of the upper half of the circle is `exp (i t)` with `t` the arccosine of its real
part. -/
theorem exp_arccos_re {z : Circle} (hz : 0 ≤ (z : ℂ).im) :
    Circle.exp (Real.arccos (z : ℂ).re) = z := by
  have hn : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply]
    exact Circle.normSq_coe z
  refine Circle.ext (Complex.ext ?_ ?_)
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_arccos (by nlinarith) (by nlinarith)]
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_arccos,
      show 1 - (z : ℂ).re ^ 2 = (z : ℂ).im ^ 2 by linarith, Real.sqrt_sq hz]

/-- The imaginary part of `band w` has the sign of that of `w`. -/
theorem exists_im_band_eq (w : Circle) : ∃ c : ℝ, 0 ≤ c ∧ (band w : ℂ).im = c * (w : ℂ).im := by
  refine ⟨max 0 (1 / 2 - (w : ℂ).re) / ‖bandVec 0 w‖, by positivity, ?_⟩
  change (bandVec 0 w / (‖bandVec 0 w‖ : ℂ)).im = _
  rw [Complex.div_ofReal_im]
  simp [bandVec]
  ring

/-- The angle of `band` along the arc, as a part of the full turn. -/
def turnPart (s : unitInterval) : ℝ :=
  if (s : ℝ) ≤ 1 / 2 then Real.arccos (band (arcPoint s) : ℂ).re / (2 * Real.pi)
  else 1 - Real.arccos (band (arcPoint s) : ℂ).re / (2 * Real.pi)

/-- In the middle of the arc `band` has the value `-1`. -/
theorem re_band_arcPoint_half {s : unitInterval} (hs : (s : ℝ) = 1 / 2) :
    (band (arcPoint s) : ℂ).re = -1 := by
  have h1 : (arcPoint s : ℂ) = -1 := by
    rw [arcPoint, hs]
    simp
  change (bandVec 0 (arcPoint s) / (‖bandVec 0 (arcPoint s)‖ : ℂ)).re = _
  have h2 : bandVec 0 (arcPoint s) = -1 := by
    rw [bandVec, h1]
    norm_num
  rw [h2]
  simp

/-- The angle is continuous. -/
theorem continuous_turnPart : Continuous turnPart := by
  have h : Continuous fun s => Real.arccos (band (arcPoint s) : ℂ).re / (2 * Real.pi) :=
    (Real.continuous_arccos.comp (Complex.continuous_re.comp (continuous_subtype_val.comp
      (band.continuous.comp continuous_arcPoint)))).div_const _
  refine Continuous.if_le h (continuous_const.sub h) continuous_subtype_val continuous_const
    fun s hs => ?_
  rw [re_band_arcPoint_half hs, Real.arccos_neg_one]
  field_simp
  norm_num

/-- Along the arc `band` turns by the angle `2 π turnPart`. -/
theorem exp_turnPart (s : unitInterval) :
    Circle.exp (2 * Real.pi * turnPart s) = band (arcPoint s) := by
  have hp := Real.pi_pos
  obtain ⟨c, hc, e⟩ := exists_im_band_eq (arcPoint s)
  rw [im_arcPoint] at e
  unfold turnPart
  split_ifs with hs
  · rw [mul_div_cancel₀ _ (by positivity)]
    refine exp_arccos_re ?_
    rw [e]
    exact mul_nonneg hc (neg_nonneg.2
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith [s.2.1])))
  · rw [mul_sub, mul_one, mul_div_cancel₀ _ (by positivity), sub_eq_add_neg, Circle.exp_add,
      Circle.exp_two_pi, one_mul, Circle.exp_neg, inv_eq_iff_eq_inv]
    have h2 : (band (arcPoint s) : ℂ).re = (((band (arcPoint s))⁻¹ : Circle) : ℂ).re := by simp
    rw [h2]
    refine exp_arccos_re ?_
    rw [Circle.coe_inv_eq_conj, Complex.conj_im, e, mul_neg, neg_neg]
    exact mul_nonneg hc (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [not_le.1 hs])
      (by nlinarith [s.2.2]))

/-- The angle begins at zero. -/
theorem turnPart_zero : turnPart 0 = 0 := by
  have hb : band (arcPoint 0) = 1 :=
    bandHomotopy_zero_of_half_le ((re_arcPoint_eq_half_iff 0).2 (Or.inl rfl)).ge
  rw [turnPart, if_pos (by norm_num), hb]
  simp

/-- The angle ends with the full turn. -/
theorem turnPart_one : turnPart 1 = 1 := by
  have hb : band (arcPoint 1) = 1 :=
    bandHomotopy_zero_of_half_le ((re_arcPoint_eq_half_iff 1).2 (Or.inr rfl)).ge
  rw [turnPart, if_neg (by norm_num), hb]
  simp

/-- The angle lies between zero and the full turn. -/
theorem turnPart_mem (s : unitInterval) : turnPart s ∈ unitInterval := by
  have hp := Real.pi_pos
  have h0 : 0 ≤ Real.arccos (band (arcPoint s) : ℂ).re / (2 * Real.pi) :=
    div_nonneg (Real.arccos_nonneg _) (by positivity)
  have h1 : Real.arccos (band (arcPoint s) : ℂ).re / (2 * Real.pi) ≤ 1 :=
    (div_le_one (by positivity)).2 ((Real.arccos_le_pi _).trans (by linarith))
  unfold turnPart
  split_ifs
  · exact ⟨h0, h1⟩
  · exact ⟨by linarith, by linarith⟩

/-- The angle takes no value twice. -/
theorem injective_turnPart : Function.Injective turnPart := by
  intro s t h
  have hb : band (arcPoint s) = band (arcPoint t) := by
    rw [← exp_turnPart, ← exp_turnPart, h]
  rcases eq_or_of_band_eq (re_arcPoint_le s) (re_arcPoint_le t) hb with h1 | ⟨h1, h2⟩
  · exact injective_arcPoint h1
  · rcases (re_arcPoint_eq_half_iff s).1 h1 with rfl | rfl <;>
      rcases (re_arcPoint_eq_half_iff t).1 h2 with rfl | rfl <;>
      simp_all [turnPart_zero, turnPart_one]

/-- The angle as a homeomorphism of the unit interval. -/
def turnHomeomorph : unitInterval ≃ₜ unitInterval :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun s => (⟨turnPart s, turnPart_mem s⟩ : unitInterval))
      ⟨fun _ _ h => injective_turnPart (congrArg Subtype.val h), fun t => by
        obtain ⟨s, hs⟩ := intermediate_value_univ (0 : unitInterval) 1 continuous_turnPart
          (show (t : ℝ) ∈ Icc (turnPart 0) (turnPart 1) by
            rw [turnPart_zero, turnPart_one]
            exact t.2)
        exact ⟨s, Subtype.ext hs⟩⟩)
    (continuous_turnPart.subtype_mk _)

/-- In the middle of the arc half of the turn is done. -/
theorem turnHomeomorph_half {s : unitInterval} (hs : (s : ℝ) = 1 / 2) : turnHomeomorph s = s := by
  refine Subtype.ext ?_
  change turnPart s = s
  rw [turnPart, if_pos hs.le, re_band_arcPoint_half hs, Real.arccos_neg_one, hs]
  field_simp

/-- On the closed disc of the chart the second coordinate lies right of `1 / 2`. -/
theorem half_lt_re_of_mem_cap {p : Circle × Circle} (hp : p ∈ cap) : 1 / 2 < (p.2 : ℂ).re := by
  obtain ⟨v, hv, rfl⟩ := hp
  have hv' : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.1 hv
  simp only [chart, StandardSurface.TorusChain.Genus.disc, StandardSurface.TorusChain.Genus.point,
    one_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  set u := StandardSurface.TorusChain.Genus.shrink v
  have hu : ‖u‖ ≤ 1 / 2 := by
    rw [StandardSurface.TorusChain.Genus.norm_shrink, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  have h1 : |u 1| ≤ 1 / 2 := (PiLp.norm_apply_le u 1).trans hu
  have := Real.one_sub_sq_div_two_le_cos (x := u 1)
  nlinarith [abs_le.1 h1, sq_abs (u 1)]

/-- The points whose second coordinate lies left of `1 / 2` are in the holed torus. -/
theorem mk_mem_holed {z w : Circle} (hw : (w : ℂ).re ≤ 1 / 2) : (z, w) ∈ holed :=
  (mem_holed_iff _).2 fun h =>
    not_lt.2 hw (half_lt_re_of_mem_cap (image_mono ball_subset_closedBall h))

/-- The annulus of the points whose second coordinate lies left of `1 / 2`, with the heights chosen
so that `band` turns uniformly. -/
def bandAnnulus (p : unitInterval × Circle) : ↥holed :=
  ⟨(p.2, arcPoint (turnHomeomorph.symm p.1)), mk_mem_holed (re_arcPoint_le _)⟩

/-- The curve `z ↦ (z, -1)` of the holed torus. -/
def bandCircle (z : Circle) : ↥holed := ⟨(z, Circle.exp Real.pi), mk_mem_holed (by norm_num)⟩

/-- The annulus of the twist is embedded. -/
theorem isEmbedding_bandAnnulus : IsEmbedding bandAnnulus := by
  refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
  · exact (continuous_snd.prodMk (continuous_arcPoint.comp
      (turnHomeomorph.symm.continuous.comp continuous_fst))).subtype_mk _
  · rintro ⟨t, z⟩ ⟨t', z'⟩ h
    have h1 := congrArg Subtype.val h
    exact Prod.ext (turnHomeomorph.symm.injective (injective_arcPoint (congrArg Prod.snd h1)))
      (congrArg Prod.fst h1)

/-- The twist `(z, w) ↦ (z k(w), w)` of the holed torus is the Dehn twist along the curve
`z ↦ (z, -1)`. -/
theorem isDehnTwistAlong_twist : IsDehnTwistAlong bandCircle twist := by
  refine ⟨bandAnnulus, isEmbedding_bandAnnulus, fun z => Subtype.ext (Prod.ext rfl ?_), fun t z =>
    Subtype.ext (Prod.ext ?_ rfl), fun p hp => Subtype.ext (Prod.ext ?_ rfl)⟩
  · change arcPoint (turnHomeomorph.symm _) = Circle.exp Real.pi
    rw [← turnHomeomorph_half (s := ⟨1 / 2, _⟩) rfl, turnHomeomorph.symm_apply_apply, arcPoint]
    norm_num
  · change z * band (arcPoint (turnHomeomorph.symm t)) = Circle.exp (2 * Real.pi * t) * z
    rw [← exp_turnPart, mul_comm]
    congr 3
    exact congrArg Subtype.val (turnHomeomorph.apply_symm_apply t)
  · change p.1.1 * band p.1.2 = p.1.1
    rcases le_total (1 / 2) (p.1.2 : ℂ).re with h | h
    · exact (congrArg (p.1.1 * ·) (bandHomotopy_zero_of_half_le h)).trans (mul_one _)
    · obtain ⟨s, hs⟩ := exists_arcPoint_eq h
      refine absurd ⟨(turnHomeomorph s, p.1.1), Subtype.ext (Prod.ext rfl ?_)⟩ hp
      change arcPoint (turnHomeomorph.symm (turnHomeomorph s)) = p.1.2
      rw [turnHomeomorph.symm_apply_apply, hs]

end Published3.Links.HoledTorusTwist

end
