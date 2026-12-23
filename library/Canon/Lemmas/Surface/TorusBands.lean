/-
A disc with two crossing bands in the torus.
-/
import Canon.Lemmas.Surface.MarkedPiece
import Canon.Lemmas.Surface.MarkedDisc
import Canon.Lemmas.Surface.TorusType

/-!
# The model of a handle: a disc with two crossing bands in the torus

In the torus `Circle × Circle` a disc around a point, a band through the first circle
direction and a band through the second one form a neighbourhood of the two coordinate circles,
whose complement is an open convex set in a chart around the opposite point.  So a disc with two
crossing bands is a torus with one boundary circle.  This file contains one lemma.

* `Surface.exists_crossed_bands_torus`: there are a marked disc `C` in the torus with eight
  sides `a₁, e₁, a₂, e₂, a₃, e₃, a₄, e₄` and two disjoint bands `H`, `V`, attached to `C` along
  `a₁, a₃` and along `a₂, a₄`, such that `C ∪ H ∪ V` is a marked piece of type `(1, 1, 0)` whose
  boundary circle is the chain `e₁, v₁, e₄, h₁, e₃, v₂, e₂, h₂` of the free sides.

## The construction

The torus is the quotient of the plane `ℂ` by the lattice `4 ℤ + 4 ℤ I`.  The disc `C` is the
image of the octagon `|x| ≤ 1`, `|y| ≤ 1`, `|x| + |y| ≤ 3/2` around `0`, the bands `H` and `V`
are the images of the rectangles `|x - 2| ≤ 1`, `|y| ≤ 1/2` and `|x| ≤ 1/2`, `|y - 2| ≤ 1`, and
the complement of `C ∪ H ∪ V` is the image of the open octagon `|x - 2| < 3/2`, `|y - 2| < 3/2`,
`|x - 2| + |y - 2| < 5/2`.  Each of these convex polygons is the image of the unit disc under
the radial map of its gauge, so that the arcs of its boundary circle between the directions of
its corners are its sides.
-/

open Set Function Metric Topology

noncomputable section

namespace Surface

/-! ### The covering of the torus by the plane -/

/-- The covering of the torus by the plane, of period `4` in both directions. -/
private def cov (z : ℂ) : Circle × Circle :=
  (Circle.exp (Real.pi / 2 * z.re), Circle.exp (Real.pi / 2 * z.im))

/-- The covering map is continuous. -/
private theorem continuous_cov : Continuous cov := by
  unfold cov
  fun_prop

/-- The covering map has period `4` in the first direction. -/
private theorem cov_sub_four (z : ℂ) : cov (z - 4) = cov z := by
  unfold cov
  refine Prod.ext (Circle.exp_eq_exp.2 ⟨-1, ?_⟩) ?_
  · simp only [Complex.sub_re, Complex.re_ofNat]
    push_cast
    ring
  · simp

/-- The covering map has period `4` in the second direction. -/
private theorem cov_sub_four_I (z : ℂ) : cov (z - 4 * Complex.I) = cov z := by
  unfold cov
  refine Prod.ext ?_ (Circle.exp_eq_exp.2 ⟨-1, ?_⟩)
  · simp
  · simp only [Complex.sub_im, Complex.mul_im, Complex.re_ofNat, Complex.I_im, mul_one,
      Complex.im_ofNat, Complex.I_re, mul_zero, add_zero]
    push_cast
    ring

/-- Two real numbers at distance less than `4` with the same image on the circle are equal. -/
private theorem eq_of_exp_eq {x y : ℝ}
    (h : Circle.exp (Real.pi / 2 * x) = Circle.exp (Real.pi / 2 * y)) (hxy : |x - y| < 4) :
    x = y := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hpi := Real.pi_pos
  have h1 : Real.pi * (x - y - 4 * m) = 0 := by linear_combination 2 * hm
  have h2 : x - y = 4 * m := by
    rcases mul_eq_zero.1 h1 with h3 | h3
    · exact absurd h3 hpi.ne'
    · linarith
  have h3 : |(m : ℝ)| < 1 := by
    rw [h2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hxy
    linarith
  have h4 : m = 0 := by
    have : |m| < 1 := by exact_mod_cast h3
    exact Int.abs_lt_one_iff.1 this
  rw [h4] at h2
  simp at h2
  linarith

/-- The covering map is injective on every square of side less than `4`. -/
private theorem cov_injOn {z w : ℂ} (h : cov z = cov w) (hre : |z.re - w.re| < 4)
    (him : |z.im - w.im| < 4) : z = w := by
  unfold cov at h
  exact Complex.ext (eq_of_exp_eq (congrArg Prod.fst h) hre)
    (eq_of_exp_eq (congrArg Prod.snd h) him)

/-- The distance from a point of the circle to the point `1` along the circle, in the unit in
which the circle has length `4`. -/
private def arcDist (a : Circle) : ℝ := 2 / Real.pi * Real.arccos (a : ℂ).re

/-- The real part of the point of the circle at the angle `t`. -/
private theorem exp_re (t : ℝ) : (Circle.exp t : ℂ).re = Real.cos t := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The image of `x`, with `|x| ≤ 2`, on the circle is at distance `|x|` from `1`. -/
private theorem arcDist_exp {x : ℝ} (hx : |x| ≤ 2) :
    arcDist (Circle.exp (Real.pi / 2 * x)) = |x| := by
  have hpi := Real.pi_pos
  unfold arcDist
  rw [exp_re, ← Real.cos_abs, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2),
    Real.arccos_cos (by positivity) (by nlinarith [abs_nonneg x])]
  field_simp

/-- The image of `2 + x`, with `|x| ≤ 2`, on the circle is at distance `2 - |x|` from `1`. -/
private theorem arcDist_exp_two {x : ℝ} (hx : |x| ≤ 2) :
    arcDist (Circle.exp (Real.pi / 2 * (2 + x))) = 2 - |x| := by
  have hpi := Real.pi_pos
  unfold arcDist
  rw [exp_re, show Real.pi / 2 * (2 + x) = Real.pi / 2 * x + Real.pi by ring, Real.cos_add_pi,
    Real.arccos_neg, ← Real.cos_abs, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2),
    Real.arccos_cos (by positivity) (by nlinarith [abs_nonneg x])]
  field_simp

/-- Every point of the circle is the image of a real number of absolute value at most `2`. -/
private theorem exists_exp_eq (a : Circle) :
    ∃ x : ℝ, |x| ≤ 2 ∧ Circle.exp (Real.pi / 2 * x) = a := by
  have hpi := Real.pi_pos
  refine ⟨2 / Real.pi * Complex.arg (a : ℂ), ?_, ?_⟩
  · rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi), div_mul_eq_mul_div,
      div_le_iff₀ hpi]
    have := Complex.abs_arg_le_pi (a : ℂ)
    linarith
  · rw [show Real.pi / 2 * (2 / Real.pi * Complex.arg (a : ℂ)) = Complex.arg (a : ℂ) by
      field_simp]
    exact Circle.exp_arg a

/-- Every point of the circle is the image of `2 + x` for a real number `x` of absolute value at
most `2`. -/
private theorem exists_exp_two_eq (a : Circle) :
    ∃ x : ℝ, |x| ≤ 2 ∧ Circle.exp (Real.pi / 2 * (2 + x)) = a := by
  obtain ⟨x, hx, rfl⟩ := exists_exp_eq a
  rw [abs_le] at hx
  rcases le_or_gt 0 x with h | h
  · exact ⟨x - 2, abs_le.2 ⟨by linarith, by linarith⟩, by rw [add_sub_cancel]⟩
  · refine ⟨x + 2, abs_le.2 ⟨by linarith, by linarith⟩, Circle.exp_eq_exp.2 ⟨1, ?_⟩⟩
    push_cast
    ring


/-! ### Gauges and their radial maps -/

/-- A gauge of the plane: a continuous function that is positively homogeneous of degree one and
bounds the absolute values of the two coordinates up to the factor `K`. -/
private structure IsGauge (N : ℂ → ℝ) (K : ℝ) : Prop where
  continuous : Continuous N
  smul : ∀ (r : ℝ) (z : ℂ), 0 ≤ r → N (r • z) = r * N z
  re_le : ∀ z : ℂ, |z.re| ≤ K * N z
  im_le : ∀ z : ℂ, |z.im| ≤ K * N z
  pos : 0 < K

/-- The radial map of a gauge `N`: it multiplies `z` by `‖z‖ / N z`, and so carries the unit
disc onto the set `N ≤ 1`. -/
private def radial (N : ℂ → ℝ) (z : ℂ) : ℂ := (‖z‖ / N z) • z

/-- The inverse of the radial map of a gauge `N`: it multiplies `w` by `N w / ‖w‖`. -/
private def radialInv (N : ℂ → ℝ) (w : ℂ) : ℂ := (N w / ‖w‖) • w

section Gauge

variable {N : ℂ → ℝ} {K : ℝ}

/-- A gauge takes nonnegative values. -/
private theorem IsGauge.nonneg (hN : IsGauge N K) (z : ℂ) : 0 ≤ N z := by
  have h := (abs_nonneg z.re).trans (hN.re_le z)
  exact nonneg_of_mul_nonneg_right h hN.pos

/-- A gauge bounds the norm. -/
private theorem IsGauge.norm_le (hN : IsGauge N K) (z : ℂ) : ‖z‖ ≤ 2 * K * N z := by
  have h := Complex.norm_le_abs_re_add_abs_im z
  linarith [hN.re_le z, hN.im_le z]

/-- A gauge is positive off the origin. -/
private theorem IsGauge.pos_of_ne (hN : IsGauge N K) {z : ℂ} (hz : z ≠ 0) : 0 < N z := by
  rcases (hN.nonneg z).lt_or_eq with h | h
  · exact h
  · exfalso
    have h1 := hN.norm_le z
    rw [← h, mul_zero] at h1
    exact hz (norm_le_zero_iff.1 h1)

/-- A gauge vanishes at the origin. -/
private theorem IsGauge.map_zero (hN : IsGauge N K) : N 0 = 0 := by
  have h := hN.smul 0 0 le_rfl
  simpa using h

/-- The gauge of the image of `z` under the radial map is the norm of `z`. -/
private theorem IsGauge.apply_radial (hN : IsGauge N K) (z : ℂ) : N (radial N z) = ‖z‖ := by
  unfold radial
  rcases eq_or_ne z 0 with rfl | hz
  · simp [hN.map_zero]
  · rw [hN.smul _ _ (div_nonneg (norm_nonneg z) (hN.nonneg z)),
      div_mul_cancel₀ _ (hN.pos_of_ne hz).ne']

/-- The norm of the image of `w` under the inverse radial map is the gauge of `w`. -/
private theorem IsGauge.norm_radialInv (hN : IsGauge N K) (w : ℂ) : ‖radialInv N w‖ = N w := by
  unfold radialInv
  rcases eq_or_ne w 0 with rfl | hw
  · simp [hN.map_zero]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hN.nonneg w) (norm_nonneg w)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw)]

/-- The inverse radial map undoes the radial map. -/
private theorem IsGauge.radialInv_radial (hN : IsGauge N K) (z : ℂ) :
    radialInv N (radial N z) = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [radialInv, radial]
  · have h1 := hN.pos_of_ne hz
    have h2 : 0 < ‖z‖ := norm_pos_iff.2 hz
    have h3 : ‖radial N z‖ = ‖z‖ / N z * ‖z‖ := by
      rw [radial, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg h2.le h1.le)]
    rw [radialInv, hN.apply_radial, h3, radial, smul_smul]
    have h4 : ‖z‖ / (‖z‖ / N z * ‖z‖) * (‖z‖ / N z) = 1 := by
      field_simp
    rw [h4, one_smul]

/-- The radial map undoes the inverse radial map. -/
private theorem IsGauge.radial_radialInv (hN : IsGauge N K) (w : ℂ) :
    radial N (radialInv N w) = w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [radialInv, radial]
  · have h1 := hN.pos_of_ne hw
    have h2 : 0 < ‖w‖ := norm_pos_iff.2 hw
    have h3 : N (radialInv N w) = N w / ‖w‖ * N w := by
      rw [radialInv, hN.smul _ _ (div_nonneg h1.le h2.le)]
    rw [radial, hN.norm_radialInv, h3, radialInv, smul_smul]
    have h4 : N w / (N w / ‖w‖ * N w) * (N w / ‖w‖) = 1 := by
      field_simp
    rw [h4, one_smul]

/-- The radial map of a gauge is injective. -/
private theorem IsGauge.radial_injective (hN : IsGauge N K) : Injective (radial N) :=
  LeftInverse.injective hN.radialInv_radial

/-- The radial map of a gauge is continuous. -/
private theorem IsGauge.continuous_radial (hN : IsGauge N K) : Continuous (radial N) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · refine continuousAt_of_locally_lipschitz zero_lt_one (2 * K) fun y _ => ?_
    have h0 : radial N 0 = 0 := by simp [radial]
    rw [h0, dist_zero_right, dist_zero_right]
    rcases eq_or_ne y 0 with rfl | hy
    · simp [radial]
    · have h1 := hN.pos_of_ne hy
      rw [radial, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (norm_nonneg y) h1.le)]
      have h2 : ‖y‖ / N y ≤ 2 * K := by
        rw [div_le_iff₀ h1]
        exact hN.norm_le y
      exact mul_le_mul_of_nonneg_right h2 (norm_nonneg y)
  · unfold radial
    exact (continuous_norm.continuousAt.div hN.continuous.continuousAt
      (hN.pos_of_ne hz).ne').smul continuousAt_id

/-- The radial map of a gauge carries a point `z` of norm one that is a positive multiple of a
point `w` of gauge one to `w`. -/
private theorem IsGauge.radial_eq (hN : IsGauge N K) {z w : ℂ} {r : ℝ} (hz : ‖z‖ = 1)
    (hr : 0 < r) (hzw : z = r • w) (hw : N w = 1) : radial N z = w := by
  rw [radial, hz, hzw, hN.smul r w hr.le, hw, mul_one, smul_smul, one_div,
    inv_mul_cancel₀ hr.ne', one_smul]

end Gauge


/-! ### Discs in the torus -/

section Disc

variable {N : ℂ → ℝ} {K : ℝ}

/-- The disc in the torus with centre the image of `c` and gauge `N`: the image of the closed
unit disc under the radial map of `N`, moved to `c` and projected to the torus. -/
private def disc (c : ℂ) (hN : IsGauge N K) : C(closedBall (0 : ℂ) 1, Circle × Circle) where
  toFun z := cov (c + radial N z)
  continuous_toFun :=
    continuous_cov.comp (continuous_const.add (hN.continuous_radial.comp continuous_subtype_val))

/-- The disc with centre `c` and gauge `N` consists of the images of the points `c + w` with
`N w ≤ 1`. -/
private theorem mem_range_disc (c : ℂ) (hN : IsGauge N K) (x : Circle × Circle) :
    x ∈ range (disc c hN) ↔ ∃ w : ℂ, N w ≤ 1 ∧ cov (c + w) = x := by
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨radial N z, ?_, rfl⟩
    rw [hN.apply_radial]
    exact mem_closedBall_zero_iff.1 z.2
  · rintro ⟨w, hw, rfl⟩
    refine ⟨⟨radialInv N w, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, hN.norm_radialInv]
      exact hw
    · show cov (c + radial N (radialInv N w)) = cov (c + w)
      rw [hN.radial_radialInv]

/-- The disc with centre `c` and gauge `N` is embedded when the set `N ≤ 1` lies in a square of
side less than `4`. -/
private theorem injective_disc (c : ℂ) (hN : IsGauge N K) (hK : K < 2) :
    Injective (disc c hN) := by
  intro z z' h
  have hz : N (radial N z) ≤ 1 := by
    rw [hN.apply_radial]
    exact mem_closedBall_zero_iff.1 z.2
  have hz' : N (radial N z') ≤ 1 := by
    rw [hN.apply_radial]
    exact mem_closedBall_zero_iff.1 z'.2
  have hKp := hN.pos
  have h1 : c + radial N z = c + radial N z' := by
    refine cov_injOn h ?_ ?_
    · have ha := hN.re_le (radial N z)
      have hb := hN.re_le (radial N z')
      rw [abs_le] at ha hb
      simp only [Complex.add_re]
      rw [abs_lt]
      constructor <;> nlinarith
    · have ha := hN.im_le (radial N z)
      have hb := hN.im_le (radial N z')
      rw [abs_le] at ha hb
      simp only [Complex.add_im]
      rw [abs_lt]
      constructor <;> nlinarith
  exact Subtype.ext (hN.radial_injective (add_left_cancel h1))

end Disc

/-! ### The angle of the corners and the sides -/

/-- The angle under which half of a side of length `1` is seen from a centre at distance `1`. -/
private def γ : ℝ := Real.arctan (1 / 2)

/-- The corner angle is positive. -/
private theorem γ_pos : 0 < γ := by
  unfold γ
  rw [← Real.arctan_zero]
  exact Real.arctan_strictMono (by norm_num)

/-- The corner angle is less than an eighth of a turn. -/
private theorem γ_lt : γ < Real.pi / 4 := by
  unfold γ
  rw [← Real.arctan_one]
  exact Real.arctan_strictMono (by norm_num)

/-- The tangent of the corner angle is `1/2`. -/
private theorem tan_γ : Real.tan γ = 1 / 2 := Real.tan_arctan _

/-- The cosine of the corner angle is twice its sine. -/
private theorem cos_γ : Real.cos γ = 2 * Real.sin γ := by
  have h := tan_γ
  have hc : 0 < Real.cos γ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [γ_pos, Real.pi_pos], by linarith [γ_lt, Real.pi_pos]⟩
  rw [Real.tan_eq_sin_div_cos, div_eq_iff hc.ne'] at h
  linarith

/-- The sine of the corner angle is positive. -/
private theorem sin_γ_pos : 0 < Real.sin γ :=
  Real.sin_pos_of_pos_of_lt_pi γ_pos (by linarith [γ_lt, Real.pi_pos])

/-- Within the corner angle of a side the cosine is positive and the tangent is at most `1/2`
in absolute value. -/
private theorem cos_pos_and_abs_tan_le {φ : ℝ} (h : |φ| ≤ γ) :
    0 < Real.cos φ ∧ |Real.tan φ| ≤ 1 / 2 := by
  have hpi := Real.pi_pos
  have hγ := γ_lt
  rw [abs_le] at h
  have hm : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hγm : γ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [γ_pos], by linarith⟩
  have hγm' : -γ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith [γ_pos]⟩
  refine ⟨Real.cos_pos_of_mem_Ioo hm, abs_le.2 ⟨?_, ?_⟩⟩
  · have := Real.strictMonoOn_tan.monotoneOn hγm' hm h.1
    rwa [Real.tan_neg, tan_γ] at this
  · have := Real.strictMonoOn_tan.monotoneOn hm hγm h.2
    rwa [tan_γ] at this

/-- Between the corner angles of a side and of the opposite side, the cosine is at most twice
the sine. -/
private theorem abs_cos_le_of_mem {φ : ℝ} (h1 : γ ≤ φ) (h2 : φ ≤ Real.pi - γ) :
    |Real.cos φ| ≤ 2 * Real.sin φ := by
  have hpi := Real.pi_pos
  have hγ := γ_lt
  have hγ0 := γ_pos
  have hs := sin_γ_pos
  have ha : 0 ≤ Real.sin (φ - γ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hb : 0 ≤ Real.sin (φ + γ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [Real.sin_sub, cos_γ] at ha
  rw [Real.sin_add, cos_γ] at hb
  rw [abs_le]
  constructor <;> nlinarith

/-- Between the corner angles `m π + γ` and `(m + 1) π - γ`, the absolute value of the cosine is
at most twice that of the sine. -/
private theorem abs_cos_le_abs_sin {θ : ℝ} (m : ℤ) (h1 : m * Real.pi + γ ≤ θ)
    (h2 : θ ≤ (m + 1) * Real.pi - γ) : |Real.cos θ| ≤ 2 * |Real.sin θ| := by
  have h := abs_cos_le_of_mem (φ := θ - m * Real.pi) (by linarith) (by linarith)
  have hc : Real.cos θ = (-1) ^ m * Real.cos (θ - m * Real.pi) := by
    rw [← Real.cos_add_int_mul_pi (θ - m * Real.pi) m, sub_add_cancel]
  have hs : Real.sin θ = (-1) ^ m * Real.sin (θ - m * Real.pi) := by
    rw [← Real.sin_add_int_mul_pi (θ - m * Real.pi) m, sub_add_cancel]
  have hone : |((-1 : ℝ)) ^ m| = 1 := by
    rw [abs_zpow, abs_neg, abs_one, one_zpow]
  rw [hc, hs, abs_mul, abs_mul, hone, one_mul, one_mul]
  exact h.trans (by linarith [le_abs_self (Real.sin (θ - m * Real.pi))])

/-- Between the corner angles `m π + π / 2 + γ` and `(m + 1) π + π / 2 - γ`, the absolute value
of the sine is at most twice that of the cosine. -/
private theorem abs_sin_le_abs_cos {θ : ℝ} (m : ℤ) (h1 : m * Real.pi + Real.pi / 2 + γ ≤ θ)
    (h2 : θ ≤ (m + 1) * Real.pi + Real.pi / 2 - γ) : |Real.sin θ| ≤ 2 * |Real.cos θ| := by
  have h := abs_cos_le_abs_sin (θ := θ - Real.pi / 2) m (by linarith) (by linarith)
  rwa [Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, abs_neg] at h


/-- The angle of the point of parameter `s` of a side, seen from the centre, lies within the
corner angle. -/
private theorem abs_param_le (s : unitInterval) : |(2 * (s : ℝ) - 1) * γ| ≤ γ := by
  have h0 := s.2.1
  have h1 := s.2.2
  have hγ := γ_pos
  rw [abs_le]
  constructor <;> nlinarith

/-- The side of length `1` at distance `1` from the centre `c` in the direction `ρ`, run through
at constant angular speed as seen from `c`, counterclockwise. -/
private def side (c ρ : ℂ) : C(unitInterval, Circle × Circle) where
  toFun s := cov (c + ρ * (1 + Real.tan ((2 * (s : ℝ) - 1) * γ) * Complex.I))
  continuous_toFun := by
    have hcont : Continuous fun s : unitInterval => Real.tan ((2 * (s : ℝ) - 1) * γ) := by
      refine Real.continuousOn_tan_Ioo.comp_continuous (by fun_prop) fun s => ?_
      have h := abs_le.1 (abs_param_le s)
      have hγ := γ_lt
      have hpi := Real.pi_pos
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    exact continuous_cov.comp (continuous_const.add (continuous_const.mul
      (continuous_const.add ((Complex.continuous_ofReal.comp hcont).mul continuous_const))))

/-- The point of parameter `s` of a side. -/
private theorem side_apply (c ρ : ℂ) (s : unitInterval) :
    side c ρ s = cov (c + ρ * (1 + Real.tan ((2 * (s : ℝ) - 1) * γ) * Complex.I)) := rfl

/-- The arc of the boundary of a disc between the two corners of a side is that side. -/
private theorem discArc_disc {N : ℂ → ℝ} {K : ℝ} (c : ℂ) (hN : IsGauge N K) {ψ : ℝ} {ρ : ℂ}
    (hρ : Complex.exp (ψ * Complex.I) = ρ)
    (hside : ∀ τ : ℝ, |τ| ≤ 1 / 2 → N (ρ * (1 + τ * Complex.I)) = 1) :
    discArc (disc c hN) (ψ - γ) (ψ + γ) = side c ρ := by
  refine ContinuousMap.ext fun s => ?_
  obtain ⟨hc, ht⟩ := cos_pos_and_abs_tan_le (abs_param_le s)
  set φ : ℝ := (2 * (s : ℝ) - 1) * γ with hφ
  show cov (c + radial N ((angleArc (ψ - γ) (ψ + γ) s : Circle) : ℂ)) =
    cov (c + ρ * (1 + Real.tan φ * Complex.I))
  have hz : ((angleArc (ψ - γ) (ψ + γ) s : Circle) : ℂ) =
      Real.cos φ • (ρ * (1 + Real.tan φ * Complex.I)) := by
    have h1 : (angleArc (ψ - γ) (ψ + γ) s : Circle) = Circle.exp (ψ + φ) := by
      show Circle.exp ((1 - (s : ℝ)) * (ψ - γ) + s * (ψ + γ)) = Circle.exp (ψ + φ)
      rw [hφ]
      ring_nf
    rw [h1, Circle.coe_exp, Complex.real_smul, Real.tan_eq_sin_div_cos]
    push_cast
    rw [add_mul, Complex.exp_add, hρ, Complex.exp_mul_I]
    have hc' : (Real.cos φ : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    push_cast at hc' ⊢
    field_simp
  rw [hN.radial_eq (by rw [Circle.norm_coe]) hc hz (hside _ ht)]

/-- A side run through backwards is the side of the neighbouring disc, when the two discs are
mirror images of each other in the side. -/
private theorem reverseArc_side {c ρ c' ρ' : ℂ}
    (h : ∀ τ : ℝ, cov (c + ρ * (1 - τ * Complex.I)) = cov (c' + ρ' * (1 + τ * Complex.I))) :
    reverseArc (side c ρ) = side c' ρ' := by
  refine ContinuousMap.ext fun s => ?_
  rw [reverseArc_apply, side_apply, side_apply, ← h]
  congr 3
  rw [unitInterval.coe_symm_eq, show (2 * (1 - (s : ℝ)) - 1) * γ = -((2 * (s : ℝ) - 1) * γ) by ring,
    Real.tan_neg]
  push_cast
  ring

/-- The points of a side. -/
private theorem mem_range_side (c ρ : ℂ) (x : Circle × Circle) :
    x ∈ range (side c ρ) ↔ ∃ τ : ℝ, |τ| ≤ 1 / 2 ∧ cov (c + ρ * (1 + τ * Complex.I)) = x := by
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨_, (cos_pos_and_abs_tan_le (abs_param_le s)).2, rfl⟩
  · rintro ⟨τ, hτ, rfl⟩
    have hγ := γ_pos
    have h1 : |Real.arctan τ| ≤ γ := by
      rw [abs_le] at hτ ⊢
      constructor
      · rw [γ, ← Real.arctan_neg]
        exact Real.arctan_strictMono.monotone hτ.1
      · exact Real.arctan_strictMono.monotone hτ.2
    rw [abs_le] at h1
    refine ⟨⟨(Real.arctan τ / γ + 1) / 2, ?_, ?_⟩, ?_⟩
    · have : -1 ≤ Real.arctan τ / γ := by
        rw [le_div_iff₀ hγ]
        linarith [h1.1]
      linarith
    · have : Real.arctan τ / γ ≤ 1 := by
        rw [div_le_iff₀ hγ]
        linarith [h1.2]
      linarith
    · rw [side_apply]
      have h2 : (2 * ((Real.arctan τ / γ + 1) / 2) - 1) * γ = Real.arctan τ := by
        field_simp
        ring
      simp only [h2, Real.tan_arctan]


/-! ### The four gauges of the model -/

/-- The gauge of the octagon `|x| ≤ 1`, `|y| ≤ 1`, `|x| + |y| ≤ 3/2`. -/
private def gaugeC (z : ℂ) : ℝ := max (max |z.re| |z.im|) (2 / 3 * (|z.re| + |z.im|))

/-- The gauge of the rectangle `|x| ≤ 1`, `|y| ≤ 1/2`. -/
private def gaugeH (z : ℂ) : ℝ := max |z.re| (2 * |z.im|)

/-- The gauge of the rectangle `|x| ≤ 1/2`, `|y| ≤ 1`. -/
private def gaugeV (z : ℂ) : ℝ := max (2 * |z.re|) |z.im|

/-- The gauge of the octagon `|x| ≤ 3/2`, `|y| ≤ 3/2`, `|x| + |y| ≤ 5/2`. -/
private def gaugeW (z : ℂ) : ℝ :=
  max (max (2 / 3 * |z.re|) (2 / 3 * |z.im|)) (2 / 5 * (|z.re| + |z.im|))

/-- The gauge of the octagon of the disc is a gauge. -/
private theorem isGauge_gaugeC : IsGauge gaugeC 1 where
  continuous := by
    unfold gaugeC
    fun_prop
  smul r z hr := by
    simp only [gaugeC, Complex.smul_re, Complex.smul_im, smul_eq_mul, abs_mul, abs_of_nonneg hr]
    rw [mul_max_of_nonneg _ _ hr, mul_max_of_nonneg _ _ hr]
    congr 1
    ring
  re_le z := by
    rw [one_mul]
    exact (le_max_left _ _).trans (le_max_left _ _)
  im_le z := by
    rw [one_mul]
    exact (le_max_right _ _).trans (le_max_left _ _)
  pos := one_pos

/-- The gauge of the rectangle of the first band is a gauge. -/
private theorem isGauge_gaugeH : IsGauge gaugeH 1 where
  continuous := by
    unfold gaugeH
    fun_prop
  smul r z hr := by
    simp only [gaugeH, Complex.smul_re, Complex.smul_im, smul_eq_mul, abs_mul, abs_of_nonneg hr]
    rw [mul_max_of_nonneg _ _ hr]
    congr 1
    ring
  re_le z := by
    rw [one_mul]
    exact le_max_left _ _
  im_le z := by
    rw [one_mul]
    exact le_trans (by linarith [abs_nonneg z.im]) (le_max_right _ _)
  pos := one_pos

/-- The gauge of the rectangle of the second band is a gauge. -/
private theorem isGauge_gaugeV : IsGauge gaugeV 1 where
  continuous := by
    unfold gaugeV
    fun_prop
  smul r z hr := by
    simp only [gaugeV, Complex.smul_re, Complex.smul_im, smul_eq_mul, abs_mul, abs_of_nonneg hr]
    rw [mul_max_of_nonneg _ _ hr]
    congr 1
    ring
  re_le z := by
    rw [one_mul]
    exact le_trans (by linarith [abs_nonneg z.re]) (le_max_left _ _)
  im_le z := by
    rw [one_mul]
    exact le_max_right _ _
  pos := one_pos

/-- The gauge of the octagon of the complement is a gauge. -/
private theorem isGauge_gaugeW : IsGauge gaugeW (3 / 2) where
  continuous := by
    unfold gaugeW
    fun_prop
  smul r z hr := by
    simp only [gaugeW, Complex.smul_re, Complex.smul_im, smul_eq_mul, abs_mul, abs_of_nonneg hr]
    rw [mul_max_of_nonneg _ _ hr, mul_max_of_nonneg _ _ hr]
    congr 1
    · congr 1 <;> ring
    · ring
  re_le z := by
    have h : 2 / 3 * |z.re| ≤ gaugeW z := (le_max_left _ _).trans (le_max_left _ _)
    linarith
  im_le z := by
    have h : 2 / 3 * |z.im| ≤ gaugeW z := (le_max_right _ _).trans (le_max_left _ _)
    linarith
  pos := by norm_num

/-- The three gauges of the discs at a point given by its coordinates. -/
private theorem gauge_mk (a b : ℝ) :
    gaugeC (a + b * Complex.I) = max (max |a| |b|) (2 / 3 * (|a| + |b|)) ∧
      gaugeH (a + b * Complex.I) = max |a| (2 * |b|) ∧
      gaugeV (a + b * Complex.I) = max (2 * |a|) |b| := by
  simp [gaugeC, gaugeH, gaugeV]

/-- The gauge of the octagon is one on its four sides of length `1`. -/
private theorem gaugeC_side (k : ℕ) {τ : ℝ} (hτ : |τ| ≤ 1 / 2) :
    gaugeC (Complex.I ^ k * (1 + τ * Complex.I)) = 1 := by
  have hI : ∀ z : ℂ, gaugeC (Complex.I * z) = gaugeC z := by
    intro z
    simp only [gaugeC, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub,
      abs_neg, Complex.mul_im, zero_add]
    rw [max_comm |z.im| |z.re|, add_comm |z.im| |z.re|]
  have hk : ∀ z : ℂ, gaugeC (Complex.I ^ k * z) = gaugeC z := by
    intro z
    induction k with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_assoc, hI, ih]
  have h1 : (1 : ℂ) + τ * Complex.I = ((1 : ℝ) : ℂ) + τ * Complex.I := by simp
  rw [hk, h1, (gauge_mk 1 τ).1, abs_one]
  have h0 := abs_nonneg τ
  rw [max_eq_left (hτ.trans (by norm_num)), max_eq_left (by linarith)]

/-- The gauge of the horizontal band is one on its two short sides. -/
private theorem gaugeH_side (m : ℕ) {τ : ℝ} (hτ : |τ| ≤ 1 / 2) :
    gaugeH (Complex.I ^ (2 * m) * (1 + τ * Complex.I)) = 1 := by
  have h2 : Complex.I ^ (2 * m) = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by
    rw [pow_mul, Complex.I_sq]
    push_cast
    rfl
  have h1 : Complex.I ^ (2 * m) * (1 + τ * Complex.I) =
      (((-1 : ℝ) ^ m : ℝ) : ℂ) + (((-1 : ℝ) ^ m * τ : ℝ) : ℂ) * Complex.I := by
    rw [h2]
    push_cast
    ring
  have h3 : |(-1 : ℝ) ^ m| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
  rw [h1, (gauge_mk _ _).2.1, abs_mul, h3, one_mul]
  exact max_eq_left (by linarith)

/-- The gauge of the vertical band is one on its two short sides. -/
private theorem gaugeV_side (m : ℕ) {τ : ℝ} (hτ : |τ| ≤ 1 / 2) :
    gaugeV (Complex.I ^ (2 * m + 1) * (1 + τ * Complex.I)) = 1 := by
  have h2 : Complex.I ^ (2 * m + 1) = (((-1 : ℝ) ^ m : ℝ) : ℂ) * Complex.I := by
    rw [pow_succ, pow_mul, Complex.I_sq]
    push_cast
    rfl
  have h1 : Complex.I ^ (2 * m + 1) * (1 + τ * Complex.I) =
      ((-((-1 : ℝ) ^ m * τ) : ℝ) : ℂ) + (((-1 : ℝ) ^ m : ℝ) : ℂ) * Complex.I := by
    rw [h2]
    push_cast
    linear_combination ((-1 : ℂ) ^ m * τ) * Complex.I_mul_I
  have h3 : |(-1 : ℝ) ^ m| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
  rw [h1, (gauge_mk _ _).2.2, abs_neg, abs_mul, h3, one_mul]
  exact max_eq_right (by linarith)

/-! ### The angles of the corners -/

/-- The angle of the `k`-th corner of a disc whose sides of length `1` are seen from the centre
in the directions `(k₀ + d m) π / 2`: the corners come in pairs, at the angle `γ` before and
after each of these directions. -/
private def ang (k₀ d k : ℕ) : ℝ :=
  ((k₀ + d * (k / 2) : ℕ) : ℝ) * (Real.pi / 2) + (-1) ^ (k + 1) * γ

/-- The corner before the `m`-th side. -/
private theorem ang_even (k₀ d m : ℕ) :
    ang k₀ d (2 * m) = ((k₀ + d * m : ℕ) : ℝ) * (Real.pi / 2) - γ := by
  unfold ang
  rw [Nat.mul_div_cancel_left m two_pos, pow_succ, pow_mul]
  norm_num
  ring

/-- The corner after the `m`-th side. -/
private theorem ang_odd (k₀ d m : ℕ) :
    ang k₀ d (2 * m + 1) = ((k₀ + d * m : ℕ) : ℝ) * (Real.pi / 2) + γ := by
  unfold ang
  have h : (2 * m + 1) / 2 = m := by omega
  rw [h, pow_succ, pow_succ, pow_mul]
  norm_num

/-- The angles of the corners increase. -/
private theorem ang_lt (k₀ : ℕ) {d : ℕ} (hd : 1 ≤ d) (k : ℕ) : ang k₀ d k < ang k₀ d (k + 1) := by
  have hγ := γ_pos
  have hγ' := γ_lt
  have hpi := Real.pi_pos
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [ang_even, ang_odd]
    linarith
  · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, ang_odd, ang_even]
    push_cast
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [mul_nonneg (sub_nonneg.2 h1) hpi.le]

/-- After `n` sides with `d n = 4` the corners have gone once around the disc. -/
private theorem ang_end (k₀ d n : ℕ) (h : d * n = 4) :
    ang k₀ d (2 * n) = ang k₀ d 0 + 2 * Real.pi := by
  have h0 : ang k₀ d 0 = ((k₀ : ℕ) : ℝ) * (Real.pi / 2) - γ := by
    simpa using ang_even k₀ d 0
  have h1 : (d : ℝ) * n = 4 := by exact_mod_cast h
  rw [ang_even, h0]
  push_cast
  linear_combination (Real.pi / 2) * h1

/-- The point of the unit circle at the angle `n π / 2` is `I ^ n`. -/
private theorem exp_nat_mul_pi_div_two (n : ℕ) :
    Complex.exp ((((n : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) = Complex.I ^ n := by
  have h : Complex.I ^ n = Complex.exp (n * (Real.pi / 2 * Complex.I)) := by
    rw [Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
  rw [h]
  congr 1
  push_cast
  ring

/-- The arc of the boundary of a disc between the two corners at the direction
`(k₀ + d m) π / 2` is the side in this direction. -/
private theorem discArc_ang {N : ℂ → ℝ} {K : ℝ} (c : ℂ) (hN : IsGauge N K) (k₀ d m : ℕ)
    (hside : ∀ τ : ℝ, |τ| ≤ 1 / 2 → N (Complex.I ^ (k₀ + d * m) * (1 + τ * Complex.I)) = 1) :
    discArc (disc c hN) (ang k₀ d (2 * m)) (ang k₀ d (2 * m + 1)) =
      side c (Complex.I ^ (k₀ + d * m)) := by
  rw [ang_even, ang_odd]
  exact discArc_disc c hN (exp_nat_mul_pi_div_two _) hside

/-- A point of an arc of the boundary of a disc, in polar coordinates around the centre. -/
private theorem discArc_apply_eq {N : ℂ → ℝ} {K : ℝ} (c : ℂ) (hN : IsGauge N K) {θ₀ θ₁ : ℝ}
    (h : θ₀ ≤ θ₁) (s : unitInterval) :
    ∃ θ r : ℝ, θ₀ ≤ θ ∧ θ ≤ θ₁ ∧ 0 < r ∧
      N (((r * Real.cos θ : ℝ) : ℂ) + ((r * Real.sin θ : ℝ) : ℂ) * Complex.I) = 1 ∧
      discArc (disc c hN) θ₀ θ₁ s =
        cov (c + (((r * Real.cos θ : ℝ) : ℂ) + ((r * Real.sin θ : ℝ) : ℂ) * Complex.I)) := by
  have h0 := s.2.1
  have h1 := s.2.2
  set θ : ℝ := (1 - (s : ℝ)) * θ₀ + s * θ₁ with hθ
  set z : ℂ := Complex.exp (θ * Complex.I) with hz
  have hz1 : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have hNz := hN.pos_of_ne hz0
  have hw : ((1 / N z * Real.cos θ : ℝ) : ℂ) + ((1 / N z * Real.sin θ : ℝ) : ℂ) * Complex.I =
      (1 / N z) • z := by
    rw [hz, Complex.exp_mul_I, Complex.real_smul]
    push_cast
    ring
  refine ⟨θ, 1 / N z, ?_, ?_, by positivity, ?_, ?_⟩
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 h)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h)]
  · rw [hw, hN.smul _ _ (by positivity)]
    field_simp
  · rw [hw]
    show cov (c + radial N ((angleArc θ₀ θ₁ s : Circle) : ℂ)) = cov (c + (1 / N z) • z)
    have h2 : ((angleArc θ₀ θ₁ s : Circle) : ℂ) = z := by
      show ((Circle.exp ((1 - (s : ℝ)) * θ₀ + s * θ₁) : Circle) : ℂ) = z
      rw [Circle.coe_exp]
    rw [h2, radial, hz1]

/-- Between two corners a quarter turn apart, each of the cosine and the sine is at most twice
the other in absolute value. -/
private theorem abs_cos_sin_le {θ : ℝ} (m : ℕ) (h1 : (m : ℝ) * (Real.pi / 2) + γ ≤ θ)
    (h2 : θ ≤ ((m + 1 : ℕ) : ℝ) * (Real.pi / 2) - γ) :
    |Real.cos θ| ≤ 2 * |Real.sin θ| ∧ |Real.sin θ| ≤ 2 * |Real.cos θ| := by
  have hpi := Real.pi_pos
  have hγ := γ_pos
  push_cast at h2
  rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
  · push_cast at h1 h2
    constructor
    · refine abs_cos_le_abs_sin (n : ℤ) ?_ ?_ <;> push_cast <;> linarith
    · refine abs_sin_le_abs_cos ((n : ℤ) - 1) ?_ ?_ <;> push_cast <;> linarith
  · push_cast at h1 h2
    constructor
    · refine abs_cos_le_abs_sin (n : ℤ) ?_ ?_ <;> push_cast <;> linarith
    · refine abs_sin_le_abs_cos (n : ℤ) ?_ ?_ <;> push_cast <;> linarith

/-! ### The disc and the two bands -/

/-- The disc of the model: the octagon around the origin. -/
private def discC : C(closedBall (0 : ℂ) 1, Circle × Circle) := disc 0 isGauge_gaugeC

/-- The band through the first circle direction: the rectangle around the point `2`. -/
private def discH : C(closedBall (0 : ℂ) 1, Circle × Circle) := disc 2 isGauge_gaugeH

/-- The band through the second circle direction: the rectangle around the point `2 I`. -/
private def discV : C(closedBall (0 : ℂ) 1, Circle × Circle) :=
  disc (2 * Complex.I) isGauge_gaugeV

/-- The octagon is a marked disc whose chain consists of its four sides of length `1` and the
four diagonal sides between them. -/
private theorem isMarked_discC :
    IsMarked (range discC)
      [side 0 (Complex.I ^ 0), discArc discC (ang 0 1 1) (ang 0 1 2),
        side 0 (Complex.I ^ 1), discArc discC (ang 0 1 3) (ang 0 1 4),
        side 0 (Complex.I ^ 2), discArc discC (ang 0 1 5) (ang 0 1 6),
        side 0 (Complex.I ^ 3), discArc discC (ang 0 1 7) (ang 0 1 8)] 0 0 := by
  have h := isMarked_range_closedBall discC (injective_disc 0 isGauge_gaugeC (by norm_num))
    (r := 8) (by norm_num) (ang 0 1) (fun a _ => ang_lt 0 le_rfl a) (ang_end 0 1 4 (by norm_num))
  have e0 : discArc discC (ang 0 1 0) (ang 0 1 1) = side 0 (Complex.I ^ 0) :=
    discArc_ang 0 isGauge_gaugeC 0 1 0 fun τ hτ => gaugeC_side _ hτ
  have e1 : discArc discC (ang 0 1 2) (ang 0 1 3) = side 0 (Complex.I ^ 1) :=
    discArc_ang 0 isGauge_gaugeC 0 1 1 fun τ hτ => gaugeC_side _ hτ
  have e2 : discArc discC (ang 0 1 4) (ang 0 1 5) = side 0 (Complex.I ^ 2) :=
    discArc_ang 0 isGauge_gaugeC 0 1 2 fun τ hτ => gaugeC_side _ hτ
  have e3 : discArc discC (ang 0 1 6) (ang 0 1 7) = side 0 (Complex.I ^ 3) :=
    discArc_ang 0 isGauge_gaugeC 0 1 3 fun τ hτ => gaugeC_side _ hτ
  rw [← e0, ← e1, ← e2, ← e3]
  exact h

/-- The first side of the octagon, reversed, is a side of the first band. -/
private theorem reverseArc_side_zero :
    reverseArc (side 0 (Complex.I ^ 0)) = side 2 (Complex.I ^ 2) :=
  reverseArc_side fun τ => by
    congr 1
    rw [pow_zero, Complex.I_sq]
    ring

/-- The second side of the octagon, reversed, is a side of the second band. -/
private theorem reverseArc_side_one :
    reverseArc (side 0 (Complex.I ^ 1)) = side (2 * Complex.I) (Complex.I ^ 3) :=
  reverseArc_side fun τ => by
    congr 1
    rw [pow_one, Complex.I_pow_three]
    ring

/-- The third side of the octagon, reversed, is a side of the first band. -/
private theorem reverseArc_side_two :
    reverseArc (side 0 (Complex.I ^ 2)) = side 2 (Complex.I ^ 4) :=
  reverseArc_side fun τ => by
    rw [← cov_sub_four (2 + Complex.I ^ 4 * (1 + τ * Complex.I))]
    congr 1
    rw [Complex.I_sq, Complex.I_pow_four]
    ring

/-- The fourth side of the octagon, reversed, is a side of the second band. -/
private theorem reverseArc_side_three :
    reverseArc (side 0 (Complex.I ^ 3)) = side (2 * Complex.I) (Complex.I ^ 5) :=
  reverseArc_side fun τ => by
    rw [← cov_sub_four_I (2 * Complex.I + Complex.I ^ 5 * (1 + τ * Complex.I))]
    congr 1
    rw [show Complex.I ^ 5 = Complex.I ^ 4 * Complex.I from pow_succ _ 4, Complex.I_pow_three,
      Complex.I_pow_four]
    ring

/-- The first band is a marked disc whose chain consists of the first and the third side of the
octagon, reversed, and its two long sides. -/
private theorem isMarked_discH :
    IsMarked (range discH)
      [reverseArc (side 0 (Complex.I ^ 0)), discArc discH (ang 2 2 1) (ang 2 2 2),
        reverseArc (side 0 (Complex.I ^ 2)), discArc discH (ang 2 2 3) (ang 2 2 4)] 0 0 := by
  have h := isMarked_range_closedBall discH (injective_disc 2 isGauge_gaugeH (by norm_num))
    (r := 4) (by norm_num) (ang 2 2) (fun a _ => ang_lt 2 one_le_two a)
    (ang_end 2 2 2 (by norm_num))
  have e0 : discArc discH (ang 2 2 0) (ang 2 2 1) = side 2 (Complex.I ^ 2) :=
    discArc_ang 2 isGauge_gaugeH 2 2 0 fun τ hτ => gaugeH_side 1 hτ
  have e1 : discArc discH (ang 2 2 2) (ang 2 2 3) = side 2 (Complex.I ^ 4) :=
    discArc_ang 2 isGauge_gaugeH 2 2 1 fun τ hτ => gaugeH_side 2 hτ
  rw [reverseArc_side_zero, reverseArc_side_two, ← e0, ← e1]
  exact h

/-- The second band is a marked disc whose chain consists of the second and the fourth side of
the octagon, reversed, and its two long sides. -/
private theorem isMarked_discV :
    IsMarked (range discV)
      [reverseArc (side 0 (Complex.I ^ 1)), discArc discV (ang 3 2 1) (ang 3 2 2),
        reverseArc (side 0 (Complex.I ^ 3)), discArc discV (ang 3 2 3) (ang 3 2 4)] 0 0 := by
  have h := isMarked_range_closedBall discV
    (injective_disc (2 * Complex.I) isGauge_gaugeV (by norm_num))
    (r := 4) (by norm_num) (ang 3 2) (fun a _ => ang_lt 3 one_le_two a)
    (ang_end 3 2 2 (by norm_num))
  have e0 : discArc discV (ang 3 2 0) (ang 3 2 1) = side (2 * Complex.I) (Complex.I ^ 3) :=
    discArc_ang (2 * Complex.I) isGauge_gaugeV 3 2 0 fun τ hτ => gaugeV_side 1 hτ
  have e1 : discArc discV (ang 3 2 2) (ang 3 2 3) = side (2 * Complex.I) (Complex.I ^ 5) :=
    discArc_ang (2 * Complex.I) isGauge_gaugeV 3 2 1 fun τ hτ => gaugeV_side 2 hτ
  rw [reverseArc_side_one, reverseArc_side_three, ← e0, ← e1]
  exact h

/-! ### The disc and the bands in terms of the distances to the coordinate circles -/

/-- The first coordinate of the image of `c + w`, for a centre `c` with real part `0`. -/
private theorem arcDist_cov_fst {c w : ℂ} (hc : c.re = 0) (hw : |w.re| ≤ 2) :
    arcDist (cov (c + w)).1 = |w.re| := by
  show arcDist (Circle.exp (Real.pi / 2 * (c + w).re)) = |w.re|
  rw [Complex.add_re, hc, zero_add, arcDist_exp hw]

/-- The first coordinate of the image of `c + w`, for a centre `c` with real part `2`. -/
private theorem arcDist_cov_fst_two {c w : ℂ} (hc : c.re = 2) (hw : |w.re| ≤ 2) :
    arcDist (cov (c + w)).1 = 2 - |w.re| := by
  show arcDist (Circle.exp (Real.pi / 2 * (c + w).re)) = 2 - |w.re|
  rw [Complex.add_re, hc, arcDist_exp_two hw]

/-- The second coordinate of the image of `c + w`, for a centre `c` with imaginary part `0`. -/
private theorem arcDist_cov_snd {c w : ℂ} (hc : c.im = 0) (hw : |w.im| ≤ 2) :
    arcDist (cov (c + w)).2 = |w.im| := by
  show arcDist (Circle.exp (Real.pi / 2 * (c + w).im)) = |w.im|
  rw [Complex.add_im, hc, zero_add, arcDist_exp hw]

/-- The second coordinate of the image of `c + w`, for a centre `c` with imaginary part `2`. -/
private theorem arcDist_cov_snd_two {c w : ℂ} (hc : c.im = 2) (hw : |w.im| ≤ 2) :
    arcDist (cov (c + w)).2 = 2 - |w.im| := by
  show arcDist (Circle.exp (Real.pi / 2 * (c + w).im)) = 2 - |w.im|
  rw [Complex.add_im, hc, arcDist_exp_two hw]

/-- The image of the point with the coordinates `a` and `b`. -/
private theorem cov_mk (a b : ℝ) :
    cov ((a : ℂ) + (b : ℂ) * Complex.I) =
      (Circle.exp (Real.pi / 2 * a), Circle.exp (Real.pi / 2 * b)) := by
  simp [cov]

/-- The octagon consists of the points at distance at most `1` from both coordinate circles,
the two distances adding up to at most `3/2`. -/
private theorem mem_range_discC (x : Circle × Circle) :
    x ∈ range discC ↔
      arcDist x.1 ≤ 1 ∧ arcDist x.2 ≤ 1 ∧ arcDist x.1 + arcDist x.2 ≤ 3 / 2 := by
  rw [discC, mem_range_disc]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have h1 : |w.re| ≤ 1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hw
    have h2 : |w.im| ≤ 1 := ((le_max_right _ _).trans (le_max_left _ _)).trans hw
    have h3 : 2 / 3 * (|w.re| + |w.im|) ≤ 1 := (le_max_right _ _).trans hw
    rw [arcDist_cov_fst Complex.zero_re (by linarith),
      arcDist_cov_snd Complex.zero_im (by linarith)]
    exact ⟨h1, h2, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨u, hu, hxu⟩ := exists_exp_eq x.1
    obtain ⟨v, hv, hxv⟩ := exists_exp_eq x.2
    rw [← hxu, arcDist_exp hu] at h1 h3
    rw [← hxv, arcDist_exp hv] at h2 h3
    refine ⟨(u : ℂ) + (v : ℂ) * Complex.I, ?_, ?_⟩
    · rw [(gauge_mk u v).1]
      exact max_le (max_le h1 h2) (by linarith)
    · rw [zero_add, cov_mk, hxu, hxv]

/-- The first band consists of the points at distance at least `1` from the first coordinate
circle and at most `1/2` from the second. -/
private theorem mem_range_discH (x : Circle × Circle) :
    x ∈ range discH ↔ 1 ≤ arcDist x.1 ∧ arcDist x.2 ≤ 1 / 2 := by
  rw [discH, mem_range_disc]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have h1 : |w.re| ≤ 1 := (le_max_left _ _).trans hw
    have h2 : 2 * |w.im| ≤ 1 := (le_max_right _ _).trans hw
    rw [arcDist_cov_fst_two (by simp) (by linarith), arcDist_cov_snd (by simp) (by linarith)]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨u, hu, hxu⟩ := exists_exp_two_eq x.1
    obtain ⟨v, hv, hxv⟩ := exists_exp_eq x.2
    rw [← hxu, arcDist_exp_two hu] at h1
    rw [← hxv, arcDist_exp hv] at h2
    refine ⟨(u : ℂ) + (v : ℂ) * Complex.I, ?_, ?_⟩
    · rw [(gauge_mk u v).2.1]
      exact max_le (by linarith) (by linarith)
    · have h : (2 : ℂ) + ((u : ℂ) + (v : ℂ) * Complex.I) =
          ((2 + u : ℝ) : ℂ) + (v : ℂ) * Complex.I := by
        push_cast
        ring
      rw [h, cov_mk, hxu, hxv]

/-- The second band consists of the points at distance at most `1/2` from the first coordinate
circle and at least `1` from the second. -/
private theorem mem_range_discV (x : Circle × Circle) :
    x ∈ range discV ↔ arcDist x.1 ≤ 1 / 2 ∧ 1 ≤ arcDist x.2 := by
  rw [discV, mem_range_disc]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have h1 : 2 * |w.re| ≤ 1 := (le_max_left _ _).trans hw
    have h2 : |w.im| ≤ 1 := (le_max_right _ _).trans hw
    rw [arcDist_cov_fst (by simp) (by linarith), arcDist_cov_snd_two (by simp) (by linarith)]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨u, hu, hxu⟩ := exists_exp_eq x.1
    obtain ⟨v, hv, hxv⟩ := exists_exp_two_eq x.2
    rw [← hxu, arcDist_exp hu] at h1
    rw [← hxv, arcDist_exp_two hv] at h2
    refine ⟨(u : ℂ) + (v : ℂ) * Complex.I, ?_, ?_⟩
    · rw [(gauge_mk u v).2.2]
      exact max_le (by linarith) (by linarith)
    · have h : 2 * Complex.I + ((u : ℂ) + (v : ℂ) * Complex.I) =
          (u : ℂ) + ((2 + v : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [h, cov_mk, hxu, hxv]

/-- The octagon meets the first band in its first and third side. -/
private theorem range_discC_inter_range_discH :
    range discC ∩ range discH ⊆
      range (side 0 (Complex.I ^ 0)) ∪ range (side 0 (Complex.I ^ 2)) := by
  rintro x ⟨hC, hH⟩
  rw [mem_range_discC] at hC
  rw [mem_range_discH] at hH
  obtain ⟨u, hu, hxu⟩ := exists_exp_eq x.1
  obtain ⟨v, hv, hxv⟩ := exists_exp_eq x.2
  have h1 : |u| = 1 := by
    have := hC.1
    have := hH.1
    rw [← hxu, arcDist_exp hu] at *
    linarith
  have h2 : |v| ≤ 1 / 2 := by
    have := hH.2
    rwa [← hxv, arcDist_exp hv] at this
  have hx : x = cov ((u : ℂ) + (v : ℂ) * Complex.I) := by
    rw [cov_mk, hxu, hxv]
  rcases eq_or_eq_neg_of_abs_eq h1 with rfl | rfl
  · refine Or.inl ((mem_range_side _ _ _).2 ⟨v, h2, ?_⟩)
    rw [hx]
    congr 1
    push_cast
    ring
  · refine Or.inr ((mem_range_side _ _ _).2 ⟨-v, by rwa [abs_neg], ?_⟩)
    rw [hx]
    congr 1
    rw [Complex.I_sq]
    push_cast
    ring

/-- The octagon meets the second band in its second and fourth side. -/
private theorem range_discC_inter_range_discV :
    range discC ∩ range discV ⊆
      range (side 0 (Complex.I ^ 1)) ∪ range (side 0 (Complex.I ^ 3)) := by
  rintro x ⟨hC, hV⟩
  rw [mem_range_discC] at hC
  rw [mem_range_discV] at hV
  obtain ⟨u, hu, hxu⟩ := exists_exp_eq x.1
  obtain ⟨v, hv, hxv⟩ := exists_exp_eq x.2
  have h1 : |v| = 1 := by
    have := hC.2.1
    have := hV.2
    rw [← hxv, arcDist_exp hv] at *
    linarith
  have h2 : |u| ≤ 1 / 2 := by
    have := hV.1
    rwa [← hxu, arcDist_exp hu] at this
  have hx : x = cov ((u : ℂ) + (v : ℂ) * Complex.I) := by
    rw [cov_mk, hxu, hxv]
  rcases eq_or_eq_neg_of_abs_eq h1 with rfl | rfl
  · refine Or.inl ((mem_range_side _ _ _).2 ⟨-u, by rwa [abs_neg], ?_⟩)
    rw [hx]
    congr 1
    push_cast
    linear_combination (-(u : ℂ)) * Complex.I_mul_I
  · refine Or.inr ((mem_range_side _ _ _).2 ⟨u, h2, ?_⟩)
    rw [hx]
    congr 1
    rw [Complex.I_pow_three]
    push_cast
    linear_combination (-(u : ℂ)) * Complex.I_mul_I

/-- The two bands are disjoint. -/
private theorem disjoint_range_discH_range_discV : Disjoint (range discH) (range discV) := by
  rw [Set.disjoint_left]
  intro x hH hV
  rw [mem_range_discH] at hH
  rw [mem_range_discV] at hV
  linarith [hH.1, hV.1]

/-! ### The free sides -/

/-- The point `x` of the torus is at distance at least `1/2` from both coordinate circles, the
two distances adding up to at least `3/2`: it lies in the closure of the complement of the disc
and the two bands. -/
private def IsOuter (x : Circle × Circle) : Prop :=
  1 / 2 ≤ arcDist x.1 ∧ 1 / 2 ≤ arcDist x.2 ∧ 3 / 2 ≤ arcDist x.1 + arcDist x.2

/-- The real part of the point with the coordinates `a` and `b`. -/
private theorem re_mk (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by simp

/-- The imaginary part of the point with the coordinates `a` and `b`. -/
private theorem im_mk (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by simp

/-- The diagonal sides of the octagon lie in the closure of the complement. -/
private theorem isOuter_discC (m : ℕ) (s : unitInterval) :
    IsOuter (discArc discC (ang 0 1 (2 * m + 1)) (ang 0 1 (2 * m + 2)) s) := by
  have hle : ang 0 1 (2 * m + 1) ≤ ang 0 1 (2 * m + 2) := (ang_lt 0 le_rfl (2 * m + 1)).le
  obtain ⟨θ, r, h1, h2, hr, hN, hx⟩ := discArc_apply_eq 0 isGauge_gaugeC hle s
  rw [ang_odd] at h1
  rw [show 2 * m + 2 = 2 * (m + 1) by ring, ang_even] at h2
  obtain ⟨hcs, hsc⟩ := abs_cos_sin_le (θ := θ) m (by simpa using h1) (by simpa using h2)
  set X : ℝ := r * Real.cos θ with hX
  set Y : ℝ := r * Real.sin θ with hY
  have hXY : |X| ≤ 2 * |Y| := by
    rw [hX, hY, abs_mul, abs_mul, abs_of_pos hr]
    nlinarith
  have hYX : |Y| ≤ 2 * |X| := by
    rw [hX, hY, abs_mul, abs_mul, abs_of_pos hr]
    nlinarith
  rw [(gauge_mk X Y).1, max_eq_right (max_le (by linarith) (by linarith))] at hN
  have e1 := arcDist_cov_fst (c := 0) (w := (X : ℂ) + (Y : ℂ) * Complex.I) Complex.zero_re
    (by rw [re_mk]; linarith)
  have e2 := arcDist_cov_snd (c := 0) (w := (X : ℂ) + (Y : ℂ) * Complex.I) Complex.zero_im
    (by rw [im_mk]; linarith)
  rw [re_mk] at e1
  rw [im_mk] at e2
  rw [discC, hx, IsOuter, e1, e2]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The long sides of the first band lie in the closure of the complement. -/
private theorem isOuter_discH (m : ℕ) (s : unitInterval) :
    IsOuter (discArc discH (ang 2 2 (2 * m + 1)) (ang 2 2 (2 * m + 2)) s) := by
  have hle : ang 2 2 (2 * m + 1) ≤ ang 2 2 (2 * m + 2) := (ang_lt 2 one_le_two (2 * m + 1)).le
  obtain ⟨θ, r, h1, h2, hr, hN, hx⟩ := discArc_apply_eq 2 isGauge_gaugeH hle s
  rw [ang_odd] at h1
  rw [show 2 * m + 2 = 2 * (m + 1) by ring, ang_even] at h2
  push_cast at h1 h2
  have hcs := abs_cos_le_abs_sin (θ := θ) ((m : ℤ) + 1) (by push_cast; linarith)
    (by push_cast; linarith)
  set X : ℝ := r * Real.cos θ with hX
  set Y : ℝ := r * Real.sin θ with hY
  have hXY : |X| ≤ 2 * |Y| := by
    rw [hX, hY, abs_mul, abs_mul, abs_of_pos hr]
    nlinarith
  rw [(gauge_mk X Y).2.1, max_eq_right hXY] at hN
  have e1 := arcDist_cov_fst_two (c := 2) (w := (X : ℂ) + (Y : ℂ) * Complex.I) (by simp)
    (by rw [re_mk]; linarith)
  have e2 := arcDist_cov_snd (c := 2) (w := (X : ℂ) + (Y : ℂ) * Complex.I) (by simp)
    (by rw [im_mk]; linarith)
  rw [re_mk] at e1
  rw [im_mk] at e2
  rw [discH, hx, IsOuter, e1, e2]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The long sides of the second band lie in the closure of the complement. -/
private theorem isOuter_discV (m : ℕ) (s : unitInterval) :
    IsOuter (discArc discV (ang 3 2 (2 * m + 1)) (ang 3 2 (2 * m + 2)) s) := by
  have hle : ang 3 2 (2 * m + 1) ≤ ang 3 2 (2 * m + 2) := (ang_lt 3 one_le_two (2 * m + 1)).le
  obtain ⟨θ, r, h1, h2, hr, hN, hx⟩ := discArc_apply_eq (2 * Complex.I) isGauge_gaugeV hle s
  rw [ang_odd] at h1
  rw [show 2 * m + 2 = 2 * (m + 1) by ring, ang_even] at h2
  push_cast at h1 h2
  have hsc := abs_sin_le_abs_cos (θ := θ) ((m : ℤ) + 1) (by push_cast; linarith)
    (by push_cast; linarith)
  set X : ℝ := r * Real.cos θ with hX
  set Y : ℝ := r * Real.sin θ with hY
  have hYX : |Y| ≤ 2 * |X| := by
    rw [hX, hY, abs_mul, abs_mul, abs_of_pos hr]
    nlinarith
  rw [(gauge_mk X Y).2.2, max_eq_left hYX] at hN
  have e1 := arcDist_cov_fst (c := 2 * Complex.I) (w := (X : ℂ) + (Y : ℂ) * Complex.I) (by simp)
    (by rw [re_mk]; linarith)
  have e2 := arcDist_cov_snd_two (c := 2 * Complex.I) (w := (X : ℂ) + (Y : ℂ) * Complex.I)
    (by simp) (by rw [im_mk]; linarith)
  rw [re_mk] at e1
  rw [im_mk] at e2
  rw [discV, hx, IsOuter, e1, e2]
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ### The complement of the disc and the bands -/

/-- A map of the plane onto the open disc of radius `4/3` which carries the open unit disc onto
itself and is the identity on the unit circle. -/
private def shrink (z : ℂ) : ℂ := (4 / (1 + 3 * ‖z‖)) • z

/-- The norm of the image of `z` under the shrinking map. -/
private theorem norm_shrink (z : ℂ) : ‖shrink z‖ = 4 * ‖z‖ / (1 + 3 * ‖z‖) := by
  have h := norm_nonneg z
  rw [shrink, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  ring

/-- The shrinking map is continuous. -/
private theorem continuous_shrink : Continuous shrink := by
  unfold shrink
  refine Continuous.smul (continuous_const.div
    (continuous_const.add (continuous_const.mul continuous_norm)) fun z => ?_) continuous_id
  have h := norm_nonneg z
  show (1 : ℝ) + 3 * ‖z‖ ≠ 0
  positivity

/-- The shrinking map is injective. -/
private theorem injective_shrink : Injective shrink := by
  intro z w h
  have hz := norm_nonneg z
  have hw := norm_nonneg w
  have h1 : ‖z‖ = ‖w‖ := by
    have h2 := congrArg norm h
    rw [norm_shrink, norm_shrink, div_eq_div_iff (by positivity) (by positivity)] at h2
    linarith
  unfold shrink at h
  rw [h1] at h
  exact smul_right_injective ℂ (by positivity : (4 / (1 + 3 * ‖w‖) : ℝ) ≠ 0) h

/-- The shrinking map takes its values in the open disc of radius `4/3`. -/
private theorem norm_shrink_lt (z : ℂ) : ‖shrink z‖ < 4 / 3 := by
  have h := norm_nonneg z
  rw [norm_shrink, div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- The shrinking map carries the open unit disc into itself. -/
private theorem norm_shrink_lt_one {z : ℂ} (hz : ‖z‖ < 1) : ‖shrink z‖ < 1 := by
  have h := norm_nonneg z
  rw [norm_shrink, div_lt_one (by positivity)]
  linarith

/-- The shrinking map carries the open unit disc onto itself. -/
private theorem exists_shrink_eq {w : ℂ} (hw : ‖w‖ < 1) : ∃ z : ℂ, ‖z‖ < 1 ∧ shrink z = w := by
  have h := norm_nonneg w
  have h4 : 0 < 4 - 3 * ‖w‖ := by linarith
  have hn : ‖(1 / (4 - 3 * ‖w‖)) • w‖ = ‖w‖ / (4 - 3 * ‖w‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    ring
  refine ⟨(1 / (4 - 3 * ‖w‖)) • w, ?_, ?_⟩
  · rw [hn, div_lt_one h4]
    linarith
  · rw [shrink, hn, smul_smul]
    have h5 : 4 / (1 + 3 * (‖w‖ / (4 - 3 * ‖w‖))) * (1 / (4 - 3 * ‖w‖)) = 1 := by
      field_simp
      ring
    rw [h5, one_smul]

/-- The covering of the torus by the plane is an open map. -/
private theorem isOpenMap_cov : IsOpenMap cov := by
  have hpi : Real.pi / 2 ≠ 0 := by positivity
  have h : cov = Prod.map Circle.exp Circle.exp ∘ (Homeomorph.smulOfNeZero (Real.pi / 2) hpi) ∘
      Complex.equivRealProdCLM := by
    funext z
    simp [cov]
  rw [h]
  exact (isLocalHomeomorph_circleExp.isOpenMap.prodMap isLocalHomeomorph_circleExp.isOpenMap).comp
    ((Homeomorph.isOpenMap _).comp Complex.equivRealProdCLM.toHomeomorph.isOpenMap)

/-- The plane as a complex line and as a Euclidean space. -/
private def toComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

/-- A chart of the torus around the image of `c`: an embedding of the plane which carries the
open unit disc onto the open octagon around `c` whose gauge is `gaugeW`. -/
private def chart (c : ℂ) (v : EuclideanSpace ℝ (Fin 2)) : Circle × Circle :=
  cov (c + radial gaugeW (shrink (toComplex v)))

/-- The gauge of the point of the plane which the chart projects to the torus. -/
private theorem gaugeW_radial_shrink (z : ℂ) : gaugeW (radial gaugeW (shrink z)) < 4 / 3 := by
  rw [isGauge_gaugeW.apply_radial]
  exact norm_shrink_lt z

/-- The chart is an open embedding of the plane into the torus. -/
private theorem isOpenEmbedding_chart (c : ℂ) : IsOpenEmbedding (chart c) := by
  have hcont : Continuous fun v : EuclideanSpace ℝ (Fin 2) =>
      radial gaugeW (shrink (toComplex v)) :=
    isGauge_gaugeW.continuous_radial.comp (continuous_shrink.comp toComplex.continuous)
  have hinj : Injective fun v : EuclideanSpace ℝ (Fin 2) =>
      radial gaugeW (shrink (toComplex v)) :=
    isGauge_gaugeW.radial_injective.comp (injective_shrink.comp toComplex.injective)
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact continuous_cov.comp (continuous_const.add hcont)
  · intro v v' h
    refine hinj (add_left_cancel (cov_injOn h ?_ ?_))
    · have ha := isGauge_gaugeW.re_le (radial gaugeW (shrink (toComplex v)))
      have hb := isGauge_gaugeW.re_le (radial gaugeW (shrink (toComplex v')))
      have ha' := gaugeW_radial_shrink (toComplex v)
      have hb' := gaugeW_radial_shrink (toComplex v')
      rw [abs_le] at ha hb
      simp only [Complex.add_re]
      rw [abs_lt]
      constructor <;> linarith
    · have ha := isGauge_gaugeW.im_le (radial gaugeW (shrink (toComplex v)))
      have hb := isGauge_gaugeW.im_le (radial gaugeW (shrink (toComplex v')))
      have ha' := gaugeW_radial_shrink (toComplex v)
      have hb' := gaugeW_radial_shrink (toComplex v')
      rw [abs_le] at ha hb
      simp only [Complex.add_im]
      rw [abs_lt]
      constructor <;> linarith
  · have h1 : IsOpenMap fun v : EuclideanSpace ℝ (Fin 2) =>
        radial gaugeW (shrink (toComplex v)) := fun U hU =>
      isOpen_image_of_continuousOn_of_injOn_of_finrank_eq_two finrank_euclideanSpace_fin
        Complex.finrank_real_complex hU hcont.continuousOn hinj.injOn
    exact isOpenMap_cov.comp ((Homeomorph.addLeft c).isOpenMap.comp h1)

/-- The chart carries the open unit disc onto the projection of the open octagon around `c`. -/
private theorem chart_image_ball (c : ℂ) :
    chart c '' ball 0 1 = {x | ∃ w : ℂ, gaugeW w < 1 ∧ cov (c + w) = x} := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨radial gaugeW (shrink (toComplex v)), ?_, rfl⟩
    rw [isGauge_gaugeW.apply_radial]
    refine norm_shrink_lt_one ?_
    rw [toComplex.norm_map]
    exact mem_ball_zero_iff.1 hv
  · rintro ⟨w, hw, rfl⟩
    rw [← isGauge_gaugeW.norm_radialInv] at hw
    obtain ⟨z, hz, hzw⟩ := exists_shrink_eq hw
    refine ⟨toComplex.symm z, ?_, ?_⟩
    · rw [mem_ball_zero_iff, toComplex.symm.norm_map]
      exact hz
    · show cov (c + radial gaugeW (shrink (toComplex (toComplex.symm z)))) = cov (c + w)
      rw [toComplex.apply_symm_apply, hzw, isGauge_gaugeW.radial_radialInv]

/-- The chart around the point `2 + 2 I` carries the open unit disc onto the set of the points
at distance more than `1/2` from both coordinate circles, the two distances adding up to more
than `3/2`. -/
private theorem mem_chart_image_ball (x : Circle × Circle) :
    x ∈ chart (2 + 2 * Complex.I) '' ball 0 1 ↔
      1 / 2 < arcDist x.1 ∧ 1 / 2 < arcDist x.2 ∧ 3 / 2 < arcDist x.1 + arcDist x.2 := by
  rw [chart_image_ball]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have h1 : 2 / 3 * |w.re| < 1 := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hw
    have h2 : 2 / 3 * |w.im| < 1 := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hw
    have h3 : 2 / 5 * (|w.re| + |w.im|) < 1 := (le_max_right _ _).trans_lt hw
    rw [arcDist_cov_fst_two (by simp) (by linarith), arcDist_cov_snd_two (by simp) (by linarith)]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨u, hu, hxu⟩ := exists_exp_two_eq x.1
    obtain ⟨v, hv, hxv⟩ := exists_exp_two_eq x.2
    rw [← hxu, arcDist_exp_two hu] at h1 h3
    rw [← hxv, arcDist_exp_two hv] at h2 h3
    refine ⟨(u : ℂ) + (v : ℂ) * Complex.I, ?_, ?_⟩
    · rw [gaugeW, re_mk, im_mk]
      exact max_lt (max_lt (by linarith) (by linarith)) (by linarith)
    · have h : 2 + 2 * Complex.I + ((u : ℂ) + (v : ℂ) * Complex.I) =
          ((2 + u : ℝ) : ℂ) + ((2 + v : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [h, cov_mk, hxu, hxv]

/-- The complement of the disc and the two bands is the image of the open unit disc under the
chart around the point `2 + 2 I`. -/
private theorem compl_union_eq :
    (range discC ∪ range discH ∪ range discV)ᶜ = chart (2 + 2 * Complex.I) '' ball 0 1 := by
  ext x
  rw [mem_chart_image_ball, mem_compl_iff, mem_union, mem_union, mem_range_discC,
    mem_range_discH, mem_range_discV]
  constructor
  · intro h
    have hH : ¬ (1 ≤ arcDist x.1 ∧ arcDist x.2 ≤ 1 / 2) := fun h' => h (Or.inl (Or.inr h'))
    have hV : ¬ (arcDist x.1 ≤ 1 / 2 ∧ 1 ≤ arcDist x.2) := fun h' => h (Or.inr h')
    have hC : ¬ (arcDist x.1 ≤ 1 ∧ arcDist x.2 ≤ 1 ∧ arcDist x.1 + arcDist x.2 ≤ 3 / 2) :=
      fun h' => h (Or.inl (Or.inl h'))
    have h2 : 1 / 2 < arcDist x.2 := by
      by_contra h2
      rw [not_lt] at h2
      have h1 : arcDist x.1 < 1 := by
        by_contra h1
        exact hH ⟨not_lt.1 h1, h2⟩
      exact hC ⟨h1.le, by linarith, by linarith⟩
    have h1 : 1 / 2 < arcDist x.1 := by
      by_contra h1
      rw [not_lt] at h1
      have h2' : arcDist x.2 < 1 := by
        by_contra h2'
        exact hV ⟨h1, not_lt.1 h2'⟩
      exact hC ⟨by linarith, h2'.le, by linarith⟩
    refine ⟨h1, h2, ?_⟩
    by_contra h3
    rw [not_lt] at h3
    exact hC ⟨by linarith, by linarith, h3⟩
  · rintro ⟨h1, h2, h3⟩ ((⟨hC1, hC2, hC3⟩ | ⟨hH1, hH2⟩) | ⟨hV1, hV2⟩) <;> linarith

/-- The points at distance at least `1/2` from both coordinate circles, the two distances
adding up to at least `3/2`, lie in the closure of the complement of the disc and the bands. -/
private theorem IsOuter.mem_closure {x : Circle × Circle} (hx : IsOuter x) :
    x ∈ closure (range discC ∪ range discH ∪ range discV)ᶜ := by
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨u, hu, hxu⟩ := exists_exp_two_eq x.1
  obtain ⟨v, hv, hxv⟩ := exists_exp_two_eq x.2
  rw [← hxu, arcDist_exp_two hu] at h1 h3
  rw [← hxv, arcDist_exp_two hv] at h2 h3
  set w : ℂ := (u : ℂ) + (v : ℂ) * Complex.I with hw
  have hg : gaugeW w ≤ 1 := by
    rw [gaugeW, hw, re_mk, im_mk]
    exact max_le (max_le (by linarith) (by linarith)) (by linarith)
  have hxw : cov (2 + 2 * Complex.I + (1 : ℝ) • w) = x := by
    have h : 2 + 2 * Complex.I + (1 : ℝ) • w =
        ((2 + u : ℝ) : ℂ) + ((2 + v : ℝ) : ℂ) * Complex.I := by
      rw [one_smul, hw]
      push_cast
      ring
    rw [h, cov_mk, hxu, hxv]
  have hcont : Continuous fun t : ℝ => cov (2 + 2 * Complex.I + t • w) := by
    exact continuous_cov.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hmem : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by
    rw [closure_Ico zero_ne_one]
    exact right_mem_Icc.2 zero_le_one
  rw [← hxw]
  refine map_mem_closure (f := fun t : ℝ => cov (2 + 2 * Complex.I + t • w)) hcont hmem
    fun t ht => ?_
  rw [compl_union_eq, chart_image_ball]
  refine ⟨t • w, ?_, rfl⟩
  rw [isGauge_gaugeW.smul t w ht.1]
  nlinarith [ht.1, ht.2, isGauge_gaugeW.nonneg w]

/-- Every point of the torus is planar. -/
private theorem isPlanarAt_torus (x : Circle × Circle) : IsPlanarAt x := by
  obtain ⟨u, -, hxu⟩ := exists_exp_eq x.1
  obtain ⟨v, -, hxv⟩ := exists_exp_eq x.2
  have h := IsPlanarAt.map (isOpenEmbedding_chart ((u : ℂ) + (v : ℂ) * Complex.I))
    (isPlanarAt_euclideanSpace 0)
  have h0 : chart ((u : ℂ) + (v : ℂ) * Complex.I) 0 = x := by
    have h1 : radial gaugeW (shrink (toComplex 0)) = 0 := by
      simp [radial, shrink]
    rw [chart, h1, add_zero, cov_mk, hxu, hxv]
  rwa [h0] at h

/-! ### The boundary circle of a disc with two crossed bands -/

section Outer

variable {X : Type*} [TopologicalSpace X]

/-- The two free sides `h`, `h'` of a band attached to the arcs `a`, `a'` of a closed chain
meet another arc of the chain at most in a corner of the band: `h` runs from the beginning of
`a` to the end of `a'`, and `h'` from the beginning of `a'` to the end of `a`. -/
private theorem band_corner {lC : List C(unitInterval, X)} {a a' h h' : C(unitInterval, X)}
    {C B : Set X} (hC : IsClosedChain lC)
    (hB : IsClosedChain [reverseArc a, h, reverseArc a', h'])
    (hCs : ∀ c ∈ lC, range c ⊆ C)
    (hBs : ∀ c ∈ [reverseArc a, h, reverseArc a', h'], range c ⊆ B)
    (hCB : C ∩ B = range a ∪ range a') {p q : ℕ} (hp : p < lC.length) (hq : q < lC.length)
    (hpa : lC[p] = a) (hqa : lC[q] = a') {i : ℕ} (hi : i < lC.length) (hip : i ≠ p)
    (hiq : i ≠ q) (s t : unitInterval) :
    (lC[i] s = h t → (p = (i + 1) % lC.length ∧ s = 1 ∧ t = 0) ∨
      (i = (q + 1) % lC.length ∧ s = 0 ∧ t = 1)) ∧
    (lC[i] s = h' t → (i = (p + 1) % lC.length ∧ s = 0 ∧ t = 1) ∨
      (q = (i + 1) % lC.length ∧ s = 1 ∧ t = 0)) := by
  have h01 : (0 : unitInterval) ≠ 1 := fun h => zero_ne_one (congrArg Subtype.val h)
  have hmem : ∀ {b : C(unitInterval, X)}, b ∈ [reverseArc a, h, reverseArc a', h'] →
      lC[i] s = b t → (∃ u, a u = lC[i] s) ∨ (∃ u, a' u = lC[i] s) := by
    intro b hb e
    have hx : lC[i] s ∈ C ∩ B :=
      ⟨hCs _ (List.getElem_mem hi) ⟨s, rfl⟩, by rw [e]; exact hBs b hb ⟨t, rfl⟩⟩
    rw [hCB] at hx
    exact hx
  have hCa : ∀ u, a u = lC[i] s → (i = (p + 1) % lC.length ∧ u = 1 ∧ s = 0) ∨
      (p = (i + 1) % lC.length ∧ u = 0 ∧ s = 1) :=
    fun u hu => hC.separated p i hp hi u s (Ne.symm hip) (by rw [hpa]; exact hu)
  have hCa' : ∀ u, a' u = lC[i] s → (i = (q + 1) % lC.length ∧ u = 1 ∧ s = 0) ∨
      (q = (i + 1) % lC.length ∧ u = 0 ∧ s = 1) :=
    fun u hu => hC.separated q i hq hi u s (Ne.symm hiq) (by rw [hqa]; exact hu)
  have hrev : ∀ (c : C(unitInterval, X)) (u : unitInterval),
      reverseArc c (unitInterval.symm u) = c u := fun c u => by
    rw [reverseArc_apply, unitInterval.symm_symm]
  constructor
  · intro e
    rcases hmem (by simp) e with ⟨u, hu⟩ | ⟨u, hu⟩
    · have hb := hB.separated 0 1 (by simp) (by simp) (unitInterval.symm u) t (by decide)
        ((hrev a u).trans (hu.trans e))
      rcases hb with ⟨-, h2, h3⟩ | ⟨h1, -, -⟩
      · rw [unitInterval.symm_eq_one] at h2
        rcases hCa u hu with ⟨-, h4, -⟩ | ⟨h4, -, h5⟩
        · exact absurd (h2.symm.trans h4) h01
        · exact Or.inl ⟨h4, h5, h3⟩
      · simp at h1
    · have hb := hB.separated 2 1 (by simp) (by simp) (unitInterval.symm u) t (by decide)
        ((hrev a' u).trans (hu.trans e))
      rcases hb with ⟨h1, -, -⟩ | ⟨-, h2, h3⟩
      · simp at h1
      · rw [unitInterval.symm_eq_zero] at h2
        rcases hCa' u hu with ⟨h4, -, h5⟩ | ⟨-, h4, -⟩
        · exact Or.inr ⟨h4, h5, h3⟩
        · exact absurd (h4.symm.trans h2) h01
  · intro e
    rcases hmem (by simp) e with ⟨u, hu⟩ | ⟨u, hu⟩
    · have hb := hB.separated 0 3 (by simp) (by simp) (unitInterval.symm u) t (by decide)
        ((hrev a u).trans (hu.trans e))
      rcases hb with ⟨h1, -, -⟩ | ⟨-, h2, h3⟩
      · simp at h1
      · rw [unitInterval.symm_eq_zero] at h2
        rcases hCa u hu with ⟨h4, -, h5⟩ | ⟨-, h4, -⟩
        · exact Or.inl ⟨h4, h5, h3⟩
        · exact absurd (h4.symm.trans h2) h01
    · have hb := hB.separated 2 3 (by simp) (by simp) (unitInterval.symm u) t (by decide)
        ((hrev a' u).trans (hu.trans e))
      rcases hb with ⟨-, h2, h3⟩ | ⟨h1, -, -⟩
      · rw [unitInterval.symm_eq_one] at h2
        rcases hCa' u hu with ⟨-, h4, -⟩ | ⟨h4, -, h5⟩
        · exact absurd (h2.symm.trans h4) h01
        · exact Or.inr ⟨h4, h5, h3⟩
      · simp at h1

/-- The free sides of a disc with eight sides and of two disjoint bands, attached to its first
and third and to its second and fourth side of the four sides `a₁`, `a₂`, `a₃`, `a₄`, form a
closed chain: the bands are crossed. -/
private theorem isClosedChain_outer {C H V : Set X}
    {a₁ a₂ a₃ a₄ e₁ e₂ e₃ e₄ h₁ h₂ v₁ v₂ : C(unitInterval, X)}
    (hC : IsClosedChain [a₁, e₁, a₂, e₂, a₃, e₃, a₄, e₄])
    (hH : IsClosedChain [reverseArc a₁, h₁, reverseArc a₃, h₂])
    (hV : IsClosedChain [reverseArc a₂, v₁, reverseArc a₄, v₂])
    (hCs : ∀ c ∈ [a₁, e₁, a₂, e₂, a₃, e₃, a₄, e₄], range c ⊆ C)
    (hHs : ∀ c ∈ [reverseArc a₁, h₁, reverseArc a₃, h₂], range c ⊆ H)
    (hVs : ∀ c ∈ [reverseArc a₂, v₁, reverseArc a₄, v₂], range c ⊆ V)
    (hCH : C ∩ H = range a₁ ∪ range a₃) (hCV : C ∩ V = range a₂ ∪ range a₄)
    (hHV : Disjoint H V) :
    IsClosedChain [e₁, v₁, e₄, h₁, e₃, v₂, e₂, h₂] := by
  have r0 : ∀ c : C(unitInterval, X), reverseArc c 0 = c 1 := fun c => by
    rw [reverseArc_apply, unitInterval.symm_zero]
  have r1 : ∀ c : C(unitInterval, X), reverseArc c 1 = c 0 := fun c => by
    rw [reverseArc_apply, unitInterval.symm_one]
  have C0 : a₁ 1 = e₁ 0 := hC.next 0 (by simp)
  have C1 : e₁ 1 = a₂ 0 := hC.next 1 (by simp)
  have C2 : a₂ 1 = e₂ 0 := hC.next 2 (by simp)
  have C3 : e₂ 1 = a₃ 0 := hC.next 3 (by simp)
  have C4 : a₃ 1 = e₃ 0 := hC.next 4 (by simp)
  have C5 : e₃ 1 = a₄ 0 := hC.next 5 (by simp)
  have C6 : a₄ 1 = e₄ 0 := hC.next 6 (by simp)
  have C7 : e₄ 1 = a₁ 0 := by simpa using hC.next 7 (by simp)
  have H0 : reverseArc a₁ 1 = h₁ 0 := hH.next 0 (by simp)
  have H1 : h₁ 1 = reverseArc a₃ 0 := hH.next 1 (by simp)
  have H2 : reverseArc a₃ 1 = h₂ 0 := hH.next 2 (by simp)
  have H3 : h₂ 1 = reverseArc a₁ 0 := by simpa using hH.next 3 (by simp)
  have V0 : reverseArc a₂ 1 = v₁ 0 := hV.next 0 (by simp)
  have V1 : v₁ 1 = reverseArc a₄ 0 := hV.next 1 (by simp)
  have V2 : reverseArc a₄ 1 = v₂ 0 := hV.next 2 (by simp)
  have V3 : v₂ 1 = reverseArc a₂ 0 := by simpa using hV.next 3 (by simp)
  rw [r1] at H0 H2 V0 V2
  rw [r0] at H1 H3 V1 V3
  have hinj : ∀ c ∈ [e₁, v₁, e₄, h₁, e₃, v₂, e₂, h₂], Injective c := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hC.injective _ (by simp)
    · exact hV.injective _ (by simp)
    · exact hC.injective _ (by simp)
    · exact hH.injective _ (by simp)
    · exact hC.injective _ (by simp)
    · exact hV.injective _ (by simp)
    · exact hC.injective _ (by simp)
    · exact hH.injective _ (by simp)
  refine isClosedChain_iff.2 ⟨by simp, fun i hi => hinj _ (List.getElem_mem hi), ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < 7 := by
      have h : i + 1 < 8 := hi
      omega
    interval_cases i
    · exact C1.trans V0
    · exact V1.trans C6
    · exact C7.trans H0
    · exact H1.trans C4
    · exact C5.trans V2
    · exact V3.trans C2
    · exact C3.trans H2
  · exact H3.trans C0
  · intro i j hij hj s t hst
    have hj' : j < 8 := hj
    have EH := fun (k : ℕ) (hk : k < [a₁, e₁, a₂, e₂, a₃, e₃, a₄, e₄].length) (h0 : k ≠ 0)
        (h4 : k ≠ 4) (s t : unitInterval) =>
      band_corner hC hH hCs hHs hCH (p := 0) (q := 4) (by simp) (by simp) rfl rfl hk h0 h4 s t
    have EV := fun (k : ℕ) (hk : k < [a₁, e₁, a₂, e₂, a₃, e₃, a₄, e₄].length) (h2 : k ≠ 2)
        (h6 : k ≠ 6) (s t : unitInterval) =>
      band_corner hC hV hCs hVs hCV (p := 2) (q := 6) (by simp) (by simp) rfl rfl hk h2 h6 s t
    interval_cases j <;> interval_cases i
    · -- `e₁` and `v₁`
      rcases (EV 1 (by simp) (by decide) (by decide) s t).1 hst with
        ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ <;> simp at h1 ⊢
    · -- `e₁` and `e₄`
      exact absurd (hC.separated 1 7 (by simp) (by simp) s t (by decide) hst) (by simp)
    · -- `v₁` and `e₄`
      rcases (EV 7 (by simp) (by decide) (by decide) t s).1 hst.symm with
        ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ <;> simp at h1 ⊢
    · -- `e₁` and `h₁`
      rcases (EH 1 (by simp) (by decide) (by decide) s t).1 hst with
        ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ <;> simp at h1 ⊢
    · -- `v₁` and `h₁`
      exact (Set.disjoint_left.1 hHV (hHs h₁ (by simp) ⟨t, rfl⟩)
        (hVs v₁ (by simp) ⟨s, hst⟩)).elim
    · -- `e₄` and `h₁`
      rcases (EH 7 (by simp) (by decide) (by decide) s t).1 hst with
        ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ <;> simp at h1 ⊢
    · -- `e₁` and `e₃`
      exact absurd (hC.separated 1 5 (by simp) (by simp) s t (by decide) hst) (by simp)
    · -- `v₁` and `e₃`
      rcases (EV 5 (by simp) (by decide) (by decide) t s).1 hst.symm with
        ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ <;> simp at h1 ⊢
    · -- `e₄` and `e₃`
      exact absurd (hC.separated 7 5 (by simp) (by simp) s t (by decide) hst) (by simp)
    · -- `h₁` and `e₃`
      rcases (EH 5 (by simp) (by decide) (by decide) t s).1 hst.symm with
        ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ <;> simp at h1 ⊢
    · -- `e₁` and `v₂`
      rcases (EV 1 (by simp) (by decide) (by decide) s t).2 hst with
        ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ <;> simp at h1 ⊢
    · -- `v₁` and `v₂`
      exact absurd (hV.separated 1 3 (by simp) (by simp) s t (by decide) hst) (by simp)
    · -- `e₄` and `v₂`
      rcases (EV 7 (by simp) (by decide) (by decide) s t).2 hst with
        ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ <;> simp at h1 ⊢
    · -- `h₁` and `v₂`
      exact (Set.disjoint_left.1 hHV (hHs h₁ (by simp) ⟨s, rfl⟩)
        (hVs v₂ (by simp) ⟨t, hst.symm⟩)).elim
    · -- `e₃` and `v₂`
      rcases (EV 5 (by simp) (by decide) (by decide) s t).2 hst with
        ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ <;> simp at h1 ⊢
    · -- `e₁` and `e₂`
      exact absurd (hC.separated 1 3 (by simp) (by simp) s t (by decide) hst) (by simp)
    · -- `v₁` and `e₂`
      rcases (EV 3 (by simp) (by decide) (by decide) t s).1 hst.symm with
        ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ <;> simp at h1 ⊢
    · -- `e₄` and `e₂`
      exact absurd (hC.separated 7 3 (by simp) (by simp) s t (by decide) hst) (by simp)
    · -- `h₁` and `e₂`
      rcases (EH 3 (by simp) (by decide) (by decide) t s).1 hst.symm with
        ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ <;> simp at h1 ⊢
    · -- `e₃` and `e₂`
      exact absurd (hC.separated 5 3 (by simp) (by simp) s t (by decide) hst) (by simp)
    · -- `v₂` and `e₂`
      rcases (EV 3 (by simp) (by decide) (by decide) t s).2 hst.symm with
        ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ <;> simp at h1 ⊢
    · -- `e₁` and `h₂`
      rcases (EH 1 (by simp) (by decide) (by decide) s t).2 hst with
        ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ <;> simp at h1 ⊢
    · -- `v₁` and `h₂`
      exact (Set.disjoint_left.1 hHV (hHs h₂ (by simp) ⟨t, rfl⟩)
        (hVs v₁ (by simp) ⟨s, hst⟩)).elim
    · -- `e₄` and `h₂`
      rcases (EH 7 (by simp) (by decide) (by decide) s t).2 hst with
        ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ <;> simp at h1 ⊢
    · -- `h₁` and `h₂`
      exact absurd (hH.separated 1 3 (by simp) (by simp) s t (by decide) hst) (by simp)
    · -- `e₃` and `h₂`
      rcases (EH 5 (by simp) (by decide) (by decide) s t).2 hst with
        ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ <;> simp at h1 ⊢
    · -- `v₂` and `h₂`
      exact (Set.disjoint_left.1 hHV (hHs h₂ (by simp) ⟨t, rfl⟩)
        (hVs v₂ (by simp) ⟨s, hst⟩)).elim
    · -- `e₂` and `h₂`
      rcases (EH 3 (by simp) (by decide) (by decide) s t).2 hst with
        ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ <;> simp at h1 ⊢

end Outer

/-! ### The model -/

/-- The union of the disc and the two bands is a surface of genus one with one boundary
circle: its complement in the torus is the image of the open unit disc under a chart. -/
private theorem isOfType_union :
    IsOfType ↥(range discC ∪ range discH ∪ range discV) 1 1 0 := by
  refine ⟨fun _ => torusHomeomorphStandard ∘ chart (2 + 2 * Complex.I), ∅, fun _ => ?_,
    Subsingleton.pairwise, fun _ => ?_, rfl, ⟨?_⟩⟩
  · exact torusHomeomorphStandard.isOpenEmbedding.comp (isOpenEmbedding_chart _)
  · simp
  · refine (torusHomeomorphStandard.image _).trans (Homeomorph.setCongr ?_)
    show torusHomeomorphStandard '' (range discC ∪ range discH ∪ range discV) =
      ((⋃ _ : Fin 1, (torusHomeomorphStandard ∘ chart (2 + 2 * Complex.I)) '' ball 0 1) ∪
        ((∅ : Finset (standard 1)) : Set (standard 1)))ᶜ
    rw [Finset.coe_empty, union_empty, iUnion_const, image_comp, ← compl_union_eq,
      image_compl_eq torusHomeomorphStandard.bijective, compl_compl]

/-- **A disc with two crossing bands in the torus.**  The torus contains a marked disc `C` with
eight sides and two disjoint bands `H` and `V`, attached to `C` along the sides `a₁`, `a₃` and
`a₂`, `a₄`, whose union is a surface of genus one with one boundary circle, the chain of the
free sides `e₁, v₁, e₄, h₁, e₃, v₂, e₂, h₂`. -/
theorem exists_crossed_bands_torus :
    ∃ (C H V : Set (Circle × Circle))
      (a₁ a₂ a₃ a₄ e₁ e₂ e₃ e₄ h₁ h₂ v₁ v₂ : C(unitInterval, Circle × Circle)),
      IsMarked C [a₁, e₁, a₂, e₂, a₃, e₃, a₄, e₄] 0 0 ∧
      IsMarked H [reverseArc a₁, h₁, reverseArc a₃, h₂] 0 0 ∧
      IsMarked V [reverseArc a₂, v₁, reverseArc a₄, v₂] 0 0 ∧
      C ∩ H = range a₁ ∪ range a₃ ∧ C ∩ V = range a₂ ∪ range a₄ ∧ Disjoint H V ∧
      IsMarked (C ∪ H ∪ V) [e₁, v₁, e₄, h₁, e₃, v₂, e₂, h₂] 1 0 := by
  have hC := isMarked_discC
  have hH := isMarked_discH
  have hV := isMarked_discV
  have hCH : range discC ∩ range discH =
      range (side 0 (Complex.I ^ 0)) ∪ range (side 0 (Complex.I ^ 2)) := by
    refine Subset.antisymm range_discC_inter_range_discH (union_subset
      (subset_inter (hC.subset _ (by simp)) ?_) (subset_inter (hC.subset _ (by simp)) ?_))
    · rw [← range_reverseArc]
      exact hH.subset _ (by simp)
    · rw [← range_reverseArc]
      exact hH.subset _ (by simp)
  have hCV : range discC ∩ range discV =
      range (side 0 (Complex.I ^ 1)) ∪ range (side 0 (Complex.I ^ 3)) := by
    refine Subset.antisymm range_discC_inter_range_discV (union_subset
      (subset_inter (hC.subset _ (by simp)) ?_) (subset_inter (hC.subset _ (by simp)) ?_))
    · rw [← range_reverseArc]
      exact hV.subset _ (by simp)
    · rw [← range_reverseArc]
      exact hV.subset _ (by simp)
  have hCsub : range discC ⊆ range discC ∪ range discH ∪ range discV :=
    subset_union_left.trans subset_union_left
  have hHsub : range discH ⊆ range discC ∪ range discH ∪ range discV :=
    subset_union_right.trans subset_union_left
  have hVsub : range discV ⊆ range discC ∪ range discH ∪ range discV := subset_union_right
  refine ⟨range discC, range discH, range discV, side 0 (Complex.I ^ 0), side 0 (Complex.I ^ 1),
    side 0 (Complex.I ^ 2), side 0 (Complex.I ^ 3), discArc discC (ang 0 1 1) (ang 0 1 2),
    discArc discC (ang 0 1 3) (ang 0 1 4), discArc discC (ang 0 1 5) (ang 0 1 6),
    discArc discC (ang 0 1 7) (ang 0 1 8), discArc discH (ang 2 2 1) (ang 2 2 2),
    discArc discH (ang 2 2 3) (ang 2 2 4), discArc discV (ang 3 2 1) (ang 3 2 2),
    discArc discV (ang 3 2 3) (ang 3 2 4), hC, hH, hV, hCH, hCV,
    disjoint_range_discH_range_discV, isOfType_union,
    isClosedChain_outer hC.isClosedChain hH.isClosedChain hV.isClosedChain hC.subset hH.subset
      hV.subset hCH hCV disjoint_range_discH_range_discV, ?_, ?_⟩
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hC.subset _ (by simp)).trans hCsub
    · exact (hV.subset _ (by simp)).trans hVsub
    · exact (hC.subset _ (by simp)).trans hCsub
    · exact (hH.subset _ (by simp)).trans hHsub
    · exact (hC.subset _ (by simp)).trans hCsub
    · exact (hV.subset _ (by simp)).trans hVsub
    · exact (hC.subset _ (by simp)).trans hCsub
    · exact (hH.subset _ (by simp)).trans hHsub
  · intro a ha
    have hout : IsOuter (a : Circle × Circle) := by
      simp only [mem_iUnion, List.mem_cons, List.not_mem_nil, or_false, exists_prop] at ha
      obtain ⟨c, hc, s, hs⟩ := ha
      rw [← hs]
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact isOuter_discC 0 s
      · exact isOuter_discV 0 s
      · exact isOuter_discC 3 s
      · exact isOuter_discH 0 s
      · exact isOuter_discC 2 s
      · exact isOuter_discV 1 s
      · exact isOuter_discC 1 s
      · exact isOuter_discH 1 s
    exact not_isPlanarAt_of_mem_closure_compl a.2 (isPlanarAt_torus _) hout.mem_closure

end Surface
