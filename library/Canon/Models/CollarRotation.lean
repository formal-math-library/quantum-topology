import Canon.Topology.Knot.ColoredJones.KauffmanBracket
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section

open Set unitInterval Topology

namespace CollarRotation

/-- `(r, z) ↦ r z` is injective on `(0, ∞) × S¹`. -/
theorem smul_circle_inj {r r' : ℝ} {z z' : Circle} (hr : 0 < r) (hr' : 0 < r')
    (h : r • (z : ℂ) = r' • (z' : ℂ)) : r = r' ∧ z = z' := by
  have hn := congrArg norm h
  rw [norm_smul, norm_smul, Circle.norm_coe, Circle.norm_coe, Real.norm_of_nonneg hr.le,
    Real.norm_of_nonneg hr'.le, mul_one, mul_one] at hn
  subst hn
  exact ⟨rfl, Circle.coe_injective (smul_right_injective ℂ hr.ne' h)⟩

/-- `Circle.exp` is injective on `[-1, 1]`. -/
theorem circle_exp_inj {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (h : Circle.exp a = Circle.exp b) : a = b := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  rw [abs_le] at ha hb
  have hπ := Real.two_le_pi
  obtain rfl : m = 0 := by
    rcases lt_trichotomy m 0 with hm0 | hm0 | hm0
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm0
      nlinarith
    · exact hm0
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
      nlinarith
  simpa using hm

/-- The coordinates of a point of `[-1, 1]³` lie in `[-1, 1]`. -/
theorem abs_coord_le (p : SkeinCube) : |p.1.1| ≤ 1 ∧ |p.1.2.1| ≤ 1 ∧ |p.1.2.2| ≤ 1 :=
  ⟨abs_le.2 ⟨p.2.1.1, p.2.2.1⟩, abs_le.2 ⟨p.2.1.2.1, p.2.2.2.1⟩,
    abs_le.2 ⟨p.2.1.2.2, p.2.2.2.2⟩⟩

/-- A rotated coordinate of a point of `[-1, 1]³` has absolute value at most `2`. -/
theorem abs_rot_le {c s x z : ℝ} (hc : |c| ≤ 1) (hs : |s| ≤ 1) (hx : |x| ≤ 1) (hz : |z| ≤ 1) :
    |c * x + s * z| ≤ 2 :=
  calc |c * x + s * z| ≤ |c * x| + |s * z| := abs_add_le _ _
    _ = |c| * |x| + |s| * |z| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * 1 + 1 * 1 := by gcongr
    _ = 2 := by norm_num

/-- The first coordinate `x cos πt + z sin πt` after the turn through `πt` of the `(x, z)` plane. -/
def rotX (t : ℝ) (p : SkeinCube) : ℝ :=
  Real.cos (Real.pi * t) * p.1.1 + Real.sin (Real.pi * t) * p.1.2.2

/-- The third coordinate `-x sin πt + z cos πt` after the turn through `πt`. -/
def rotZ (t : ℝ) (p : SkeinCube) : ℝ :=
  -Real.sin (Real.pi * t) * p.1.1 + Real.cos (Real.pi * t) * p.1.2.2

/-- The rotated coordinates lie in `[-2, 2]`. -/
theorem abs_rotX_le (t : ℝ) (p : SkeinCube) : |rotX t p| ≤ 2 :=
  abs_rot_le (Real.abs_cos_le_one _) (Real.abs_sin_le_one _) (abs_le.2 ⟨p.2.1.1, p.2.2.1⟩)
    (abs_le.2 ⟨p.2.1.2.2, p.2.2.2.2⟩)

/-- The rotated coordinates lie in `[-2, 2]`. -/
theorem abs_rotZ_le (t : ℝ) (p : SkeinCube) : |rotZ t p| ≤ 2 :=
  abs_rot_le (by rw [abs_neg]; exact Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
    (abs_le.2 ⟨p.2.1.1, p.2.2.1⟩) (abs_le.2 ⟨p.2.1.2.2, p.2.2.2.2⟩)

/-- The turn is injective: its rotated coordinates and `y` recover the point. -/
theorem rot_injective {t : ℝ} {p p' : SkeinCube} (hx : rotX t p = rotX t p')
    (hy : p.1.2.1 = p'.1.2.1) (hz : rotZ t p = rotZ t p') : p = p' := by
  simp only [rotX] at hx
  simp only [rotZ] at hz
  have e := Real.sin_sq_add_cos_sq (Real.pi * t)
  have ex : p.1.1 = p'.1.1 := by
    linear_combination Real.cos (Real.pi * t) * hx - Real.sin (Real.pi * t) * hz -
      (p.1.1 - p'.1.1) * e
  have ez : p.1.2.2 = p'.1.2.2 := by
    linear_combination Real.sin (Real.pi * t) * hx + Real.cos (Real.pi * t) * hz -
      (p.1.2.2 - p'.1.2.2) * e
  exact Subtype.ext (Prod.ext ex (Prod.ext hy ez))

/-- The chart at stage `t`, at double scale: `((1 - z'/8) e^{ix'/4}, e^{iy/4})` for the rotated
coordinates `(x', z')`. -/
def wideChart (t : ℝ) : C(SkeinCube, ℂ × Circle) :=
  ⟨fun p => (((1 : ℝ) - rotZ t p / 8) • (Circle.exp (rotX t p / 4) : ℂ),
    Circle.exp (p.1.2.1 / 4)), by unfold rotX rotZ; fun_prop⟩

/-- Every stage at double scale is injective. -/
theorem wideChart_injective (t : ℝ) : Function.Injective (wideChart t) := by
  intro p p' h
  simp only [wideChart, ContinuousMap.coe_mk, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hx := abs_le.1 (abs_rotX_le t p)
  have hx' := abs_le.1 (abs_rotX_le t p')
  have hz := abs_le.1 (abs_rotZ_le t p)
  have hz' := abs_le.1 (abs_rotZ_le t p')
  obtain ⟨hr, he⟩ := smul_circle_inj (by linarith) (by linarith) h1
  have ex := circle_exp_inj (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) he
  have hy := abs_le.1 (abs_coord_le p).2.1
  have hy' := abs_le.1 (abs_coord_le p').2.1
  have ey := circle_exp_inj (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) h2
  exact rot_injective (by linarith) (by linarith) (by linarith)

/-- The half turn: at time `t` the chart `((1 - z'/16) e^{ix'/8}, e^{iy/8})`. -/
def halfTurn : C(I × SkeinCube, ℂ × Circle) :=
  ⟨fun q => (((1 : ℝ) - rotZ q.1 q.2 / 16) • (Circle.exp (rotX q.1 q.2 / 8) : ℂ),
    Circle.exp (q.2.1.2.1 / 8)), by unfold rotX rotZ; fun_prop⟩

/-- The chart `(x, y, z) ↦ ((1 - z/16) e^{ix/8}, e^{iy/8})` (the reversed unit collar's). -/
def flipChart : C(SkeinCube, ℂ × Circle) :=
  ⟨fun p => (((1 : ℝ) - p.1.2.2 / 16) • (Circle.exp (p.1.1 / 8) : ℂ), Circle.exp (p.1.2.1 / 8)),
    by fun_prop⟩

/-- The chart `(x, y, z) ↦ ((1 + z/16) e^{-ix/8}, e^{iy/8})` (the mirrored unit collar chart). -/
def mirrorChart : C(SkeinCube, ℂ × Circle) :=
  ⟨fun p => (((1 : ℝ) + p.1.2.2 / 16) • (Circle.exp (-p.1.1 / 8) : ℂ),
    Circle.exp (p.1.2.1 / 8)), by fun_prop⟩

/-- Every stage of the half turn is a tame ball: the double-scale chart after `halfBall`. -/
theorem isTameBall_halfTurn (t : I) : IsTameBall (ℂ × Circle) (halfTurn.curry t) := by
  refine ⟨wideChart t, ((wideChart t).continuous.isClosedEmbedding
    (wideChart_injective t)).isEmbedding, ?_⟩
  ext1 p
  simp only [halfTurn, wideChart, rotX, rotZ, SkeinCube.halfBall, ContinuousMap.comp_apply,
    ContinuousMap.curry_apply, ContinuousMap.coe_mk, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring_nf

/-- The mirrored unit collar chart is isotopic to the reversed collar's chart through tame
charts: the half turn of the `(x, z)` plane. -/
theorem mirrorChart_mem_isotopicBalls : mirrorChart ∈ isotopicBalls (ℂ × Circle) flipChart := by
  refine ⟨halfTurn, isTameBall_halfTurn, fun p => ?_, fun p => ?_⟩
  · simp [halfTurn, flipChart, rotX, rotZ]
  · simp only [halfTurn, mirrorChart, rotX, rotZ, ContinuousMap.coe_mk, Set.Icc.coe_one,
      mul_one, Real.cos_pi, Real.sin_pi]
    ring_nf

end CollarRotation
