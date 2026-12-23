import Canon.Models.TangleStacking.VerticalMove

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

/-- The steep slope of the upper squeeze, `1/(4η) + 1/8`: steep enough to lift the height `4η` to
`½ + 2η` after leaving the identity at `η`. -/
def squeezeSlope (η : ℝ) : ℝ := 1 / (4 * η) + 1 / 8

/-- The defining relation of the steep slope: `2 η m = ½ + η/4`. -/
theorem two_mul_squeezeSlope {η : ℝ} (hη : 0 < η) :
    2 * η * squeezeSlope η = 1 / 2 + η / 4 := by
  unfold squeezeSlope
  field_simp
  ring

/-- The steep slope is at least `1` when `η ≤ 1/8`. -/
theorem one_le_squeezeSlope {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 8) : 1 ≤ squeezeSlope η := by
  unfold squeezeSlope
  have : 2 ≤ 1 / (4 * η) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith

/-- The upper squeeze: the identity near `0` and `1`, and `h ↦ (1 + h)/2` in the middle. -/
def upperSqueezeU (η h : ℝ) : ℝ :=
  h + (squeezeSlope η - 1) * corner η (h - η) + (1 / 2 - squeezeSlope η) * corner η (h - 3 * η)
    - 3 / 8 * corner η (h - (1 - 4 * η)) + 7 / 8 * corner η (h - (1 - 2 * η))

/-- A shifted smoothed corner has the shifted rescaled transition as derivative. -/
theorem hasDerivAt_corner_sub (η c h : ℝ) :
    HasDerivAt (fun x => corner η (x - c)) (Real.smoothTransition ((h - c) / η)) h := by
  have := (hasDerivAt_corner η (h - c)).comp h ((hasDerivAt_id h).sub_const c)
  rw [mul_one] at this
  exact this

/-- The derivative of the upper squeeze. -/
theorem hasDerivAt_upperSqueeze (η h : ℝ) :
    HasDerivAt (upperSqueezeU η) (1 + (squeezeSlope η - 1) * Real.smoothTransition ((h - η) / η)
      + (1 / 2 - squeezeSlope η) * Real.smoothTransition ((h - 3 * η) / η)
      - 3 / 8 * Real.smoothTransition ((h - (1 - 4 * η)) / η)
      + 7 / 8 * Real.smoothTransition ((h - (1 - 2 * η)) / η)) h := by
  have h1 := (hasDerivAt_corner_sub η η h).const_mul (squeezeSlope η - 1)
  have h2 := (hasDerivAt_corner_sub η (3 * η) h).const_mul (1 / 2 - squeezeSlope η)
  have h3 := (hasDerivAt_corner_sub η (1 - 4 * η) h).const_mul (3 / 8 : ℝ)
  have h4 := (hasDerivAt_corner_sub η (1 - 2 * η) h).const_mul (7 / 8 : ℝ)
  exact ((((hasDerivAt_id h).add h1).add h2).sub h3).add h4

/-- The upper squeeze is smooth. -/
theorem contDiff_upperSqueezeU (η : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (upperSqueezeU η) := by
  have hc : ∀ c : ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : ℝ => corner η (x - c) :=
    fun c => (contDiff_corner η).comp (contDiff_id.sub contDiff_const)
  unfold upperSqueezeU
  exact (((contDiff_id.add (contDiff_const.mul (hc η))).add (contDiff_const.mul (hc _))).sub
    (contDiff_const.mul (hc _))).add (contDiff_const.mul (hc _))

/-- The smooth transition rescaled by `η > 0` vanishes left of its corner. -/
theorem smoothTransition_div_of_le {η x : ℝ} (hη : 0 < η) (hx : x ≤ 0) :
    Real.smoothTransition (x / η) = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx hη.le)

/-- The smooth transition rescaled by `η > 0` is `1` from `η` on. -/
theorem smoothTransition_div_of_ge {η x : ℝ} (hη : 0 < η) (hx : η ≤ x) :
    Real.smoothTransition (x / η) = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ hη).2 (by linarith))

/-- The upper squeeze has positive derivative: the slope lies between two consecutive slopes of
`1, m, ½, 1/8, 1`. -/
theorem deriv_upperSqueeze_pos {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 8) (h : ℝ) :
    0 < deriv (upperSqueezeU η) h := by
  rw [(hasDerivAt_upperSqueeze η h).deriv]
  have hm := one_le_squeezeSlope hη hη'
  set m := squeezeSlope η
  have s1 := Real.smoothTransition.nonneg ((h - η) / η)
  have s1' := Real.smoothTransition.le_one ((h - η) / η)
  have s2 := Real.smoothTransition.nonneg ((h - 3 * η) / η)
  have s2' := Real.smoothTransition.le_one ((h - 3 * η) / η)
  have s3 := Real.smoothTransition.nonneg ((h - (1 - 4 * η)) / η)
  have s3' := Real.smoothTransition.le_one ((h - (1 - 4 * η)) / η)
  have s4 := Real.smoothTransition.nonneg ((h - (1 - 2 * η)) / η)
  have s4' := Real.smoothTransition.le_one ((h - (1 - 2 * η)) / η)
  rcases le_or_gt h (3 * η) with hA | hA
  · rw [smoothTransition_div_of_le hη (by linarith : h - 3 * η ≤ 0),
      smoothTransition_div_of_le hη (by linarith : h - (1 - 4 * η) ≤ 0),
      smoothTransition_div_of_le hη (by linarith : h - (1 - 2 * η) ≤ 0)]
    nlinarith
  rcases le_or_gt h (1 - 4 * η) with hB | hB
  · rw [smoothTransition_div_of_ge hη (by linarith : η ≤ h - η),
      smoothTransition_div_of_le hη (by linarith : h - (1 - 4 * η) ≤ 0),
      smoothTransition_div_of_le hη (by linarith : h - (1 - 2 * η) ≤ 0)]
    nlinarith
  rcases le_or_gt h (1 - 2 * η) with hC | hC
  · rw [smoothTransition_div_of_ge hη (by linarith : η ≤ h - η),
      smoothTransition_div_of_ge hη (by linarith : η ≤ h - 3 * η),
      smoothTransition_div_of_le hη (by linarith : h - (1 - 2 * η) ≤ 0)]
    nlinarith
  · rw [smoothTransition_div_of_ge hη (by linarith : η ≤ h - η),
      smoothTransition_div_of_ge hη (by linarith : η ≤ h - 3 * η),
      smoothTransition_div_of_ge hη (by linarith : η ≤ h - (1 - 4 * η))]
    nlinarith

/-- The upper squeeze is strictly increasing. -/
theorem strictMono_upperSqueeze {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 8) :
    StrictMono (upperSqueezeU η) :=
  strictMono_of_deriv_pos (deriv_upperSqueeze_pos hη hη')

/-- The upper squeeze is the identity on `h ≤ η`. -/
theorem upperSqueeze_of_le {η h : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 8) (hh : h ≤ η) :
    upperSqueezeU η h = h := by
  unfold upperSqueezeU
  rw [corner_of_nonpos hη (by linarith : h - η ≤ 0), corner_of_nonpos hη (by linarith),
    corner_of_nonpos hη (by linarith), corner_of_nonpos hη (by linarith)]
  ring

/-- The upper squeeze is the identity on `h ≥ 1 - η`. -/
theorem upperSqueeze_of_ge {η h : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 8) (hh : 1 - η ≤ h) :
    upperSqueezeU η h = h := by
  have hm := two_mul_squeezeSlope hη
  unfold upperSqueezeU
  rw [corner_of_ge hη (by linarith : η ≤ h - η), corner_of_ge hη (by linarith : η ≤ h - 3 * η),
    corner_of_ge hη (by linarith : η ≤ h - (1 - 4 * η)),
    corner_of_ge hη (by linarith : η ≤ h - (1 - 2 * η))]
  linear_combination hm

/-- The upper squeeze is `h ↦ (1 + h)/2` on `[4η, 1 - 4η]`. -/
theorem upperSqueeze_of_mem {η h : ℝ} (hη : 0 < η) (hh : 4 * η ≤ h) (hh' : h ≤ 1 - 4 * η) :
    upperSqueezeU η h = (1 + h) / 2 := by
  have hm := two_mul_squeezeSlope hη
  unfold upperSqueezeU
  rw [corner_of_ge hη (by linarith : η ≤ h - η), corner_of_ge hη (by linarith : η ≤ h - 3 * η),
    corner_of_nonpos hη (by linarith : h - (1 - 4 * η) ≤ 0),
    corner_of_nonpos hη (by linarith : h - (1 - 2 * η) ≤ 0)]
  linear_combination hm

/-- The upper squeeze is the identity outside `[η, 1 - η]`. -/
theorem upperSqueeze_eq_self {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 8) (h : ℝ)
    (hh : h ≤ η ∨ 1 - η ≤ h) : upperSqueezeU η h = h := by
  rcases hh with hh | hh
  · exact upperSqueeze_of_le hη hη' hh
  · exact upperSqueeze_of_ge hη hη' hh

/-- The lower squeeze `h ↦ 1 - r (1 - h)`, the mirror of the upper squeeze: the identity near `0`
and `1`, and `h ↦ h / 2` in the middle. -/
def lowerSqueezeU (η h : ℝ) : ℝ := 1 - upperSqueezeU η (1 - h)

/-- The lower squeeze is smooth. -/
theorem contDiff_lowerSqueezeU (η : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (lowerSqueezeU η) :=
  contDiff_const.sub ((contDiff_upperSqueezeU η).comp (contDiff_const.sub contDiff_id))

/-- The lower squeeze has positive derivative. -/
theorem deriv_lowerSqueeze_pos {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 8) (h : ℝ) :
    0 < deriv (lowerSqueezeU η) h := by
  have hd : HasDerivAt (lowerSqueezeU η) (-(deriv (upperSqueezeU η) (1 - h) * (-1))) h := by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) h := by
      simpa using (hasDerivAt_id h).const_sub 1
    have h2 := ((((contDiff_upperSqueezeU η).differentiable
      (WithTop.coe_ne_zero.2 ENat.top_ne_zero)) (1 - h)).hasDerivAt).comp h h1
    exact h2.const_sub 1
  rw [hd.deriv]
  have := deriv_upperSqueeze_pos hη hη' (1 - h)
  linarith

/-- The lower squeeze is the identity outside `[η, 1 - η]`. -/
theorem lowerSqueeze_eq_self {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 8) (h : ℝ)
    (hh : h ≤ η ∨ 1 - η ≤ h) : lowerSqueezeU η h = h := by
  unfold lowerSqueezeU
  rw [upperSqueeze_eq_self hη hη' (1 - h)
    (by rcases hh with hh | hh <;> [right; left] <;> linarith)]
  ring

/-- The lower squeeze is `h ↦ h / 2` on `[4η, 1 - 4η]`. -/
theorem lowerSqueeze_of_mem {η h : ℝ} (hη : 0 < η) (hh : 4 * η ≤ h) (hh' : h ≤ 1 - 4 * η) :
    lowerSqueezeU η h = h / 2 := by
  unfold lowerSqueezeU
  rw [upperSqueeze_of_mem hη (by linarith) (by linarith)]
  ring

variable {Lab : Type w}

/-- `T` squeezed into the upper half of the slab away from its straight zones (heights `h` with
`4η ≤ h ≤ 1 - 4η` go to `(1 + h)/2`). -/
def upperMove (T : RibbonTangle Lab) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 8) : RibbonTangle Lab :=
  vertMove T (contDiff_upperSqueezeU η) (deriv_upperSqueeze_pos hη hη') hη (by linarith)
    (by linarith) (fun h hh => upperSqueeze_eq_self hη hη' h hh)

/-- The points of the upper move are those of `T` with heights moved by the upper squeeze. -/
theorem upperMove_toFun (T : RibbonTangle Lab) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 8) (x) :
    (upperMove T hη hη').toFun x = vertMap (upperSqueezeU η) (T.toFun x) := rfl

/-- The upper move of `T` is isotopic to `T`. -/
theorem isotopic_upperMove (T : RibbonTangle Lab) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 8) :
    T.Isotopic (upperMove T hη hη') :=
  isotopic_vertMove T _ _ _ _ _ _

/-- `T` squeezed into the lower half of the slab away from its straight zones (heights `h` with
`4η ≤ h ≤ 1 - 4η` go to `h / 2`). -/
def lowerMove (T : RibbonTangle Lab) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 8) : RibbonTangle Lab :=
  vertMove T (contDiff_lowerSqueezeU η) (deriv_lowerSqueeze_pos hη hη') hη (by linarith)
    (by linarith) (fun h hh => lowerSqueeze_eq_self hη hη' h hh)

/-- The points of the lower move are those of `T` with heights moved by the lower squeeze. -/
theorem lowerMove_toFun (T : RibbonTangle Lab) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 8) (x) :
    (lowerMove T hη hη').toFun x = vertMap (lowerSqueezeU η) (T.toFun x) := rfl

/-- The lower move of `T` is isotopic to `T`. -/
theorem isotopic_lowerMove (T : RibbonTangle Lab) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 8) :
    T.Isotopic (lowerMove T hη hη') :=
  isotopic_vertMove T _ _ _ _ _ _

end TangleStacking
