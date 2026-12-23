import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Twists of the unit disc

For a centre `c` in the complex plane, a radius `ρ > 0` and an angle `a`, the twist
`DiscTwist.rotate c ρ a` rotates each circle about `c` by an angle that depends on its radius
`r`: the angle is `a` for `r ≤ ρ / 2`, it is `0` for `ρ ≤ r`, and it is affine in `r` in
between. Twists with the same centre and radius form a one-parameter group, so they are
homeomorphisms of the plane; when the disc of radius `ρ` about `c` lies in the closed unit disc
they restrict to homeomorphisms `DiscTwist.homeo` of the closed unit disc that fix the unit
circle pointwise. With `a = π` this is a half twist, which exchanges the two ends of every
diameter of the circle of radius `ρ / 2` about `c`; with `a = 2 π` it is a Dehn twist.
-/

namespace DiscTwist

/-- The profile of a twist of radius `ρ`, as a function of the distance `r` to the centre: the
value is `1` for `r ≤ ρ / 2` and `0` for `ρ ≤ r`, and it is affine in between. -/
noncomputable def profile (ρ r : ℝ) : ℝ :=
  max 0 (min 1 (2 * (ρ - r) / ρ))

/-- The twist of the plane about the centre `c` with radius `ρ` and angle `a`: the point `z` is
rotated counterclockwise about `c` by the angle `a * profile ρ |z - c|`. So the closed disc of
radius `ρ / 2` about `c` is rotated rigidly by the angle `a`, the points at distance at least
`ρ` from `c` are fixed, and the angle of rotation decreases in between. -/
noncomputable def rotate (c : ℂ) (ρ a : ℝ) (z : ℂ) : ℂ :=
  c + (z - c) * Complex.exp ((a * profile ρ ‖z - c‖ : ℝ) * Complex.I)

/-- The profile vanishes from the radius `ρ` on. -/
theorem profile_of_le {ρ r : ℝ} (hρ : 0 < ρ) (h : ρ ≤ r) : profile ρ r = 0 := by
  have h1 : 2 * (ρ - r) / ρ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hρ.le
  rw [profile, min_eq_right (h1.trans zero_le_one), max_eq_left h1]

/-- The profile is `1` up to the radius `ρ / 2`. -/
theorem profile_of_le_half {ρ r : ℝ} (hρ : 0 < ρ) (h : r ≤ ρ / 2) : profile ρ r = 1 := by
  have h1 : 1 ≤ 2 * (ρ - r) / ρ := by
    rw [le_div_iff₀ hρ]
    linarith
  rw [profile, min_eq_left h1, max_eq_right zero_le_one]

/-- Between the radii `ρ / 2` and `ρ` the profile is affine. -/
theorem profile_of_le_of_le {ρ r : ℝ} (hρ : 0 < ρ) (h : ρ / 2 ≤ r) (h' : r ≤ ρ) :
    profile ρ r = 2 * (ρ - r) / ρ := by
  have h1 : 2 * (ρ - r) / ρ ≤ 1 := by
    rw [div_le_one hρ]
    linarith
  have h0 : 0 ≤ 2 * (ρ - r) / ρ := div_nonneg (by linarith) hρ.le
  rw [profile, min_eq_right h1, max_eq_right h0]

/-- A twist preserves the distance to its centre. -/
theorem norm_rotate_sub (c : ℂ) (ρ a : ℝ) (z : ℂ) : ‖rotate c ρ a z - c‖ = ‖z - c‖ := by
  rw [rotate, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Twists with the same centre and radius compose by adding their angles. -/
theorem rotate_rotate (c : ℂ) (ρ a b : ℝ) (z : ℂ) :
    rotate c ρ a (rotate c ρ b z) = rotate c ρ (a + b) z := by
  have h := norm_rotate_sub c ρ b z
  rw [rotate, h, rotate, add_sub_cancel_left, rotate, mul_assoc, ← Complex.exp_add]
  congr 3
  push_cast
  ring

/-- The twist of angle `0` is the identity. -/
theorem rotate_zero (c : ℂ) (ρ : ℝ) (z : ℂ) : rotate c ρ 0 z = z := by
  simp [rotate]

/-- A twist of radius `ρ` fixes the points at distance at least `ρ` from its centre. -/
theorem rotate_of_le {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (a : ℝ) {z : ℂ} (h : ρ ≤ ‖z - c‖) :
    rotate c ρ a z = z := by
  simp [rotate, profile_of_le hρ h]

/-- A twist of radius `ρ` and angle `a` is the rotation by `a` on the disc of radius `ρ / 2`
about its centre. -/
theorem rotate_of_le_half {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (a : ℝ) {z : ℂ} (h : ‖z - c‖ ≤ ρ / 2) :
    rotate c ρ a z = c + (z - c) * Complex.exp (a * Complex.I) := by
  simp [rotate, profile_of_le_half hρ h]

/-- A half twist is the point reflection in its centre on the disc of radius `ρ / 2`. -/
theorem rotate_pi_of_le_half {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (h : ‖z - c‖ ≤ ρ / 2) :
    rotate c ρ Real.pi z = 2 * c - z := by
  rw [rotate_of_le_half hρ Real.pi h, Complex.exp_pi_mul_I]
  ring

/-- Twists are continuous. -/
theorem continuous_rotate (c : ℂ) (ρ a : ℝ) : Continuous (rotate c ρ a) := by
  unfold rotate profile
  fun_prop

/-- Twists with a fixed centre depend continuously on the radius, the angle and the point
together, as long as the radius does not vanish. -/
theorem continuous_rotate_comp (c : ℂ) {T : Type*} [TopologicalSpace T] {r a : T → ℝ} {w : T → ℂ}
    (hr : Continuous r) (ha : Continuous a) (hw : Continuous w) (hr0 : ∀ x, r x ≠ 0) :
    Continuous fun x => rotate c (r x) (a x) (w x) := by
  have hp : Continuous fun x => profile (r x) ‖w x - c‖ := by
    unfold profile
    exact continuous_const.max (continuous_const.min
      ((continuous_const.mul (hr.sub (hw.sub continuous_const).norm)).div hr hr0))
  unfold rotate
  exact continuous_const.add ((hw.sub continuous_const).mul
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (ha.mul hp)).mul continuous_const)))

/-- A twist whose disc of radius `ρ` lies in the closed unit disc maps the closed unit disc to
itself. -/
theorem norm_rotate_le {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hc : ‖c‖ + ρ ≤ 1) (a : ℝ) {z : ℂ}
    (hz : ‖z‖ ≤ 1) : ‖rotate c ρ a z‖ ≤ 1 := by
  by_cases h : ρ ≤ ‖z - c‖
  · rwa [rotate_of_le hρ a h]
  · have h1 : ‖rotate c ρ a z - c‖ < ρ := by
      rw [norm_rotate_sub]
      exact not_le.1 h
    have h2 : ‖rotate c ρ a z‖ ≤ ‖rotate c ρ a z - c‖ + ‖c‖ := by
      simpa using norm_add_le (rotate c ρ a z - c) c
    linarith

/-- A twist whose disc of radius `ρ` lies in the closed unit disc fixes the unit circle
pointwise. -/
theorem rotate_of_norm_eq_one {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hc : ‖c‖ + ρ ≤ 1) (a : ℝ) {z : ℂ}
    (hz : ‖z‖ = 1) : rotate c ρ a z = z := by
  apply rotate_of_le hρ
  have h1 := norm_sub_norm_le z c
  linarith

/-- Two twists commute when their discs of radii `ρ` and `ρ'` have disjoint interiors. -/
theorem rotate_comm {c c' : ℂ} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') (h : ρ + ρ' ≤ ‖c - c'‖)
    (a b : ℝ) (z : ℂ) : rotate c ρ a (rotate c' ρ' b z) = rotate c' ρ' b (rotate c ρ a z) := by
  have key : ∀ w : ℂ, ‖w - c‖ < ρ → ρ' ≤ ‖w - c'‖ := by
    intro w hw
    have h1 : ‖c - c'‖ ≤ ‖w - c‖ + ‖w - c'‖ := by
      have := norm_sub_le (w - c') (w - c)
      rw [sub_sub_sub_cancel_left] at this
      linarith
    linarith
  have key' : ∀ w : ℂ, ‖w - c'‖ < ρ' → ρ ≤ ‖w - c‖ := by
    intro w hw
    by_contra hcon
    exact absurd (key w (not_le.1 hcon)) (not_le.2 hw)
  by_cases h1 : ρ ≤ ‖z - c‖
  · rw [rotate_of_le hρ a h1]
    by_cases h2 : ρ' ≤ ‖z - c'‖
    · rw [rotate_of_le hρ' b h2, rotate_of_le hρ a h1]
    · apply rotate_of_le hρ
      apply key'
      rw [norm_rotate_sub]
      exact not_le.1 h2
  · have h2 : ρ' ≤ ‖z - c'‖ := key z (not_le.1 h1)
    rw [rotate_of_le hρ' b h2]
    symm
    apply rotate_of_le hρ'
    apply key
    rw [norm_rotate_sub]
    exact not_le.1 h1

/-- The twist about `c` with radius `ρ` and angle `a` as a homeomorphism of the closed unit
disc, for a centre `c` whose disc of radius `ρ` lies in the closed unit disc. Its inverse is the
twist of angle `-a`. -/
noncomputable def homeo (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hc : ‖c‖ + ρ ≤ 1) (a : ℝ) :
    Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1 where
  toFun z := ⟨rotate c ρ a z, mem_closedBall_zero_iff.2
    (norm_rotate_le hρ hc a (mem_closedBall_zero_iff.1 z.2))⟩
  invFun z := ⟨rotate c ρ (-a) z, mem_closedBall_zero_iff.2
    (norm_rotate_le hρ hc (-a) (mem_closedBall_zero_iff.1 z.2))⟩
  left_inv z := Subtype.ext (by
    show rotate c ρ (-a) (rotate c ρ a z) = z
    rw [rotate_rotate, neg_add_cancel, rotate_zero])
  right_inv z := Subtype.ext (by
    show rotate c ρ a (rotate c ρ (-a) z) = z
    rw [rotate_rotate, add_neg_cancel, rotate_zero])
  continuous_toFun := ((continuous_rotate c ρ a).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_rotate c ρ (-a)).comp continuous_subtype_val).subtype_mk _

/-- The homeomorphism of the disc is given by the twist of the plane. -/
theorem homeo_apply (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hc : ‖c‖ + ρ ≤ 1) (a : ℝ)
    (z : Metric.closedBall (0 : ℂ) 1) : (homeo c ρ hρ hc a z : ℂ) = rotate c ρ a z :=
  rfl

/-- The inverse of a twist is the twist of the opposite angle. -/
theorem homeo_symm_apply (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hc : ‖c‖ + ρ ≤ 1) (a : ℝ)
    (z : Metric.closedBall (0 : ℂ) 1) : ((homeo c ρ hρ hc a).symm z : ℂ) = rotate c ρ (-a) z :=
  rfl

end DiscTwist
