/-
The projected sheet of the twist-spun trefoil.
-/
import Canon.Lemmas.SurfaceKnot.TwistSpun.SpherePoint
import Canon.Lemmas.SurfaceKnot.TwistSpun.Height

/-!
# The projected sheet

`sheetShadow (φ, t)` is the projection of `sheetValue (φ, t)`.  Its two partial derivatives and
their cross product `sheetNormal` are explicit in the height `turnedZ` and in the slope
`turnedSlope`, the rate of change of `turnedY` along the arc.

## Main results

* `SurfaceKnot.TwistSpun.sheetShadow_eq_iff`: the fibres;
* `SurfaceKnot.TwistSpun.sheetNormal_eq_zero_iff`: where it is no immersion;
* `SurfaceKnot.TwistSpun.inner_sheetNormal`: how the sheet through one point moves across another.
-/

noncomputable section

open Real Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace SurfaceKnot.TwistSpun

/-- The derivative of `turnedY` along the arc. -/
def turnedSlope (φ t : ℝ) : ℝ := cos φ * deriv trefoilY t + sin φ * deriv trefoilZ t

/-- The projection of the point over the parameters `(φ, t)`. -/
def sheetShadow (q : ℝ × ℝ) : E3 :=
  !₂[trefoilX q.2 / 64, spinRadius q * cos (q.1 / 2), spinRadius q * sin (q.1 / 2)]

theorem projection_sheetValue (q : ℝ × ℝ) : projection (sheetValue q) = sheetShadow q := by
  ext i
  fin_cases i <;> simp [projection, sheetValue, sheetShadow]

theorem sheetValue_apply_three (q : ℝ × ℝ) : sheetValue q 3 = turnedZ q.1 q.2 / 1024 := by
  simp [sheetValue]

theorem hasDerivAt_turnedY_left (φ t : ℝ) :
    HasDerivAt (fun s => turnedY s t) (turnedZ φ t) φ :=
  (((hasDerivAt_cos φ).mul_const _).add ((hasDerivAt_sin φ).mul_const _)).congr_deriv
    (by simp [turnedZ])

theorem hasDerivAt_turnedY_right (φ t : ℝ) :
    HasDerivAt (fun s => turnedY φ s) (turnedSlope φ t) t :=
  (((contDiff_trefoilY.differentiable (by simp) t).hasDerivAt.const_mul _).add
    ((contDiff_trefoilZ.differentiable (by simp) t).hasDerivAt.const_mul _)).congr_deriv
      (by simp [turnedSlope])

theorem abs_turnedY_lt (φ t : ℝ) : |turnedY φ t| < 1024 := by
  have hb := bend_mem t
  rcases le_or_gt 3 |t| with h | h
  · simp [turnedY, trefoilY, trefoilZ, bend_eq_zero h]
  · have h3 := abs_lt.1 h
    have hY : |trefoilY t| ≤ 81 := by
      rw [trefoilY, abs_mul, abs_of_nonneg hb.1]
      refine (mul_le_of_le_one_left (abs_nonneg _) hb.2).trans (abs_le.2 ?_)
      have h9 : t ^ 2 ≤ 9 := by nlinarith [h3.1, h3.2]
      constructor <;> nlinarith [sq_nonneg (t ^ 2 - 2), sq_nonneg t, h9]
    have hZ : |trefoilZ t| ≤ 273 := by
      rw [trefoilZ, abs_mul, abs_of_nonneg hb.1]
      refine (mul_le_of_le_one_left (abs_nonneg _) hb.2).trans ((abs_sub _ _).trans ?_)
      rw [abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
      nlinarith [pow_le_pow_left₀ (abs_nonneg t) h.le 5]
    calc |turnedY φ t| ≤ |cos φ * trefoilY t| + |sin φ * trefoilZ t| := abs_add_le _ _
      _ ≤ 81 + 273 := add_le_add
          (by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans hY)
          (by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans hZ)
      _ < 1024 := by norm_num

theorem spinRadius_pos (q : ℝ × ℝ) : 0 < spinRadius q := by
  have := abs_lt.1 (abs_turnedY_lt q.1 q.2)
  simp only [spinRadius]
  linarith

theorem turned_add_period (φ t : ℝ) (k : ℤ) :
    turnedY (φ + k * (4 * π)) t = turnedY φ t ∧ turnedZ (φ + k * (4 * π)) t = turnedZ φ t := by
  have e : φ + k * (4 * π) = φ + ((2 * k : ℤ) : ℝ) * (2 * π) := by push_cast; ring
  simp only [turnedY, turnedZ, e, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, and_self]

/-- Two pairs of parameters have one projection when the angles differ by turns of `4π` and the
turned points agree in the two seen coordinates. -/
theorem sheetShadow_eq_iff {p q : ℝ × ℝ} :
    sheetShadow p = sheetShadow q ↔ (∃ k : ℤ, p.1 = q.1 + k * (4 * π)) ∧
      trefoilX p.2 = trefoilX q.2 ∧ turnedY q.1 p.2 = turnedY q.1 q.2 := by
  constructor
  · intro h
    have h0 := congrArg (fun u : E3 => u 0) h
    have h1 := congrArg (fun u : E3 => u 1) h
    have h2 := congrArg (fun u : E3 => u 2) h
    simp [sheetShadow] at h0 h1 h2
    have hp := spinRadius_pos p
    have hq := spinRadius_pos q
    have hsq : spinRadius p ^ 2 = spinRadius q ^ 2 := by
      linear_combination (spinRadius p * cos (p.1 / 2) + spinRadius q * cos (q.1 / 2)) * h1 +
        (spinRadius p * sin (p.1 / 2) + spinRadius q * sin (q.1 / 2)) * h2 -
        spinRadius p ^ 2 * sin_sq_add_cos_sq (p.1 / 2) +
        spinRadius q ^ 2 * sin_sq_add_cos_sq (q.1 / 2)
    have hr : spinRadius p = spinRadius q :=
      (pow_left_inj₀ hp.le hq.le two_ne_zero).1 hsq
    rw [hr, mul_right_inj' hq.ne'] at h1 h2
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj h1 h2)
    have hpk : p.1 = q.1 + k * (4 * π) := by linarith
    refine ⟨⟨k, hpk⟩, h0, ?_⟩
    simp only [spinRadius, hpk, (turned_add_period q.1 p.2 k).1] at hr
    linarith
  · rintro ⟨⟨k, hk⟩, hX, hY⟩
    have e : p.1 / 2 = q.1 / 2 + k * (2 * π) := by rw [hk]; ring
    have hρ : spinRadius p = spinRadius q := by
      simp [spinRadius, hk, (turned_add_period q.1 p.2 k).1, hY]
    ext i
    fin_cases i <;> simp [sheetShadow, e, hX, hρ, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

theorem contDiff_sheetShadow : ContDiff ℝ ∞ sheetShadow := by
  refine (contDiff_euclidean (𝕜 := ℝ)).2 fun i => ?_
  have hY := contDiff_trefoilY
  have hZ := contDiff_trefoilZ
  have hX := contDiff_trefoilX
  fin_cases i <;> simp [sheetShadow, spinRadius, turnedY] <;> fun_prop

/-- The partial derivative of the projection in the angle. -/
def sheetAngleDeriv (q : ℝ × ℝ) : E3 :=
  !₂[0, turnedZ q.1 q.2 / 1024 * cos (q.1 / 2) + spinRadius q * (-sin (q.1 / 2) * (1 / 2)),
    turnedZ q.1 q.2 / 1024 * sin (q.1 / 2) + spinRadius q * (cos (q.1 / 2) * (1 / 2))]

/-- The partial derivative of the projection along the arc. -/
def sheetArcDeriv (q : ℝ × ℝ) : E3 :=
  !₂[deriv trefoilX q.2 / 64, turnedSlope q.1 q.2 / 1024 * cos (q.1 / 2),
    turnedSlope q.1 q.2 / 1024 * sin (q.1 / 2)]

theorem fderiv_sheetShadow_fst (q : ℝ × ℝ) :
    fderiv ℝ sheetShadow q (1, 0) = sheetAngleDeriv q := by
  obtain ⟨φ, t⟩ := q
  refine fderiv_apply_fst (contDiff_sheetShadow.differentiable (by simp) _) ?_
  have hh : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) φ := (hasDerivAt_id' φ).div_const 2
  have hρ : HasDerivAt (fun s => spinRadius (s, t)) (turnedZ φ t / 1024) φ :=
    ((hasDerivAt_turnedY_left φ t).div_const 1024).const_add 2
  exact hasDerivAt_vec3 (a := fun _ => trefoilX t / 64) (hasDerivAt_const φ _) (hρ.mul hh.cos)
    (hρ.mul hh.sin)

theorem fderiv_sheetShadow_snd (q : ℝ × ℝ) :
    fderiv ℝ sheetShadow q (0, 1) = sheetArcDeriv q := by
  obtain ⟨φ, t⟩ := q
  refine fderiv_apply_snd (contDiff_sheetShadow.differentiable (by simp) _) ?_
  have hρ : HasDerivAt (fun s => spinRadius (φ, s)) (turnedSlope φ t / 1024) t :=
    ((hasDerivAt_turnedY_right φ t).div_const 1024).const_add 2
  exact hasDerivAt_vec3 (a := fun s => trefoilX s / 64)
    (b := fun s => spinRadius (φ, s) * cos (φ / 2)) (c := fun s => spinRadius (φ, s) * sin (φ / 2))
    ((contDiff_trefoilX.differentiable (by simp) t).hasDerivAt.div_const _)
    (hρ.mul_const _) (hρ.mul_const _)

theorem fderiv_sheetShadow_apply (q x : ℝ × ℝ) :
    fderiv ℝ sheetShadow q x = x.1 • sheetAngleDeriv q + x.2 • sheetArcDeriv q := by
  rw [← fderiv_sheetShadow_fst, ← fderiv_sheetShadow_snd, ← map_smul, ← map_smul, ← map_add]
  simp

/-- The cross product of the two partial derivatives of the projection. -/
def sheetNormal (q : ℝ × ℝ) : E3 := cross₃ (sheetAngleDeriv q) (sheetArcDeriv q)

theorem sheetNormal_eq (q : ℝ × ℝ) : sheetNormal q =
    !₂[-(spinRadius q * turnedSlope q.1 q.2 / 2048),
      deriv trefoilX q.2 / 64 *
        (turnedZ q.1 q.2 / 1024 * sin (q.1 / 2) + spinRadius q * cos (q.1 / 2) / 2),
      -(deriv trefoilX q.2 / 64 *
        (turnedZ q.1 q.2 / 1024 * cos (q.1 / 2) - spinRadius q * sin (q.1 / 2) / 2))] := by
  ext i
  fin_cases i <;> simp [sheetNormal, sheetAngleDeriv, sheetArcDeriv, cross₃_apply_zero,
    cross₃_apply_one, cross₃_apply_two]
  · linear_combination
      (-(spinRadius q * turnedSlope q.1 q.2) / 2048) * sin_sq_add_cos_sq (q.1 / 2)
  · ring
  · ring

/-- The projection is no immersion where the arc is vertical and its turned slope vanishes. -/
theorem sheetNormal_eq_zero_iff (q : ℝ × ℝ) :
    sheetNormal q = 0 ↔ deriv trefoilX q.2 = 0 ∧ turnedSlope q.1 q.2 = 0 := by
  have hρ := spinRadius_pos q
  rw [sheetNormal_eq]
  constructor
  · intro h
    have h0 := congrArg (fun u : E3 => u 0) h
    have h1 := congrArg (fun u : E3 => u 1) h
    have h2 := congrArg (fun u : E3 => u 2) h
    simp [hρ.ne'] at h0 h1 h2
    refine ⟨?_, h0⟩
    by_contra hX
    have a := h1.resolve_left hX
    have b := h2.resolve_left hX
    have : spinRadius q / 2 = 0 := by
      linear_combination cos (q.1 / 2) * a - sin (q.1 / 2) * b -
        spinRadius q / 2 * sin_sq_add_cos_sq (q.1 / 2)
    linarith
  · rintro ⟨hX, hH⟩
    ext i
    fin_cases i <;> simp [hX, hH]

/-- Where two points have one angle and one projection: the rate at which the second sheet moves
across the first along a direction of its parameters. -/
theorem inner_sheetNormal {φ t u : ℝ} (h : turnedY φ t = turnedY φ u) (x : ℝ × ℝ) :
    ⟪sheetNormal (φ, u), x.1 • sheetAngleDeriv (φ, t) + x.2 • sheetArcDeriv (φ, t)⟫ =
      spinRadius (φ, t) / (131072 : ℝ) *
        (x.1 * (deriv trefoilX u * (turnedZ φ t - turnedZ φ u)) +
          x.2 * (deriv trefoilX u * turnedSlope φ t - deriv trefoilX t * turnedSlope φ u)) := by
  have hρ : spinRadius (φ, u) = spinRadius (φ, t) := by simp [spinRadius, h]
  rw [sheetNormal_eq]
  simp [PiLp.inner_apply, Fin.sum_univ_three, sheetAngleDeriv, sheetArcDeriv, hρ]
  linear_combination spinRadius (φ, t) * deriv trefoilX u / 131072 *
    (x.1 * (turnedZ φ t - turnedZ φ u) + x.2 * turnedSlope φ t) * sin_sq_add_cos_sq (φ / 2)

/-- A combination of normals at points with one angle and one projection vanishes only if the
combinations of their three ingredients do. -/
theorem combination_sheetNormal_eq_zero {n : ℕ} {φ r : ℝ} (u : Fin n → ℝ) (p : Fin n → ℝ)
    (hρ : ∀ i, spinRadius (φ, u i) = r) (h : ∑ i, p i • sheetNormal (φ, u i) = 0) :
    ∑ i, p i * turnedSlope φ (u i) = 0 ∧ ∑ i, p i * deriv trefoilX (u i) = 0 ∧
      ∑ i, p i * (deriv trefoilX (u i) * turnedZ φ (u i)) = 0 := by
  have hr : 0 < r ∨ n = 0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact Or.inr h
    · exact Or.inl (hρ ⟨0, h⟩ ▸ spinRadius_pos _)
  rcases hr with hr | rfl
  swap
  · simp
  have h0 := congrArg (fun v : E3 => v 0) h
  have h1 := congrArg (fun v : E3 => v 1) h
  have h2 := congrArg (fun v : E3 => v 2) h
  simp only [sheetNormal_eq, hρ] at h0 h1 h2
  simp at h0 h1 h2
  set s := sin (φ / 2)
  set c := cos (φ / 2)
  have hcs : s ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq (φ / 2)
  refine ⟨?_, ?_, ?_⟩
  · have : (r / 2048) * ∑ i, p i * turnedSlope φ (u i) = 0 := by
      rw [Finset.mul_sum, ← h0]
      exact Finset.sum_congr rfl fun i _ => by ring
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  · have : (r / 128) * ∑ i, p i * deriv trefoilX (u i) = 0 := by
      have e : ∑ i, (r / 128) * (p i * deriv trefoilX (u i)) =
          c * ∑ i, p i * (deriv trefoilX (u i) / 64 * (turnedZ φ (u i) / 1024 * s + r * c / 2)) -
            s * ∑ i, p i * (deriv trefoilX (u i) / 64 *
              (turnedZ φ (u i) / 1024 * c - r * s / 2)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by
          linear_combination (-(r / 128) * (p i * deriv trefoilX (u i))) * hcs
      rw [Finset.mul_sum, e, h1, h2]
      ring
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  · have : (1 / 65536 : ℝ) * ∑ i, p i * (deriv trefoilX (u i) * turnedZ φ (u i)) = 0 := by
      have e : ∑ i, (1 / 65536 : ℝ) * (p i * (deriv trefoilX (u i) * turnedZ φ (u i))) =
          s * ∑ i, p i * (deriv trefoilX (u i) / 64 * (turnedZ φ (u i) / 1024 * s + r * c / 2)) +
            c * ∑ i, p i * (deriv trefoilX (u i) / 64 *
              (turnedZ φ (u i) / 1024 * c - r * s / 2)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by
          linear_combination (-(1 / 65536 : ℝ) *
            (p i * (deriv trefoilX (u i) * turnedZ φ (u i)))) * hcs
      rw [Finset.mul_sum, e, h1, h2]
      ring
    exact (mul_eq_zero.1 this).resolve_left (by norm_num)

/-- The determinant of three normals at points with one angle and one projection, taken as rows,
in terms of their ingredients. -/
theorem det_sheetNormal {φ r : ℝ} (u : Fin 3 → ℝ) (hρ : ∀ i, spinRadius (φ, u i) = r) :
    (Matrix.of fun i => ⇑(sheetNormal (φ, u i))).det =
      r ^ 2 / (2048 * 128 * 65536) * (Matrix.of fun i => ![turnedSlope φ (u i),
        deriv trefoilX (u i), deriv trefoilX (u i) * turnedZ φ (u i)]).det := by
  simp [Matrix.det_fin_three, sheetNormal_eq, hρ]
  linear_combination (r ^ 2 / (2048 * 128 * 65536) *
    (turnedSlope φ (u 0) * deriv trefoilX (u 1) * deriv trefoilX (u 2) *
        (turnedZ φ (u 2) - turnedZ φ (u 1)) -
      turnedSlope φ (u 1) * deriv trefoilX (u 0) * deriv trefoilX (u 2) *
        (turnedZ φ (u 2) - turnedZ φ (u 0)) +
      turnedSlope φ (u 2) * deriv trefoilX (u 0) * deriv trefoilX (u 1) *
        (turnedZ φ (u 1) - turnedZ φ (u 0)))) * sin_sq_add_cos_sq (φ / 2)

end SurfaceKnot.TwistSpun
