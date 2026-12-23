/-
The model chart of a cusp on the boundary: half of a flat cone opened up to a half-disc.
-/
import Canon.Lemmas.Surface.IdealRealization.CuspModel
import Canon.Lemmas.Surface.IdealRealization.Smooth

/-!
# The model chart of a cusp on the boundary

Around a vertex on the boundary of a surface glued from equilateral triangles, `m` corners of
angle `π / 3` fit together into a flat sector of angle `m π / 3`.  In the double of the surface
the vertex has `2 m` corners, and the model chart `Surface.cuspModel (2 * m)` of this cusp sends
the `m` corners of the surface to a half-plane.  Turned by a quarter, this is the right
half-plane: the map `w ↦ -i * Surface.cuspModel M k w`, for an even number `M` and a sector `k`
with `2 * k < M`, is the model chart of a cusp on the boundary.

## Main statements

* `Surface.cuspModel_add`: changing the sector of the model chart turns the image.
* `Surface.re_neg_I_mul_cuspModel_nonneg`: the first half of the sectors goes to the right
  half-plane.
* `Surface.re_neg_I_mul_cuspModel_of_first`, `Surface.re_neg_I_mul_cuspModel_of_last`: the two
  free sides of the first half go to the imaginary axis.
* `Surface.exists_neg_I_mul_cuspModel_eq`: every non-zero point of the right half-plane is in the
  image of the first half of the sectors.
* `Surface.isPosAffine_repr_add_mul`: a turn followed by a translation is an affine map of
  positive determinant.
-/

open Complex

noncomputable section

namespace Surface

/-- Passing from the sector `k` to the sector `j + k` turns the model chart of a cusp by the
angle `2 π j / m`. -/
theorem cuspModel_add (m j k : ℕ) (w : ℂ) :
    cuspModel m (j + k) w = exp (((2 * Real.pi * j / m : ℝ) : ℂ) * I) * cuspModel m k w := by
  unfold cuspModel
  rw [mul_left_comm, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  congr 4
  push_cast
  ring

/-- The imaginary part of the model chart of a cusp. -/
theorem im_cuspModel (m k : ℕ) (w : ℂ) :
    (cuspModel m k w).im = ‖w‖ * Real.sin ((2 * Real.pi * k + 6 * arg w) / m) := by
  unfold cuspModel
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- The real part of the quarter turn of a complex number. -/
theorem re_neg_I_mul (z : ℂ) : (-I * z).re = z.im := by
  simp

/-- **The first half of the sectors goes to the right half-plane**: for an even number `M` of
sectors and a sector `k` with `2 * k < M`, the model chart turned by a quarter has a non-negative
real part. -/
theorem re_neg_I_mul_cuspModel_nonneg {M k : ℕ} (hM : Even M) (hk : 2 * k < M) {w : ℂ}
    (h0 : 0 ≤ arg w) (h1 : arg w ≤ Real.pi / 3) : 0 ≤ (-I * cuspModel M k w).re := by
  rw [re_neg_I_mul, im_cuspModel]
  have hpi := Real.pi_pos
  obtain ⟨m, rfl⟩ := hM
  have hm : k + 1 ≤ m := by omega
  have hM' : (0 : ℝ) < ((m + m : ℕ) : ℝ) := by
    have : 0 < m + m := by omega
    exact_mod_cast this
  refine mul_nonneg (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
  · exact div_nonneg (by positivity) hM'.le
  · rw [div_le_iff₀ hM']
    have h2 : ((k : ℝ) + 1) ≤ m := by exact_mod_cast hm
    push_cast
    nlinarith

/-- The side of the first sector that is not shared with another sector goes to the imaginary
axis. -/
theorem re_neg_I_mul_cuspModel_of_first (M : ℕ) {w : ℂ} (h : arg w = 0) :
    (-I * cuspModel M 0 w).re = 0 := by
  rw [re_neg_I_mul, im_cuspModel, h]
  simp

/-- The side of the last sector of the first half that is not shared with another sector of
this half goes to the imaginary axis. -/
theorem re_neg_I_mul_cuspModel_of_last {M k : ℕ} (hk : 2 * (k + 1) = M) {w : ℂ}
    (h : arg w = Real.pi / 3) : (-I * cuspModel M k w).re = 0 := by
  rw [re_neg_I_mul, im_cuspModel, h]
  have hM : (M : ℝ) = 2 * (k + 1) := by exact_mod_cast hk.symm
  have hk' : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have e : (2 * Real.pi * k + 6 * (Real.pi / 3)) / M = Real.pi := by
    rw [hM]
    field_simp
    ring
  rw [e, Real.sin_pi, mul_zero]

/-- **Every non-zero point of the right half-plane is in the image of the first half of the
sectors** under the model chart of a cusp turned by a quarter. -/
theorem exists_neg_I_mul_cuspModel_eq {M : ℕ} (hM : Even M) (hpos : 0 < M) {v : ℂ} (hv : v ≠ 0)
    (hre : 0 ≤ v.re) :
    ∃ k, 2 * k < M ∧ ∃ w : ℂ, ‖w‖ = ‖v‖ ∧ 0 ≤ arg w ∧ arg w ≤ Real.pi / 3 ∧
      -I * cuspModel M k w = v := by
  have hpi := Real.pi_pos
  obtain ⟨m, rfl⟩ := hM
  have hm : 0 < m := by omega
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hθ := abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 hre)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  -- the angle of `v`, counted in sectors from the first one
  set t : ℝ := m * (arg v + Real.pi / 2) / Real.pi with ht
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact div_nonneg (mul_nonneg hm'.le (by linarith [hθ.1])) hpi.le
  have htm : t ≤ m := by
    rw [ht, div_le_iff₀ hpi]
    nlinarith [hθ.2]
  set k : ℕ := min ⌊t⌋₊ (m - 1) with hk
  have hk1 : k ≤ m - 1 := min_le_right _ _
  have hk2 : (k : ℝ) ≤ t := by
    have h1 : (k : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast min_le_left ⌊t⌋₊ (m - 1)
    exact h1.trans (Nat.floor_le ht0)
  have hk3 : t ≤ k + 1 := by
    rcases le_total ⌊t⌋₊ (m - 1) with h | h
    · rw [hk, min_eq_left h]
      exact (Nat.lt_floor_add_one t).le
    · rw [hk, min_eq_right h]
      have e : ((m - 1 : ℕ) : ℝ) + 1 = m := by
        have : m - 1 + 1 = m := by omega
        exact_mod_cast this
      rw [e]
      exact htm
  set τ : ℝ := t - k with hτ
  have hτ0 : 0 ≤ τ := by rw [hτ]; linarith
  have hτ1 : τ ≤ 1 := by rw [hτ]; linarith
  have harg : arg ((‖v‖ : ℂ) * exp ((Real.pi * τ / 3 : ℝ) * I)) = Real.pi * τ / 3 := by
    rw [Complex.exp_mul_I]
    refine arg_mul_cos_add_sin_mul_I hnv ⟨?_, ?_⟩
    · have : 0 ≤ Real.pi * τ / 3 := by positivity
      linarith
    · nlinarith
  refine ⟨k, by omega, (‖v‖ : ℂ) * exp ((Real.pi * τ / 3 : ℝ) * I), ?_, ?_, ?_, ?_⟩
  · rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]
  · rw [harg]
    positivity
  · rw [harg]
    nlinarith
  · unfold cuspModel
    rw [harg, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]
    have e : (2 * Real.pi * k + 6 * (Real.pi * τ / 3)) / ((m + m : ℕ) : ℝ) =
        arg v + Real.pi / 2 := by
      rw [hτ, ht]
      push_cast
      field_simp
      ring
    rw [e]
    have hq : exp (((arg v + Real.pi / 2 : ℝ) : ℂ) * I) = I * exp ((arg v : ℂ) * I) := by
      have h2 : exp (((Real.pi / 2 : ℝ) : ℂ) * I) = I := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
          Real.sin_pi_div_two]
        simp
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, h2, mul_comm]
    rw [hq]
    conv_rhs => rw [← norm_mul_exp_arg_mul_I v]
    have hI : -I * I = 1 := by rw [neg_mul, I_mul_I, neg_neg]
    calc -I * ((‖v‖ : ℂ) * (I * exp ((arg v : ℂ) * I)))
        = (-I * I) * ((‖v‖ : ℂ) * exp ((arg v : ℂ) * I)) := by ring
      _ = (‖v‖ : ℂ) * exp ((arg v : ℂ) * I) := by rw [hI, one_mul]

/-! ### Smoothness -/

/-- Multiplication by a non-zero complex number followed by a translation, read in the Euclidean
plane, is an affine map with linear part of positive determinant. -/
theorem isPosAffine_repr_add_mul (a : ℂ) {r : ℂ} (hr : r ≠ 0) :
    IsPosAffine fun v => Complex.orthonormalBasisOneI.repr
      (a + r * Complex.orthonormalBasisOneI.repr.symm v) := by
  refine ⟨!![r.re, -r.im; r.im, r.re], Complex.orthonormalBasisOneI.repr a, ?_, fun u => ?_⟩
  · rw [Matrix.det_fin_two_of]
    have := normSq_pos.2 hr
    rw [normSq_apply] at this
    linarith
  · ext i
    fin_cases i
    · simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
      ring
    · simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
      ring

end Surface
