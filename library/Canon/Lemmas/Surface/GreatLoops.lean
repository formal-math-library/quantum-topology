/-
The great circles through the north pole of the sphere.
-/
import Canon.Lemmas.Surface.GreatCircle

/-!
# Great circles through the north pole

A great circle leaves the north pole in the direction `u`, meets all the other ones at the south
pole and comes back.  In the disc about the north pole it consists of the radii in the directions
`u` and `-u`.

## Main definitions and results

* `Surface.EmbeddedSphereGraphExamples.greatLoop u`: the great circle, run from the north pole;
* `Surface.EmbeddedSphereGraphExamples.exists_radius_greatLoop`,
  `Surface.EmbeddedSphereGraphExamples.eq_mul_of_northChart_eq_greatLoop`: its radii.
-/

noncomputable section

open Set Metric Real

namespace Surface.EmbeddedSphereGraphExamples

theorem re_sq_add_im_sq (u : Circle) : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
  have h := Complex.normSq_apply (u : ℂ)
  rw [Circle.normSq_coe] at h
  linarith

/-- The great circle that leaves the north pole in the direction `u`. -/
def greatLoop (u : Circle) (t : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  point ((u : ℂ).re * sin (2 * π * t)) ((u : ℂ).im * sin (2 * π * t)) (cos (2 * π * t)) (by
    linear_combination sin (2 * π * t) ^ 2 * re_sq_add_im_sq u + sin_sq_add_cos_sq (2 * π * t))

variable (u : Circle)

theorem greatLoop_val (t : ℝ) : (greatLoop u t : EuclideanSpace ℝ (Fin 3)) =
    vec ((u : ℂ).re * sin (2 * π * t)) ((u : ℂ).im * sin (2 * π * t)) (cos (2 * π * t)) := rfl

theorem continuous_greatLoop : Continuous (greatLoop u) := by
  refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
  simp only [Function.comp_def, greatLoop_val, vec]
  fun_prop

theorem contDiff_greatLoop :
    ContDiff ℝ 1 fun t => (greatLoop u t : EuclideanSpace ℝ (Fin 3)) := by
  simp only [greatLoop_val]
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp only [vec] <;> dsimp <;> fun_prop

theorem deriv_greatLoop_ne_zero (t : ℝ) :
    deriv (fun t => (greatLoop u t : EuclideanSpace ℝ (Fin 3))) t ≠ 0 := by
  intro h
  simp only [greatLoop_val] at h
  have hl : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have hd : HasDerivAt (fun t => vec ((u : ℂ).re * sin (2 * π * t)) ((u : ℂ).im * sin (2 * π * t))
      (cos (2 * π * t))) (vec ((u : ℂ).re * (cos (2 * π * t) * (2 * π)))
        ((u : ℂ).im * (cos (2 * π * t) * (2 * π))) (-sin (2 * π * t) * (2 * π))) t := by
    refine ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap
      ).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.2 fun i => ?_)
    fin_cases i <;> dsimp
    · exact ((Real.hasDerivAt_sin _).comp t hl).const_mul _
    · exact ((Real.hasDerivAt_sin _).comp t hl).const_mul _
    · exact (Real.hasDerivAt_cos _).comp t hl
  rw [hd.deriv] at h
  have h0 := congrArg (fun v => ‖v‖ ^ 2) h
  simp only [norm_vec_sq, norm_zero] at h0
  have h1 : (2 * π) ^ 2 = 0 := by
    linear_combination h0 - cos (2 * π * t) ^ 2 * (2 * π) ^ 2 * re_sq_add_im_sq u -
      (2 * π) ^ 2 * sin_sq_add_cos_sq (2 * π * t)
  exact two_pi_pos.ne' (pow_eq_zero_iff two_ne_zero |>.1 h1)

theorem greatLoop_zero : greatLoop u 0 = northChart 0 := by
  apply Subtype.ext
  rw [greatLoop_val, northChart_apply_zero]
  simp [north, point]

theorem greatLoop_neg (t : ℝ) : greatLoop (-u) t = greatLoop u (1 - t) := by
  apply Subtype.ext
  rw [greatLoop_val, greatLoop_val, show 2 * π * (1 - t) = 2 * π - 2 * π * t by ring,
    sin_two_pi_sub, cos_two_pi_sub]
  simp

theorem eq_of_greatLoop_eq {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : greatLoop u s = greatLoop u t) : s = t := by
  have hv := congrArg Subtype.val h
  simp only [greatLoop_val] at hv
  have h0 : (u : ℂ).re * sin (2 * π * s) = (u : ℂ).re * sin (2 * π * t) := by
    simpa [vec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hv
  have h1 : (u : ℂ).im * sin (2 * π * s) = (u : ℂ).im * sin (2 * π * t) := by
    simpa [vec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hv
  have h2 : cos (2 * π * s) = cos (2 * π * t) := by
    simpa [vec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hv
  refine eq_of_sin_cos_eq hs ht ?_ h2
  linear_combination (u : ℂ).re * h0 + (u : ℂ).im * h1 -
    (sin (2 * π * s) - sin (2 * π * t)) * re_sq_add_im_sq u

theorem norm_mul_coe {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ) * (u : ℂ)‖ = r := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

theorem northChart_mul {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (northChart ((r : ℂ) * (u : ℂ)) : EuclideanSpace ℝ (Fin 3)) =
      vec ((u : ℂ).re * (r / 2)) ((u : ℂ).im * (r / 2)) √(1 - (r / 2) ^ 2) := by
  rw [northChart_val (by rw [mem_ball_zero_iff, norm_mul_coe u hr.1.le]; exact hr.2), height,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, show 1 - (r * (u : ℂ).re / 2) ^ 2 -
      (r * (u : ℂ).im / 2) ^ 2 = 1 - (r / 2) ^ 2 by
        linear_combination (-(r / 2) ^ 2) * re_sq_add_im_sq u]
  congr 1 <;> ring

/-- An initial piece of a great circle is a radius. -/
theorem exists_radius_greatLoop : ∃ s ∈ Ioc (0 : ℝ) 1, greatLoop u '' Ioo 0 s =
    (fun r : ℝ => northChart ((r : ℂ) * (u : ℂ))) '' Ioo 0 1 := by
  refine ⟨1 / 12, ⟨by norm_num, by norm_num⟩, ?_⟩
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hb : 0 < 2 * π * t ∧ 2 * π * t < π / 6 :=
      ⟨mul_pos two_pi_pos ht.1, by nlinarith [ht.2, pi_pos]⟩
    have hsin : sin (2 * π * t) < 1 / 2 := by
      rw [← sin_pi_div_six]
      exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith [pi_pos]) hb.2
    have hpos : 0 < sin (2 * π * t) := sin_pos_of_pos_of_lt_pi hb.1 (by linarith [pi_pos])
    have hr : 2 * sin (2 * π * t) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine ⟨_, hr, Subtype.ext ?_⟩
    show (northChart _ : EuclideanSpace ℝ (Fin 3)) = _
    rw [northChart_mul u hr, greatLoop_val, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), ← cos_sq',
      sqrt_sq (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith [pi_pos]⟩)]
  · rintro ⟨r, hr, rfl⟩
    have hb1 : arcsin (r / 2) < π / 6 := by
      rw [← arcsin_sin (by linarith [pi_pos] : -(π / 2) ≤ π / 6) (by linarith [pi_pos]),
        sin_pi_div_six]
      exact arcsin_lt_arcsin (by linarith [hr.1]) (by linarith [hr.2]) (by norm_num)
    have hb0 : 0 < arcsin (r / 2) := arcsin_pos.2 (by linarith [hr.1])
    refine ⟨arcsin (r / 2) / (2 * π), ⟨by positivity, by
      rw [div_lt_iff₀ two_pi_pos]; linarith⟩, Subtype.ext ?_⟩
    show (greatLoop u _ : EuclideanSpace ℝ (Fin 3)) = (northChart _ : EuclideanSpace ℝ (Fin 3))
    rw [northChart_mul u hr, greatLoop_val, mul_div_cancel₀ _ two_pi_pos.ne', cos_arcsin,
      sin_arcsin (by linarith [hr.1]) (by linarith [hr.2])]

/-- In the disc about the north pole a great circle consists of two radii. -/
theorem eq_mul_of_northChart_eq_greatLoop {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (h : northChart w = greatLoop u t) :
    ∃ r ∈ Ioo (0 : ℝ) 1, w = (r : ℂ) * (u : ℂ) ∨ w = (r : ℂ) * ((-u : Circle) : ℂ) := by
  have hv := congrArg Subtype.val h
  rw [northChart_val hw, greatLoop_val] at hv
  have h0 : w.re / 2 = (u : ℂ).re * sin (2 * π * t) := by
    simpa [vec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hv
  have h1 : w.im / 2 = (u : ℂ).im * sin (2 * π * t) := by
    simpa [vec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hv
  have h2 : height w = cos (2 * π * t) := by
    simpa [vec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hv
  have hw' : w = ((2 * sin (2 * π * t) : ℝ) : ℂ) * (u : ℂ) := by
    refine Complex.ext ?_ ?_
    · rw [Complex.re_ofReal_mul]; linear_combination 2 * h0
    · rw [Complex.im_ofReal_mul]; linear_combination 2 * h1
  have hn : |2 * sin (2 * π * t)| < 1 := by
    have := mem_ball_zero_iff.1 hw
    rwa [hw', norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs] at this
  rcases lt_trichotomy (sin (2 * π * t)) 0 with hs | hs | hs
  · refine ⟨-(2 * sin (2 * π * t)), ⟨by linarith, (neg_le_abs _).trans_lt hn⟩, Or.inr ?_⟩
    rw [hw']
    simp
  · exfalso
    have hc : 0 < cos (2 * π * t) := h2 ▸ Real.sqrt_pos.2 (height_arg_pos hw)
    have h3 : cos (2 * π * t) = 1 := by nlinarith [sin_sq_add_cos_sq (2 * π * t)]
    obtain ⟨k, hk⟩ := (cos_eq_one_iff _).1 h3
    have h4 : (k : ℝ) = t := mul_right_cancel₀ two_pi_pos.ne' (by linarith)
    have : (0 : ℤ) < k ∧ k < 1 :=
      ⟨by exact_mod_cast (h4 ▸ ht.1), by exact_mod_cast (h4 ▸ ht.2)⟩
    omega
  · exact ⟨2 * sin (2 * π * t), ⟨by linarith, (le_abs_self _).trans_lt hn⟩, Or.inl hw'⟩

end Surface.EmbeddedSphereGraphExamples

end
