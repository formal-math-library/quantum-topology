/-
A solid torus in a quadric of four-space.
-/
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The solid torus about the circle of a quadric

The quadric `|x|² = |y|² + 2δ²` in `ℝ² × ℝ²` contains the solid torus `|y| ≤ δ`, which is the
product of a circle and a disc.  The parametrisation is extended to a smooth map from the product
of a line and a plane to the quadric with bounded image.
-/

open scoped ContDiff

noncomputable section

namespace Published5.SolidTorus

/-- A bounded smooth map of the plane that is the identity about the unit disc. -/
def squash (w : ℂ) : ℂ := (1 - Real.smoothTransition (‖w‖ ^ 2 - 2)) • w

theorem squash_of_le {w : ℂ} (hw : ‖w‖ ^ 2 ≤ 2) : squash w = w := by
  rw [squash, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, one_smul]

theorem squash_of_norm_le_one {w : ℂ} (hw : ‖w‖ ≤ 1) : squash w = w :=
  squash_of_le (by nlinarith [norm_nonneg w])

theorem norm_squash_sq_le (w : ℂ) : ‖squash w‖ ^ 2 ≤ 3 := by
  rcases le_or_gt (‖w‖ ^ 2) 3 with h | h
  · have h0 := Real.smoothTransition.nonneg (‖w‖ ^ 2 - 2)
    have h1 := Real.smoothTransition.le_one (‖w‖ ^ 2 - 2)
    rw [squash, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h2 : (1 - Real.smoothTransition (‖w‖ ^ 2 - 2)) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg ‖w‖]
  · rw [squash, Real.smoothTransition.one_of_one_le (by linarith)]
    simp

theorem contDiff_squash : ContDiff ℝ ∞ squash :=
  (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_norm_sq ℝ).sub contDiff_const))).smul contDiff_id

/-- The point of the quadric with the angle `t` and the coordinates `δ w`. -/
def point (δ t : ℝ) (w : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  δ • !₂[√(2 + ‖w‖ ^ 2) * Real.cos t, √(2 + ‖w‖ ^ 2) * Real.sin t, w.re, w.im]

theorem norm_point_sq (δ t : ℝ) (w : ℂ) : ‖point δ t w‖ ^ 2 = δ ^ 2 * (2 + 2 * ‖w‖ ^ 2) := by
  have h : √(2 + ‖w‖ ^ 2) ^ 2 = 2 + ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)
  rw [point, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  linear_combination δ ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) * h +
    δ ^ 2 * (2 + ‖w‖ ^ 2) * Real.cos_sq_add_sin_sq t - δ ^ 2 * hw

/-- The quadratic function at a point of the quadric. -/
theorem quadric_point (δ t : ℝ) (w : ℂ) :
    -point δ t w 0 ^ 2 - point δ t w 1 ^ 2 + point δ t w 2 ^ 2 + point δ t w 3 ^ 2 =
      -(2 * δ ^ 2) := by
  have h : √(2 + ‖w‖ ^ 2) ^ 2 = 2 + ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  simp only [point, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linear_combination -δ ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) * h -
    δ ^ 2 * (2 + ‖w‖ ^ 2) * Real.cos_sq_add_sin_sq t - δ ^ 2 * hw

theorem point_add_two_pi (δ t : ℝ) (w : ℂ) : point δ (t + 2 * Real.pi) w = point δ t w := by
  simp [point]

theorem contDiff_point (δ : ℝ) : ContDiff ℝ ∞ fun p : ℝ × ℂ => point δ p.1 p.2 := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℂ => √(2 + ‖p.2‖ ^ 2) :=
    (contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_snd)).sqrt fun p =>
      (add_pos_of_pos_of_nonneg two_pos (sq_nonneg ‖p.2‖)).ne'
  refine ContDiff.const_smul δ (contDiff_euclidean.2 fun i => ?_)
  fin_cases i
  · exact hs.mul (Real.contDiff_cos.comp contDiff_fst)
  · exact hs.mul (Real.contDiff_sin.comp contDiff_fst)
  · exact Complex.reCLM.contDiff.comp contDiff_snd
  · exact Complex.imCLM.contDiff.comp contDiff_snd

/-- The point determines the coordinates in the disc and the angle up to full turns. -/
theorem point_injective {δ : ℝ} (hδ : δ ≠ 0) {s t : ℝ} {w w' : ℂ}
    (h : point δ s w = point δ t w') : w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h' := smul_right_injective _ hδ h
  have hi : ∀ i, _ = _ := fun i => congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x i) h'
  have h2 : w.re = w'.re := by simpa using hi 2
  have h3 : w.im = w'.im := by simpa using hi 3
  have hw : w = w' := Complex.ext h2 h3
  subst hw
  have hs : √(2 + ‖w‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h0 : Real.cos s = Real.cos t := by simpa [hs] using hi 0
  have h1 : Real.sin s = Real.sin t := by simpa [hs] using hi 1
  refine ⟨rfl, ?_⟩
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj h0 h1)
  exact ⟨k, by rw [hk]; ring⟩

/-- The differential of the parametrisation is injective. -/
theorem fderiv_point_injective {δ : ℝ} (hδ : δ ≠ 0) (p : ℝ × ℂ) :
    Function.Injective (fderiv ℝ (fun p : ℝ × ℂ => point δ p.1 p.2) p) := by
  obtain ⟨t, w⟩ := p
  rw [injective_iff_map_eq_zero]
  rintro ⟨s, z⟩ h
  have hd := ((contDiff_point δ).differentiable (by simp) (t, w)).hasFDerivAt
  have hcoord : ∀ i, HasFDerivAt (fun p : ℝ × ℂ => point δ p.1 p.2 i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
        (fderiv ℝ (fun p : ℝ × ℂ => point δ p.1 p.2) (t, w))) (t, w) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp _ hd
  have hz : z = 0 := by
    have h2 : HasFDerivAt (fun p : ℝ × ℂ => point δ p.1 p.2 2)
        (δ • Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, w) :=
      (δ • Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt
    have h3 : HasFDerivAt (fun p : ℝ × ℂ => point δ p.1 p.2 3)
        (δ • Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, w) :=
      (δ • Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt
    have e2 := DFunLike.congr_fun (h2.unique (hcoord 2)) (s, z)
    have e3 := DFunLike.congr_fun (h3.unique (hcoord 3)) (s, z)
    simp [h, hδ] at e2 e3
    exact Complex.ext e2 e3
  subst hz
  have hline : HasDerivAt (fun r : ℝ => ((t + r * s, w) : ℝ × ℂ)) (s, 0) 0 := by
    have h1 : HasDerivAt (fun r : ℝ => t + r * s) s 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const s).const_add t
    exact h1.prodMk (hasDerivAt_const 0 w)
  have hs : √(2 + ‖w‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have key : ∀ i, HasDerivAt (fun r : ℝ => point δ (t + r * s) w i) 0 0 := fun i => by
    have h1 := (show HasFDerivAt (fun p : ℝ × ℂ => point δ p.1 p.2 i) _ (t + 0 * s, w) by
      simpa using hcoord i).comp_hasDerivAt 0 hline
    refine h1.congr_deriv ?_
    rw [ContinuousLinearMap.comp_apply, h, map_zero]
  have ha : HasDerivAt (fun r : ℝ => t + r * s) s 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const s).const_add t
  have e0 : HasDerivAt (fun r : ℝ => point δ (t + r * s) w 0)
      (δ * (√(2 + ‖w‖ ^ 2) * (-Real.sin t * s))) 0 := by
    have h1 := ((ha.cos.const_mul √(2 + ‖w‖ ^ 2)).const_mul δ)
    simpa [point] using h1
  have e1 : HasDerivAt (fun r : ℝ => point δ (t + r * s) w 1)
      (δ * (√(2 + ‖w‖ ^ 2) * (Real.cos t * s))) 0 := by
    have h1 := ((ha.sin.const_mul √(2 + ‖w‖ ^ 2)).const_mul δ)
    simpa [point] using h1
  have f0 : Real.sin t * s = 0 := by simpa [hδ, hs] using e0.unique (key 0)
  have f1 : Real.cos t * s = 0 := by simpa [hδ, hs] using e1.unique (key 1)
  have : s = 0 := by
    linear_combination Real.sin t * f0 + Real.cos t * f1 - s * Real.sin_sq_add_cos_sq t
  rw [this, Prod.mk_zero_zero]

end Published5.SolidTorus
