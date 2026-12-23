/-
A disc in the three-sphere that is bounded by the great circle.
-/
import Canon.Lemmas.Knot.SphereTubeMap
import Canon.Lemmas.Published5.Cerf.SolidTori

/-!
# The disc of the great circle

The great circle of the three-sphere bounds a hemisphere of a two-sphere.  This disc contains the
parallels of the circle on its untwisted tube.

## Main definitions

* `Published5.Cerf.Ball.greatDisc`: the disc, by stereographic projection.
-/

open Metric
open scoped ContDiff

noncomputable section

namespace Published5.Cerf.Ball

/-- The inverse of the stereographic projection of a two-sphere in the unit sphere of four-space.
The unit disc is taken to a hemisphere. -/
def greatDisc (z : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  (1 + ‖z‖ ^ 2)⁻¹ • !₂[2 * z.re, 2 * z.im, 1 - ‖z‖ ^ 2, 0]

/-- The square of the absolute value of a complex number. -/
theorem norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- The disc is smooth. -/
theorem contDiff_greatDisc : ContDiff ℝ ∞ greatDisc := by
  have h0 : ContDiff ℝ ∞ fun z : ℂ => ‖z‖ ^ 2 := contDiff_norm_sq ℝ
  have h1 : ContDiff ℝ ∞ fun z : ℂ => (1 + ‖z‖ ^ 2)⁻¹ :=
    (contDiff_const.add h0).inv fun z => by positivity
  have h2 : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
  have h3 : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
  refine h1.smul (contDiff_euclidean.2 fun i => ?_)
  fin_cases i
  · exact contDiff_const.mul h2
  · exact contDiff_const.mul h3
  · exact contDiff_const.sub h0
  · exact contDiff_const

/-- The disc lies in the unit sphere. -/
theorem norm_greatDisc (z : ℂ) : ‖greatDisc z‖ = 1 := by
  have h1 : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have h2 : ‖(!₂[2 * z.re, 2 * z.im, 1 - ‖z‖ ^ 2, 0] : EuclideanSpace ℝ (Fin 4))‖ =
      1 + ‖z‖ ^ 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) h1.le, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    simp
    linear_combination (-4 : ℝ) * norm_sq_eq z
  rw [greatDisc, norm_smul, h2, norm_inv, Real.norm_of_nonneg h1.le, inv_mul_cancel₀ h1.ne']

/-- The stereographic projection. -/
def greatDiscInv (x : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  (1 + x 2 : ℝ)⁻¹ • Complex.equivRealProdCLM.symm (x 0, x 1)

/-- The stereographic projection is a left inverse. -/
theorem greatDiscInv_greatDisc (z : ℂ) : greatDiscInv (greatDisc z) = z := by
  have h1 : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have h2 : 1 + greatDisc z 2 = 2 * (1 + ‖z‖ ^ 2)⁻¹ := by
    simp [greatDisc]
    field_simp
    ring
  unfold greatDiscInv
  rw [h2]
  refine Complex.ext ?_ ?_
  · simp [greatDisc]
    field_simp
    rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · simp [greatDisc]
    field_simp
    rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

/-- The disc is embedded. -/
theorem greatDisc_injective : Function.Injective greatDisc :=
  Function.LeftInverse.injective greatDiscInv_greatDisc

/-- The disc is immersed. -/
theorem fderiv_greatDisc_injective (z : ℂ) : Function.Injective (fderiv ℝ greatDisc z) := by
  refine fderiv_injective_of_leftInverse (contDiff_greatDisc.differentiable (by simp) z) ?_
    greatDiscInv_greatDisc
  have h1 : 1 + greatDisc z 2 ≠ 0 := by
    have h1 : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
    have h2 : 1 + greatDisc z 2 = 2 * (1 + ‖z‖ ^ 2)⁻¹ := by
      simp [greatDisc]
      field_simp
      ring
    rw [h2]
    positivity
  unfold greatDiscInv
  have hp : ∀ i : Fin 4, DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 4) => x i)
      (greatDisc z) := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).differentiableAt
  exact (((hp 2).const_add 1).inv h1).smul
    (Complex.equivRealProdCLM.symm.differentiableAt.comp _ ((hp 0).prodMk (hp 1)))

/-- The boundary of the disc is the great circle. -/
theorem greatDisc_exp (k : ℤ) (t : ℝ) :
    Knot.SphereTube.tubeFun k (t, 0) = greatDisc (Complex.exp (t * Complex.I)) := by
  have h : ‖Complex.exp (t * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  unfold greatDisc Knot.SphereTube.tubeFun
  rw [h]
  ext i
  fin_cases i
  · simp [Knot.SphereTube.rho, Complex.exp_ofReal_mul_I_re]
    ring
  · simp [Knot.SphereTube.rho, Complex.exp_ofReal_mul_I_im]
    ring
  · simp [Knot.SphereTube.twist]
  · simp [Knot.SphereTube.twist]

/-- The disc contains the parallels of the great circle on its untwisted tube. -/
theorem exists_greatDisc_eq (t : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    ∃ z ∈ closedBall (0 : ℂ) 1, greatDisc z = Knot.SphereTube.tubeFun 0 (t, u) := by
  have h0 : √(1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : 0 < √(1 + u ^ 2) := by positivity
  have h2 : u < √(1 + u ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith)
  set l := √(1 + u ^ 2) - u with hl
  have hl0 : 0 < l := sub_pos.2 h2
  have hl1 : l ≤ 1 := by
    have : √(1 + u ^ 2) ≤ 1 + u := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    linarith
  have hn : ‖(l : ℂ) * Complex.exp (t * Complex.I)‖ = l := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl0.le, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  have h3 : 1 + l ^ 2 = 2 * √(1 + u ^ 2) * l := by
    rw [hl]
    linear_combination (-1 : ℝ) * h0
  refine ⟨l * Complex.exp (t * Complex.I), mem_closedBall_zero_iff.2 (hn.trans_le hl1), ?_⟩
  unfold greatDisc Knot.SphereTube.tubeFun
  rw [hn, h3]
  have h4 : Knot.SphereTube.rho (t, (u : ℂ)) = √(1 + u ^ 2) := by
    simp [Knot.SphereTube.rho]
  rw [h4]
  ext i
  fin_cases i
  · simp [Complex.exp_ofReal_mul_I_re]
    field_simp
  · simp [Complex.exp_ofReal_mul_I_im]
    field_simp
  · simp [Knot.SphereTube.twist]
    field_simp
    rw [hl]
    linear_combination (-1 : ℝ) * h0
  · simp [Knot.SphereTube.twist]

end Published5.Cerf.Ball
