import Canon.Other.Proofs.Lemmas.Manifold.ChernSimons.Stokes
import Canon.Other.Proofs.Lemmas.Manifold.SuTwo.Sphere

/-!
# The Chern–Simons density of a map to the unit quaternions

For a map `q` to `SU(2)`, read as unit quaternions with scalar part `a` and imaginary part `b`,
the form `q⁻¹ dq` has the imaginary part `a db - da b + b × db`, and the density of its
Chern–Simons form is minus four times the determinant of these three vectors.

## Main statements

* `Canon.chernSimonsDensity_suTwoOfVector`
* `Canon.det_quaternionVector_radial`: the determinant for a radial map.
-/

noncomputable section

open Filter Matrix
open scoped Topology ContDiff

namespace Canon

/-- The imaginary part of `q⁻¹ x` for a unit quaternion `q` and a quaternion `x`. -/
def quaternionVector (q x : EuclideanSpace ℝ (Fin 4)) : Fin 3 → ℝ :=
  ![q 0 * x 1 - x 0 * q 1 + (q 2 * x 3 - q 3 * x 2),
    q 0 * x 2 - x 0 * q 2 + (q 3 * x 1 - q 1 * x 3),
    q 0 * x 3 - x 0 * q 3 + (q 1 * x 2 - q 2 * x 1)]

/-- For orthogonal `q` and `x`, `q⁻¹ x` is the imaginary quaternion `quaternionVector q x`. -/
theorem conjTranspose_suTwoOfVector_mul {q x : EuclideanSpace ℝ (Fin 4)}
    (h : q 0 * x 0 + q 1 * x 1 + q 2 * x 2 + q 3 * x 3 = 0) :
    (suTwoOfVector q)ᴴ * suTwoOfVector x =
      suTwoOfVector !₂[0, quaternionVector q x 0, quaternionVector q x 1,
        quaternionVector q x 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [suTwoOfVector, quaternionVector, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.ext_iff] <;>
    constructor <;> linarith [h]

/-- The trace of a product of three imaginary quaternions. -/
theorem re_trace_suTwoOfVector_mul_mul (u v w : Fin 3 → ℝ) :
    (Matrix.trace (suTwoOfVector !₂[0, u 0, u 1, u 2] * suTwoOfVector !₂[0, v 0, v 1, v 2] *
      suTwoOfVector !₂[0, w 0, w 1, w 2])).re = 2 * Matrix.det (Matrix.of ![u, v, w]) := by
  simp [suTwoOfVector, Matrix.trace_fin_two, Matrix.det_fin_three]
  ring

/-- **The density of a map to the unit quaternions.** -/
theorem chernSimonsDensity_suTwoOfVector {q : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 4)}
    {t : Fin 3 → ℝ} (hq : ContDiffAt ℝ 2 q t)
    (h1 : ∀ᶠ z in 𝓝 t, q z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    chernSimonsDensity (pureGauge fun z ↦ suTwoOfVector (q z)) t =
      -4 * Matrix.det (Matrix.of fun k ↦
        quaternionVector (q t) (fderiv ℝ q t (coordinateVector k))) := by
  have hcomp : ∀ i, ContDiffAt ℝ 2 (fun z ↦ q z i) t := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp t hq
  have hd : HasFDerivAt q (fderiv ℝ q t) t := (hq.differentiableAt (by simp)).hasFDerivAt
  have hsm : ∀ i j, ContDiffAt ℝ 2 (fun z ↦ suTwoOfVector (q z) i j) t := fun i j ↦ by
    have h : ∀ l, ContDiffAt ℝ 2 (fun z ↦ (q z l : ℂ)) t := fun l ↦
      Complex.ofRealCLM.contDiff.contDiffAt.comp t (hcomp l)
    fin_cases i <;> fin_cases j <;> simp [suTwoOfVector] <;> fun_prop
  have hu : ∀ᶠ z in 𝓝 t, (suTwoOfVector (q z))ᴴ * suTwoOfVector (q z) = 1 :=
    h1.mono fun z hz ↦ mem_unitaryGroup_iff'.1
      (mem_specialUnitaryGroup_iff.1 (suTwoOfVector_mem hz)).1
  -- the derivative of the norm is zero
  have horth : ∀ v, q t 0 * fderiv ℝ q t v 0 + q t 1 * fderiv ℝ q t v 1 +
      q t 2 * fderiv ℝ q t v 2 + q t 3 * fderiv ℝ q t v 3 = 0 := fun v ↦ by
    have h := hd.norm_sq
    have h0 : HasFDerivAt (fun z ↦ ‖q z‖ ^ 2) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) t :=
      (hasFDerivAt_const (1 : ℝ) t).congr_of_eventuallyEq (h1.mono fun z hz ↦ by
        simp [mem_sphere_zero_iff_norm.1 hz])
    have e := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ ↦ L v) (h.unique h0)
    simp [PiLp.inner_apply, Fin.sum_univ_four] at e
    linarith
  have hderiv : ∀ v, matrixDeriv (fun z ↦ suTwoOfVector (q z)) t v =
      suTwoOfVector (fderiv ℝ q t v) := fun v ↦ by
    have h : ∀ l, HasFDerivAt (fun z ↦ (q z l : ℂ))
        (Complex.ofRealCLM.comp ((EuclideanSpace.proj (𝕜 := ℝ) l).comp (fderiv ℝ q t))) t :=
      fun l ↦ Complex.ofRealCLM.hasFDerivAt.comp t
        ((EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp t hd)
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [matrixDeriv, suTwoOfVector, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    · rw [((h 0).fun_add ((h 1).mul_const Complex.I)).fderiv]; simp [mul_comm]
    · rw [((h 2).fun_neg.fun_add ((h 3).mul_const Complex.I)).fderiv]; simp [mul_comm]
    · rw [((h 2).fun_add ((h 3).mul_const Complex.I)).fderiv]; simp [mul_comm]
    · rw [((h 0).fun_sub ((h 1).mul_const Complex.I)).fderiv]; simp [mul_comm]
  set u : Fin 3 → Fin 3 → ℝ := fun k ↦ quaternionVector (q t) (fderiv ℝ q t (coordinateVector k))
  have hform : ∀ k, pureGauge (fun z ↦ suTwoOfVector (q z)) t (coordinateVector k) =
      suTwoOfVector !₂[0, u k 0, u k 1, u k 2] := fun k ↦ by
    rw [pureGauge, hderiv]
    exact conjTranspose_suTwoOfVector_mul (horth _)
  rw [chernSimonsDensity_pureGauge hsm hu]
  simp only [hform, re_trace_suTwoOfVector_mul_mul]
  rw [ChernSimonsForm.alternation_apply fun a b c ↦
    2 * Matrix.det (Matrix.of ![u a, u b, u c])]
  simp [Matrix.det_fin_three, u]
  ring

/-- The determinant of the vectors of a radial map `t ↦ (a, β t)`, `a` and `β` functions of
`‖t‖ ^ 2`: here `α` and `γ` are twice their derivatives. -/
theorem det_quaternionVector_radial (a β α γ : ℝ) (t : Fin 3 → ℝ)
    (h : a ^ 2 + β ^ 2 * ∑ i, t i ^ 2 = 1) :
    Matrix.det (Matrix.of fun k ↦ quaternionVector !₂[a, β * t 0, β * t 1, β * t 2]
      !₂[α * t k, γ * t k * t 0 + β * Pi.single (M := fun _ : Fin 3 ↦ ℝ) k 1 0,
        γ * t k * t 1 + β * Pi.single (M := fun _ : Fin 3 ↦ ℝ) k 1 1,
        γ * t k * t 2 + β * Pi.single (M := fun _ : Fin 3 ↦ ℝ) k 1 2]) =
      β ^ 2 * (a * β + (a * γ - α * β) * ∑ i, t i ^ 2) := by
  rw [Fin.sum_univ_three] at h ⊢
  simp [Matrix.det_fin_three, quaternionVector]
  linear_combination (β ^ 2 * (a * β + (a * γ - α * β) * (t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2))) * h

end Canon

end
