/-
The unit circle of the complex plane as a submanifold.
-/
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The unit circle as a submanifold

The unit circle of the complex plane is a submanifold of dimension one, and its tangent line at `z`
consists of the real multiples of `I * z`.
-/

open Metric Bundle HigherBord ComplexConjugate
open scoped ContDiff

noncomputable section

namespace Published3.Submanifold

/-- The equation `‖z‖² - 1` of the unit circle. -/
def circleEquation (z : ℂ) : Fin 1 → ℝ := fun _ => ‖z‖ ^ 2 - 1

/-- The derivative of the equation of the unit circle. -/
theorem fderiv_circleEquation_apply (z w : ℂ) :
    fderiv ℝ circleEquation z w = fun _ => 2 * inner ℝ z w := by
  have h : HasFDerivAt circleEquation
      (ContinuousLinearMap.pi fun _ : Fin 1 => 2 • innerSL ℝ z) z :=
    hasFDerivAt_pi.2 fun _ => (hasStrictFDerivAt_norm_sq z).hasFDerivAt.sub_const 1
  rw [h.fderiv]
  funext i
  simp only [ContinuousLinearMap.pi_apply, smul_apply, innerSL_apply_apply,
    nsmul_eq_mul, Nat.cast_ofNat]

/-- The unit circle is cut out by `‖z‖² - 1`. -/
theorem isLocalEquation_circle {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    IsLocalEquation (sphere (0 : ℂ) 1) z circleEquation := by
  refine ⟨contDiff_pi.2 fun _ => (contDiff_norm_sq ℝ).sub contDiff_const,
    fun y => ⟨(y 0 / 2) • z, ?_⟩, Set.univ, isOpen_univ, Set.mem_univ z, ?_⟩
  · rw [fderiv_circleEquation_apply]
    funext i
    rw [Fin.fin_one_eq_zero i, inner_smul_right, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.1 hz]
    ring
  · ext y
    simp only [Set.inter_univ, mem_sphere_zero_iff_norm, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      funext i
      simp [circleEquation, h]
    · intro h
      have h0 : ‖y‖ ^ 2 - 1 = 0 := congrFun h 0
      nlinarith [norm_nonneg y]

/-- The unit circle of the complex plane, a submanifold of dimension one. -/
def circle : {M : Set ℂ // IsSubmanifold 1 M} :=
  ⟨sphere (0 : ℂ) 1, fun _ hz =>
    ⟨1, circleEquation, by rw [Complex.finrank_real_complex], isLocalEquation_circle hz⟩⟩

/-- The tangent line of the unit circle at `z` is orthogonal to `z`. -/
theorem mem_tangentSpace_circle {z v : ℂ} (hz : z ∈ circle.1) :
    v ∈ tangentSpace circle.1 z ↔ z.re * v.re + z.im * v.im = 0 := by
  rw [circle, tangentSpace_eq_ker (isLocalEquation_circle hz) hz, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, fderiv_circleEquation_apply]
  have h0 : inner ℝ z v = z.re * v.re + z.im * v.im := by
    simp [Complex.inner, mul_comm]
  rw [h0]
  constructor
  · intro h
    have h1 : 2 * (z.re * v.re + z.im * v.im) = 0 := congrFun h 0
    linarith
  · intro h
    funext i
    simp [h]

/-- The points of the unit circle have norm one. -/
theorem re_sq_add_im_sq {z : ℂ} (hz : z ∈ circle.1) : z.re * z.re + z.im * z.im = 1 := by
  rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 hz, one_pow]

/-- The vector `I * z` turned by a real factor is tangent to the unit circle at `z`. -/
theorem mul_I_mul_mem {z : ℂ} (hz : z ∈ circle.1) (t : ℝ) :
    (t : ℂ) * (Complex.I * z) ∈ tangentSpace circle.1 z := by
  rw [mem_tangentSpace_circle hz]
  simp
  ring

/-- The linear isomorphism from the tangent line of the unit circle at `z` to the real line that
sends `t * (I * z)` to `c * t`, for a real number `c` other than zero. -/
def circleTriv {z : ℂ} (hz : z ∈ circle.1) {c : ℝ} (hc : c ≠ 0) : tangentSpace circle.1 z ≃ₗ[ℝ] ℝ where
  toFun v := c * (z.re * (v : ℂ).im - z.im * (v : ℂ).re)
  map_add' v w := by
    simp
    ring
  map_smul' t v := by
    simp
    ring
  invFun t := ⟨((t / c : ℝ) : ℂ) * (Complex.I * z), mul_I_mul_mem hz _⟩
  left_inv v := by
    have h1 := (mem_tangentSpace_circle hz).1 v.2
    have h2 := re_sq_add_im_sq hz
    refine Subtype.ext (Complex.ext ?_ ?_)
    · simp only [mul_div_cancel_left₀ _ hc]
      simp
      linear_combination (v : ℂ).re * h2 - z.re * h1
    · simp only [mul_div_cancel_left₀ _ hc]
      simp
      linear_combination (v : ℂ).im * h2 - z.im * h1
  right_inv t := by
    have h2 := re_sq_add_im_sq hz
    simp
    field_simp
    linear_combination t * h2

/-- Complex conjugation as a map from the unit circle to itself. -/
def conjCircle : C(circle.1, circle.1) where
  toFun z := ⟨conj (z : ℂ), mem_sphere_zero_iff_norm.2
    ((Complex.norm_conj _).trans (mem_sphere_zero_iff_norm.1 z.2))⟩
  continuous_toFun := (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _

/-- Complex conjugation maps the tangent line of the unit circle at `z` onto the tangent line at the
conjugate of `z`. -/
def conjTangent (z : circle.1) :
    tangentSpace circle.1 (z : ℂ) ≃ₗ[ℝ] tangentSpace circle.1 (conjCircle z : ℂ) where
  toFun v := ⟨conj (v : ℂ), (mem_tangentSpace_circle (conjCircle z).2).2 (by
    simpa [conjCircle] using (mem_tangentSpace_circle z.2).1 v.2)⟩
  map_add' v w := Subtype.ext (map_add _ _ _)
  map_smul' t v := Subtype.ext (by simp)
  invFun v := ⟨conj (v : ℂ), (mem_tangentSpace_circle z.2).2 (by
    simpa [conjCircle] using (mem_tangentSpace_circle (conjCircle z).2).1 v.2)⟩
  left_inv v := Subtype.ext (Complex.conj_conj _)
  right_inv v := Subtype.ext (Complex.conj_conj _)

end Published3.Submanifold
