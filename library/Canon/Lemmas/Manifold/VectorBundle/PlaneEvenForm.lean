/-
The area form of the plane as an even element of the exterior algebra, and the curvature matrices
of the connections `d + γ x dy` on the trivial line bundle over the plane.
-/
import Canon.Lemmas.Manifold.VectorBundle.EvenTwoForm
import Canon.Lemmas.Manifold.VectorBundle.CurvatureTensor

/-!
# The area form of the plane in the exterior algebra

The complex-valued one-forms `dx`, `dy` on the plane have the product `dx dy` in the exterior
algebra of the complex-valued one-forms (`Bundle.Trivial.planeArea`), which is not zero.  The
connection `d + γ x dy` on the trivial line bundle over the plane has the curvature
`γ dx ∧ dy`, whose matrix in every basis of the fibre `ℂ` has the entry `γ dx dy`.  The trivial
connection on a product bundle has the curvature tensor zero.
-/

open Bundle
open scoped Manifold ContDiff IsMulCommutative

noncomputable section

namespace Bundle.Trivial

/-- The complex-valued one-form `dx` on the plane. -/
def planeDx : (ℝ × ℝ) →ₗ[ℝ] ℂ := Complex.ofRealCLM.toLinearMap ∘ₗ LinearMap.fst ℝ ℝ ℝ

/-- The complex-valued one-form `dy` on the plane. -/
def planeDy : (ℝ × ℝ) →ₗ[ℝ] ℂ := Complex.ofRealCLM.toLinearMap ∘ₗ LinearMap.snd ℝ ℝ ℝ

/-- The product `dx dy` of the one-forms `dx` and `dy` on the plane, an even element of the
exterior algebra of the complex-valued one-forms. -/
def planeArea : CliffordAlgebra.even (0 : QuadraticForm ℂ ((ℝ × ℝ) →ₗ[ℝ] ℂ)) :=
  (CliffordAlgebra.even.ι 0).bilin planeDx planeDy

/-- The product `dx dy` is not zero: the alternating form `(φ, ψ) ↦ φ (∂_x) ψ (∂_y) -
φ (∂_y) ψ (∂_x)` takes the value one on `(dx, dy)`. -/
theorem planeArea_coe_ne_zero : (planeArea : ExteriorAlgebra ℂ ((ℝ × ℝ) →ₗ[ℝ] ℂ)) ≠ 0 := by
  let L : ((ℝ × ℝ) →ₗ[ℝ] ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
    LinearMap.pi ![LinearMap.applyₗ' ℂ ((1, 0) : ℝ × ℝ), LinearMap.applyₗ' ℂ ((0, 1) : ℝ × ℝ)]
  refine ExteriorAlgebra.ι_mul_ι_ne_zero
    ((Matrix.detRowAlternating (n := Fin 2) (R := ℂ)).compLinearMap L) ?_
  have h : (Matrix.detRowAlternating (n := Fin 2) (R := ℂ)).compLinearMap L ![planeDx, planeDy] =
      1 := by
    change Matrix.det (Matrix.of fun i => L (![planeDx, planeDy] i)) = 1
    rw [Matrix.det_fin_two]
    simp [L, planeDx, planeDy]
  rw [h]
  exact one_ne_zero

/-- The square of `dx dy` is zero. -/
theorem planeArea_mul_self : planeArea * planeArea = 0 := by
  apply Subtype.ext
  have h1 := ExteriorAlgebra.commute_ι_mul_ι (R := ℂ) planeDx planeDy (ExteriorAlgebra.ι ℂ planeDx)
  change ExteriorAlgebra.ι ℂ planeDx * ExteriorAlgebra.ι ℂ planeDy *
    (ExteriorAlgebra.ι ℂ planeDx * ExteriorAlgebra.ι ℂ planeDy) = 0
  rw [← mul_assoc, h1.eq, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, zero_mul]

variable {κ : Type*} [Fintype κ]

/-- The two-form `c dx ∧ dy` on the plane stands for the element `c dx dy`, in every basis. -/
theorem evenOfTwoForm_planeArea (e : Module.Basis κ ℝ (ℝ × ℝ)) (c : ℂ) :
    e.evenOfTwoForm (fun v w => c * ((v.1 * w.2 - v.2 * w.1 : ℝ) : ℂ)) = c • planeArea := by
  have h : (fun v w : ℝ × ℝ => c * ((v.1 * w.2 - v.2 * w.1 : ℝ) : ℂ)) =
      fun v w => c * (planeDx v * planeDy w - planeDx w * planeDy v) := by
    funext v w
    simp only [planeDx, planeDy, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      ContinuousLinearMap.coe_coe, Complex.ofRealCLM_apply]
    push_cast
    ring
  rw [h, e.evenOfTwoForm_mul_wedge]
  rfl

/-- The coefficients of the two-form `c dx ∧ dy` with values in the endomorphisms of a complex
normed space `F`, in a basis `s` of `F`: the coefficient of `c (s_i)` along `s_j` times
`v₁ w₂ - v₂ w₁`, on the vectors `v`, `w`. -/
theorem repr_planeCurvature_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {ι : Type*} (s : Module.Basis ι ℂ F) (c : F →L[ℂ] F) (p v w : ℝ × ℝ) (i j : ι) :
    s.repr (planeCurvature 0 0 c p ![v, w] (s i)) j =
      s.repr (c (s i)) j * ((v.1 * w.2 - v.2 * w.1 : ℝ) : ℂ) := by
  have h1 : planeCurvature 0 0 c p ![v, w] (s i) =
      ((v.1 * w.2 - v.2 * w.1 : ℝ) : ℂ) • c (s i) := by
    rw [planeCurvature_apply, Complex.coe_smul]
    simp only [zero_apply, map_zero, smul_zero, add_zero, sub_zero]
  rw [h1, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

/-- **The curvature matrix of `d + x c dy`.**  For the two-form `c dx ∧ dy` with values in the
endomorphisms of `F`, the entries of the matrix in a basis `s` of `F` are the multiples of
`dx dy` by the entries of the matrix of `c`, in every basis of the plane. -/
theorem evenOfTwoForm_planeCurvature_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {ι : Type*} (e : Module.Basis κ ℝ (ℝ × ℝ)) (s : Module.Basis ι ℂ F) (c : F →L[ℂ] F)
    (p : ℝ × ℝ) (i j : ι) :
    e.evenOfTwoForm (fun v w => s.repr (planeCurvature 0 0 c p ![v, w] (s i)) j) =
      s.repr (c (s i)) j • planeArea := by
  simp only [repr_planeCurvature_apply]
  exact evenOfTwoForm_planeArea e _

/-- The coefficient of the two-form `γ dx ∧ dy` with values in the endomorphisms of the fibre
`ℂ`, in a basis `s` of the fibre: `γ (v₁ w₂ - v₂ w₁)` on the vectors `v`, `w`. -/
theorem repr_planeCurvature (s : Module.Basis Unit ℂ ℂ) (γ : ℂ) (p v w : ℝ × ℝ) (i j : Unit) :
    s.repr (planeCurvature 0 0 (γ • ContinuousLinearMap.id ℂ ℂ) p ![v, w] (s i)) j =
      γ * ((v.1 * w.2 - v.2 * w.1 : ℝ) : ℂ) := by
  have h1 : planeCurvature 0 0 (γ • ContinuousLinearMap.id ℂ ℂ) p ![v, w] (s i) =
      (γ * ((v.1 * w.2 - v.2 * w.1 : ℝ) : ℂ)) • s i := by
    rw [planeCurvature_apply]
    simp only [zero_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      Complex.real_smul]
    ring
  rw [h1, LinearEquiv.map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- **The curvature matrix of `d + γ x dy`.**  For the two-form `γ dx ∧ dy` with values in the
endomorphisms of the fibre `ℂ`, the entry of the matrix in a basis `s` of the fibre is the
element `γ dx dy`, in every basis of the plane. -/
theorem evenOfTwoForm_planeCurvature (e : Module.Basis κ ℝ (ℝ × ℝ)) (s : Module.Basis Unit ℂ ℂ)
    (γ : ℂ) (p : ℝ × ℝ) (i j : Unit) :
    e.evenOfTwoForm (fun v w =>
      s.repr (planeCurvature 0 0 (γ • ContinuousLinearMap.id ℂ ℂ) p ![v, w] (s i)) j) =
        γ • planeArea := by
  simp only [repr_planeCurvature]
  exact evenOfTwoForm_planeArea e γ

/-- With the two vectors exchanged, the two-form `γ dx ∧ dy` gives the element `-γ dx dy`. -/
theorem evenOfTwoForm_planeCurvature_swap (e : Module.Basis κ ℝ (ℝ × ℝ))
    (s : Module.Basis Unit ℂ ℂ) (γ : ℂ) (p : ℝ × ℝ) (i j : Unit) :
    e.evenOfTwoForm (fun v w =>
      s.repr (planeCurvature 0 0 (γ • ContinuousLinearMap.id ℂ ℂ) p ![w, v] (s i)) j) =
        (-γ) • planeArea := by
  have h : (fun v w : ℝ × ℝ =>
      s.repr (planeCurvature 0 0 (γ • ContinuousLinearMap.id ℂ ℂ) p ![w, v] (s i)) j) =
      fun v w => (-γ) * ((v.1 * w.2 - v.2 * w.1 : ℝ) : ℂ) := by
    funext v w
    rw [repr_planeCurvature]
    push_cast
    ring
  rw [h, evenOfTwoForm_planeArea]

end Bundle.Trivial

namespace ComplexVectorBundle.Connection

open Bundle.Trivial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The trivial connection `d` on a product bundle has the curvature tensor zero. -/
theorem isCurvatureTensor_productConnection_zero :
    (productConnection (fun _ : E => (0 : E →L[ℝ] F →L[ℝ] F)) (fun _ _ _ _ => by simp)
      contDiff_const).IsCurvatureTensor 0 := by
  rw [isCurvatureTensor_productConnection_iff]
  intro x v w z
  simp

end ComplexVectorBundle.Connection
