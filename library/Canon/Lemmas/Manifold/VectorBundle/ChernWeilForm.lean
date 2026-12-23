/-
The Chern-Weil form of a connection: independence of the bases, existence and uniqueness, the
trivial connection, and the connections `d + x c dy` on the product bundles over the plane.
-/
import Canon.Geometry.Manifold.VectorBundle.ChernWeilForm
import Canon.Lemmas.Manifold.VectorBundle.PlaneEvenForm
import Mathlib.LinearAlgebra.Trace

/-!
# The Chern-Weil form of a connection

## Main results

* `ComplexVectorBundle.Connection.IsCurvatureTensor.isChernWeilForm_iff`: the Chern-Weil form,
  computed in one basis of the tangent space and one basis of the fibre at every point.
* `ComplexVectorBundle.Connection.IsCurvatureTensor.exists_isChernWeilForm`,
  `ComplexVectorBundle.Connection.IsChernWeilForm.unique`: existence and uniqueness.
* `ComplexVectorBundle.Connection.isChernWeilForm_productConnection_zero_iff`: the Chern-Weil
  forms of the trivial connection on a product bundle are the constants `P(0)`.
* `ComplexVectorBundle.Connection.isChernWeilForm_planeConnection_iff`: the Chern-Weil forms of
  the connection `d + γ x dy` on the trivial line bundle over the plane are the forms
  `P(γ dx dy)`.
* `ComplexVectorBundle.Connection.isChernWeilForm_planeConnection_basis_iff`: the Chern-Weil
  forms of the connection `d + x c dy` on a product bundle of any rank over the plane are the
  forms `P(c dx dy)`, with `c` written as a matrix in a basis of the fibre;
  `ComplexVectorBundle.Connection.isChernWeilForm_planeConnection_trace_iff`,
  `ComplexVectorBundle.Connection.isChernWeilForm_planeConnection_det_fin_two_iff`: the trace
  gives `tr(c) dx dy`, and the determinant in rank two gives zero.
-/

open Bundle Bundle.Trivial
open scoped Manifold ContDiff IsMulCommutative

noncomputable section

namespace ComplexVectorBundle.Connection

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {ι : Type*} [Fintype ι] {cov : ComplexVectorBundle.Connection I F V}
  {P : MvPolynomial (ι × ι) ℂ}
  {K : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (V x →L[ℂ] V x)}
  {θ θ' : (x : M) → ExteriorAlgebra ℂ (TangentSpace I x →ₗ[ℝ] ℂ)}

/-- The basis of the tangent space at a point given by a basis of the model space. -/
def tangentFinBasis (I : ModelWithCorners ℝ E H) (x : M) :
    Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
  Module.finBasis ℝ E

/-- **The Chern-Weil form in one basis at each point.**  On a Hausdorff manifold, let `K` be the
curvature tensor of the connection and `P` an invariant polynomial, and take at every point `x`
a basis `e x` of the tangent space and a basis `s x` of the fibre.  A form `θ` is the Chern-Weil
form `P(K)` exactly when `θ x = P(Ω)` at every point, with `Ω` the curvature matrix in these
bases. -/
theorem IsCurvatureTensor.isChernWeilForm_iff [T2Space M] (hK : cov.IsCurvatureTensor K)
    (hP : Matrix.IsInvariantPolynomial P) {κ : Type*} [Fintype κ]
    (e : ∀ x, Module.Basis κ ℝ (TangentSpace I x)) (s : ∀ x, Module.Basis ι ℂ (V x)) :
    cov.IsChernWeilForm P θ ↔ ∀ x, θ x = (MvPolynomial.aeval (fun ij : ι × ι =>
      (e x).evenOfTwoForm fun v w => (s x).repr (K x ![v, w] (s x ij.1)) ij.2) P :
        CliffordAlgebra.even (0 : QuadraticForm ℂ (TangentSpace I x →ₗ[ℝ] ℂ))) := by
  constructor
  · rintro ⟨-, -, K', hK', h⟩ x
    obtain rfl := hK.unique hK'
    rw [h x _ (tangentFinBasis I x) (s x)]
    exact congrArg Subtype.val
      (hP.aeval_evenOfTwoForm_alternating_eq (K x) (e x) (tangentFinBasis I x) (s x) (s x))
  · intro h
    refine ⟨hP, fun x => ⟨s x⟩, K, hK, fun x d e' s' => ?_⟩
    rw [h x]
    exact congrArg Subtype.val
      (hP.aeval_evenOfTwoForm_alternating_eq (K x) e' (e x) s' (s x))

/-- **Existence.**  A connection with a curvature tensor on a bundle whose fibres have bases
indexed by `ι` has a Chern-Weil form for every invariant polynomial. -/
theorem IsCurvatureTensor.exists_isChernWeilForm (hK : cov.IsCurvatureTensor K)
    (hP : Matrix.IsInvariantPolynomial P) (hV : ∀ x, Nonempty (Module.Basis ι ℂ (V x))) :
    ∃ θ, cov.IsChernWeilForm P θ := by
  refine ⟨fun x => ((MvPolynomial.aeval (fun ij : ι × ι =>
      (tangentFinBasis I x).evenOfTwoForm fun v w =>
        (hV x).some.repr (K x ![v, w] ((hV x).some ij.1)) ij.2) P :
      CliffordAlgebra.even (0 : QuadraticForm ℂ (TangentSpace I x →ₗ[ℝ] ℂ))) :
      ExteriorAlgebra ℂ (TangentSpace I x →ₗ[ℝ] ℂ)),
    hP, hV, K, hK, fun x d e s => ?_⟩
  exact congrArg Subtype.val
    (hP.aeval_evenOfTwoForm_alternating_eq (K x) e (tangentFinBasis I x) s (hV x).some)

/-- **Uniqueness.**  On a Hausdorff manifold a connection has at most one Chern-Weil form for a
given polynomial. -/
theorem IsChernWeilForm.unique [T2Space M] (h : cov.IsChernWeilForm P θ)
    (h' : cov.IsChernWeilForm P θ') : θ = θ' := by
  obtain ⟨-, hV, K, hK, h⟩ := h
  obtain ⟨-, -, K', hK', h'⟩ := h'
  obtain rfl := hK.unique hK'
  funext x
  obtain ⟨s⟩ := hV x
  rw [h x _ (tangentFinBasis I x) s, h' x _ (tangentFinBasis I x) s]

/-- **Flat connections.**  On a Hausdorff manifold, when the curvature tensor of the connection
is zero, the Chern-Weil form for an invariant polynomial `P` is the constant `P(0)`, and there is
none for the other polynomials. -/
theorem IsCurvatureTensor.isChernWeilForm_iff_of_zero [T2Space M]
    (hK : cov.IsCurvatureTensor 0) (s₀ : ∀ x, Module.Basis ι ℂ (V x)) :
    cov.IsChernWeilForm P θ ↔ Matrix.IsInvariantPolynomial P ∧
      ∀ x, θ x = algebraMap ℂ _ (MvPolynomial.constantCoeff P) := by
  have hval : ∀ x : M, (MvPolynomial.aeval (fun ij : ι × ι =>
      (tangentFinBasis I x).evenOfTwoForm fun v w =>
        (s₀ x).repr ((0 : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (V x →L[ℂ] V x)) x ![v, w]
          (s₀ x ij.1)) ij.2) P :
      CliffordAlgebra.even (0 : QuadraticForm ℂ (TangentSpace I x →ₗ[ℝ] ℂ))) =
      algebraMap ℂ _ (MvPolynomial.constantCoeff P) := by
    intro x
    have h0 : (fun ij : ι × ι => (tangentFinBasis I x).evenOfTwoForm fun v w =>
        (s₀ x).repr ((0 : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (V x →L[ℂ] V x)) x ![v, w]
          (s₀ x ij.1)) ij.2) = fun _ => 0 := by
      funext ij
      exact Module.Basis.evenOfTwoForm_zero_of_forall _ fun v w => by
        simp only [Pi.zero_apply, ContinuousAlternatingMap.coe_zero, zero_apply, map_zero,
          Finsupp.coe_zero]
    rw [h0, MvPolynomial.aeval_zero']
  constructor
  · intro h
    refine ⟨h.1, fun x => ?_⟩
    rw [(hK.isChernWeilForm_iff h.1 (fun x => tangentFinBasis I x) s₀).1 h x, hval x]
    rfl
  · rintro ⟨hP, h⟩
    refine (hK.isChernWeilForm_iff hP (fun x => tangentFinBasis I x) s₀).2 fun x => ?_
    rw [h x, hval x]
    rfl

end General

section Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {ι : Type*} [Fintype ι]

/-- **The trivial connection.**  On a product bundle whose fibre has a basis indexed by `ι`, the
Chern-Weil form of the trivial connection `d` for an invariant polynomial `P` is the constant
`P(0)`, and there is none for the other polynomials. -/
theorem isChernWeilForm_productConnection_zero_iff [FiniteDimensional ℝ E]
    (s₀ : Module.Basis ι ℂ F)
    (P : MvPolynomial (ι × ι) ℂ)
    (θ : (x : E) → ExteriorAlgebra ℂ (TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℂ)) :
    (productConnection (fun _ : E => (0 : E →L[ℝ] F →L[ℝ] F)) (fun _ _ _ _ => by simp)
      contDiff_const).IsChernWeilForm P θ ↔
      Matrix.IsInvariantPolynomial P ∧
        ∀ x, θ x = algebraMap ℂ _ (MvPolynomial.constantCoeff P) :=
  isCurvatureTensor_productConnection_zero.isChernWeilForm_iff_of_zero fun _ => s₀

end Product

section Plane

/-- **The connections `d + γ x dy` on the trivial line bundle over the plane.**  The curvature is
`γ dx ∧ dy`, and for every polynomial `P` in one indeterminate the Chern-Weil form is the value
`P(γ dx dy)` in the even part of the exterior algebra, at every point. -/
theorem isChernWeilForm_planeConnection_iff (γ : ℂ) (P : MvPolynomial (Unit × Unit) ℂ)
    (θ : (p : ℝ × ℝ) → ExteriorAlgebra ℂ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p →ₗ[ℝ] ℂ)) :
    (planeConnection 0 0 (γ • ContinuousLinearMap.id ℂ ℂ)).IsChernWeilForm P θ ↔
      ∀ p, θ p = ((MvPolynomial.aeval (fun _ : Unit × Unit => γ • planeArea) P :
        CliffordAlgebra.even (0 : QuadraticForm ℂ ((ℝ × ℝ) →ₗ[ℝ] ℂ))) :
          ExteriorAlgebra ℂ ((ℝ × ℝ) →ₗ[ℝ] ℂ)) := by
  have s : ∀ p : ℝ × ℝ, Module.Basis Unit ℂ (Trivial (ℝ × ℝ) ℂ p) := fun _ =>
    Module.Basis.singleton Unit ℂ
  rw [(isCurvatureTensor_planeCurvature 0 0 (γ • ContinuousLinearMap.id ℂ ℂ)).isChernWeilForm_iff
    (Matrix.isInvariantPolynomial_unit P) (fun p => tangentFinBasis 𝓘(ℝ, ℝ × ℝ) p) s]
  refine forall_congr' fun p => ?_
  have h : (fun ij : Unit × Unit => (tangentFinBasis 𝓘(ℝ, ℝ × ℝ) p).evenOfTwoForm fun v w =>
      (s p).repr (planeCurvature 0 0 (γ • ContinuousLinearMap.id ℂ ℂ) p ![v, w] (s p ij.1))
        ij.2) = fun _ => γ • planeArea := by
    funext ij
    exact evenOfTwoForm_planeCurvature (tangentFinBasis 𝓘(ℝ, ℝ × ℝ) p) (s p) γ p ij.1 ij.2
  have h' := congrArg (fun f : Unit × Unit →
      CliffordAlgebra.even (0 : QuadraticForm ℂ ((ℝ × ℝ) →ₗ[ℝ] ℂ)) =>
    ((MvPolynomial.aeval f P : CliffordAlgebra.even (0 : QuadraticForm ℂ ((ℝ × ℝ) →ₗ[ℝ] ℂ))) :
      ExteriorAlgebra ℂ ((ℝ × ℝ) →ₗ[ℝ] ℂ))) h
  exact ⟨fun hθ => hθ.trans h', fun hθ => hθ.trans h'.symm⟩

end Plane

section PlaneRank

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {ι : Type*} [Fintype ι]

/-- **The connections `d + x c dy` on the product bundles over the plane.**  The curvature is
`c dx ∧ dy`; for a basis `s₀` of the fibre and an invariant polynomial `P` the Chern-Weil form is
the value of `P` at the matrix with the entries `c_ij dx dy`, where `c (s₀ i) = ∑ j, c_ij s₀ j`,
at every point, and there is none for the other polynomials. -/
theorem isChernWeilForm_planeConnection_basis_iff (s₀ : Module.Basis ι ℂ F) (c : F →L[ℂ] F)
    (P : MvPolynomial (ι × ι) ℂ)
    (θ : (p : ℝ × ℝ) → ExteriorAlgebra ℂ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p →ₗ[ℝ] ℂ)) :
    (planeConnection 0 0 c).IsChernWeilForm P θ ↔ Matrix.IsInvariantPolynomial P ∧
      ∀ p, θ p = ((MvPolynomial.aeval
        (fun ij : ι × ι => s₀.repr (c (s₀ ij.1)) ij.2 • planeArea) P :
        CliffordAlgebra.even (0 : QuadraticForm ℂ ((ℝ × ℝ) →ₗ[ℝ] ℂ))) :
          ExteriorAlgebra ℂ ((ℝ × ℝ) →ₗ[ℝ] ℂ)) := by
  let s : ∀ p : ℝ × ℝ, Module.Basis ι ℂ (Trivial (ℝ × ℝ) F p) := fun _ => s₀
  have hfun : ∀ p : ℝ × ℝ, (fun ij : ι × ι =>
      (tangentFinBasis 𝓘(ℝ, ℝ × ℝ) p).evenOfTwoForm fun v w =>
        (s p).repr (planeCurvature 0 0 c p ![v, w] (s p ij.1)) ij.2) =
      fun ij => s₀.repr (c (s₀ ij.1)) ij.2 • planeArea := by
    intro p
    funext ij
    exact evenOfTwoForm_planeCurvature_apply (tangentFinBasis 𝓘(ℝ, ℝ × ℝ) p) s₀ c p ij.1 ij.2
  have key := fun p : ℝ × ℝ => congrArg (fun f : ι × ι →
      CliffordAlgebra.even (0 : QuadraticForm ℂ ((ℝ × ℝ) →ₗ[ℝ] ℂ)) =>
    ((MvPolynomial.aeval f P : CliffordAlgebra.even (0 : QuadraticForm ℂ ((ℝ × ℝ) →ₗ[ℝ] ℂ))) :
      ExteriorAlgebra ℂ ((ℝ × ℝ) →ₗ[ℝ] ℂ))) (hfun p)
  constructor
  · intro h
    refine ⟨h.1, fun p => ?_⟩
    exact (((isCurvatureTensor_planeCurvature 0 0 c).isChernWeilForm_iff h.1
      (fun p => tangentFinBasis 𝓘(ℝ, ℝ × ℝ) p) s).1 h p).trans (key p)
  · rintro ⟨hP, h⟩
    refine ((isCurvatureTensor_planeCurvature 0 0 c).isChernWeilForm_iff hP
      (fun p => tangentFinBasis 𝓘(ℝ, ℝ × ℝ) p) s).2 fun p => ?_
    exact (h p).trans (key p).symm

/-- The trace `∑ i, X_ii` is an invariant polynomial on the complex matrices. -/
theorem isInvariantPolynomial_sum_X_diag :
    Matrix.IsInvariantPolynomial (∑ i : ι, MvPolynomial.X (i, i) : MvPolynomial (ι × ι) ℂ) := by
  intro X Y
  simp only [map_sum, MvPolynomial.eval_X]
  exact Matrix.trace_mul_comm X Y

/-- **The trace of the curvature of `d + x c dy`.**  On the product bundle over the plane whose
fibre `F` has a finite basis, the Chern-Weil form of the connection `d + x c dy` for the trace
`∑ i, X_ii` is `tr(c) dx dy`, at every point. -/
theorem isChernWeilForm_planeConnection_trace_iff (s₀ : Module.Basis ι ℂ F) (c : F →L[ℂ] F)
    (θ : (p : ℝ × ℝ) → ExteriorAlgebra ℂ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p →ₗ[ℝ] ℂ)) :
    (planeConnection 0 0 c).IsChernWeilForm (∑ i : ι, MvPolynomial.X (i, i)) θ ↔
      ∀ p, θ p = ((LinearMap.trace ℂ F (c : F →ₗ[ℂ] F) • planeArea :
        CliffordAlgebra.even (0 : QuadraticForm ℂ ((ℝ × ℝ) →ₗ[ℝ] ℂ))) :
          ExteriorAlgebra ℂ ((ℝ × ℝ) →ₗ[ℝ] ℂ)) := by
  classical
  have h2 : (MvPolynomial.aeval (fun ij : ι × ι => s₀.repr (c (s₀ ij.1)) ij.2 • planeArea)
      (∑ i : ι, MvPolynomial.X (i, i) : MvPolynomial (ι × ι) ℂ) :
      CliffordAlgebra.even (0 : QuadraticForm ℂ ((ℝ × ℝ) →ₗ[ℝ] ℂ))) =
      LinearMap.trace ℂ F (c : F →ₗ[ℂ] F) • planeArea := by
    rw [map_sum]
    simp only [MvPolynomial.aeval_X]
    rw [← Finset.sum_smul, LinearMap.trace_eq_matrix_trace ℂ s₀, Matrix.trace]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]
  rw [isChernWeilForm_planeConnection_basis_iff s₀ c, h2]
  exact and_iff_right isInvariantPolynomial_sum_X_diag

/-- The determinant `X₀₀ X₁₁ - X₀₁ X₁₀` of the two by two complex matrices is an invariant
polynomial. -/
theorem isInvariantPolynomial_det_fin_two :
    Matrix.IsInvariantPolynomial (MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
      MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) : MvPolynomial (Fin 2 × Fin 2) ℂ) := by
  intro X Y
  simp only [map_sub, map_mul, MvPolynomial.eval_X]
  rw [← Matrix.det_fin_two, ← Matrix.det_fin_two, Matrix.det_mul_comm]

/-- **The determinant of the curvature of `d + x c dy` in rank two.**  On the product bundle over
the plane whose fibre `F` has a basis of two vectors, the Chern-Weil form of the connection
`d + x c dy` for the determinant `X₀₀ X₁₁ - X₀₁ X₁₀` is zero: it has degree four. -/
theorem isChernWeilForm_planeConnection_det_fin_two_iff (s₀ : Module.Basis (Fin 2) ℂ F)
    (c : F →L[ℂ] F)
    (θ : (p : ℝ × ℝ) → ExteriorAlgebra ℂ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p →ₗ[ℝ] ℂ)) :
    (planeConnection 0 0 c).IsChernWeilForm (MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
      MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) : MvPolynomial (Fin 2 × Fin 2) ℂ) θ ↔
        ∀ p, θ p = 0 := by
  have h2 : (MvPolynomial.aeval (fun ij : Fin 2 × Fin 2 => s₀.repr (c (s₀ ij.1)) ij.2 • planeArea)
      (MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
        MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) : MvPolynomial (Fin 2 × Fin 2) ℂ) :
      CliffordAlgebra.even (0 : QuadraticForm ℂ ((ℝ × ℝ) →ₗ[ℝ] ℂ))) = 0 := by
    simp only [map_sub, map_mul, MvPolynomial.aeval_X, smul_mul_smul_comm, planeArea_mul_self,
      smul_zero, sub_zero]
  rw [isChernWeilForm_planeConnection_basis_iff s₀ c, h2]
  exact and_iff_right isInvariantPolynomial_det_fin_two

end PlaneRank

end ComplexVectorBundle.Connection
