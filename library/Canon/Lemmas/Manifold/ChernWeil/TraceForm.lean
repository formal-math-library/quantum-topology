/-
The Chern-Weil form of `-tr X² / 8π²`, written out.
-/
import Canon.Lemmas.Manifold.ChernWeil.RealClass
import Canon.Lemmas.Manifold.ChernWeil.TraceSquare
import Canon.Lemmas.Manifold.VectorBundle.SmoothExtension
import Mathlib.LinearAlgebra.Trace

/-!
# The first Pontryagin form written out

The polynomial `-tr X² / 8π²` has at a connection with the curvature `K` the four-form
`-(1/4π²) (tr K₀₁K₂₃ - tr K₀₂K₁₃ + tr K₀₃K₁₂)`, where `K_lm` is the value of `K` at two of the four
vectors.

## Main results

* `CovariantDerivative.IsRealChernWeilForm.trace_apply`: the values of the form.
* `CovariantDerivative.exists_isRealChernWeilForm_trace`: a form with these values is a Chern-Weil
  form.
-/

open Bundle Module MvPolynomial
open scoped Manifold ContDiff IsMulCommutative

set_option maxSynthPendingDepth 3

noncomputable section

namespace CovariantDerivative

/-- The trace of the square is an invariant polynomial. -/
theorem isInvariantPolynomial_traceSquare {ι : Type*} [Fintype ι] (c : ℝ) :
    Matrix.IsInvariantPolynomial
      (C c * ∑ i, ∑ j, X (i, j) * X (j, i) : MvPolynomial (ι × ι) ℝ) := by
  intro Y Z
  have h (A : Matrix ι ι ℝ) : eval (fun ij => A ij.1 ij.2)
      (C c * ∑ i, ∑ j, X (i, j) * X (j, i) : MvPolynomial (ι × ι) ℝ) = c * (A * A).trace := by
    simp [Matrix.trace, Matrix.mul_apply]
  rw [h, h, ← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc, ← mul_assoc]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {ι : Type*} [Fintype ι] {cov : CovariantDerivative I F V}
  {K : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (V x →L[ℝ] V x)}

/-- **The first Pontryagin form**: the values of the Chern-Weil form of `-tr X² / 8π²`. -/
theorem IsRealChernWeilForm.trace_apply
    {η : (q : ℕ) → (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (h : cov.IsRealChernWeilForm
      (C (-(1 / (8 * Real.pi ^ 2))) * ∑ i, ∑ j, X (i, j) * X (j, i) : MvPolynomial (ι × ι) ℝ) η)
    (hK : ChernWeil.IsCurvature cov K) (x : M) (v : Fin 4 → TangentSpace I x) :
    η 4 x v = -(1 / (4 * Real.pi ^ 2)) *
      (LinearMap.trace ℝ (V x) (K x ![v 0, v 1] * K x ![v 2, v 3] : V x →L[ℝ] V x) -
        LinearMap.trace ℝ (V x) (K x ![v 0, v 2] * K x ![v 1, v 3] : V x →L[ℝ] V x) +
          LinearMap.trace ℝ (V x) (K x ![v 0, v 3] * K x ![v 1, v 2] : V x →L[ℝ] V x)) := by
  classical
  have h0 := h
  obtain ⟨hc, -, hs, -⟩ := h0
  let s (x : M) : Basis ι ℝ (V x) := (hs x).some
  let e (x : M) : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := finBasis ℝ E
  have h1 (A B : V x →L[ℝ] V x) : LinearMap.trace ℝ (V x) (A * B : V x →L[ℝ] V x) =
      ∑ i, ∑ j, (s x).repr (A (s x i)) j * (s x).repr (B (s x j)) i := by
    rw [Finset.sum_comm, LinearMap.trace_eq_matrix_trace ℝ (s x),
      ContinuousLinearMap.toLinearMap_mul, LinearMap.toMatrix_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, LinearMap.toMatrix_apply]
    rfl
  have h2 : ChernWeil.chernWeilValue (C (-(1 / (8 * Real.pi ^ 2))) *
      ∑ i, ∑ j, X (i, j) * X (j, i)) (e x) (s x) (K x) v = -(1 / (8 * Real.pi ^ 2)) *
        ChernWeil.chernWeilValue (∑ i, ∑ j, X (i, j) * X (j, i)) (e x) (s x) (K x) v := by
    rw [ChernWeil.chernWeilValue, ChernWeil.polynomialValue, map_mul, aeval_C,
      ← Algebra.smul_def, Subalgebra.coe_smul, map_smul]
    rfl
  rw [((((isRealCurvatureTensor_iff_isCurvature hc).2 hK).isRealChernWeilForm_iff_apply hc e s).1
    h).2, h2, ChernWeil.chernWeilValue_traceSquare, h1, h1, h1]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

variable [I.Boundaryless] [FiniteDimensional ℝ F]

/-- The curvature of a connection is determined by the smooth fields and sections. -/
theorem isCurvature_of_forall (hc : ContMDiffCovariantDerivative cov ∞)
    (hK : ∀ (X Y : (x : M) → TangentSpace I x) (s : (x : M) → V x), CMDiff ∞ (T% X) →
      CMDiff ∞ (T% Y) → CMDiff ∞ (T% s) → ∀ x, K x ![X x, Y x] (s x) =
        cov (fun y => cov s y (Y y)) x (X x) - cov (fun y => cov s y (X y)) x (Y x) -
          cov s x (VectorField.mlieBracket I X Y x)) : ChernWeil.IsCurvature cov K := by
  obtain ⟨K', hK'⟩ := ChernWeil.exists_isCurvature (hasLeibniz cov) hc
  suffices h : K = K' from h ▸ hK'
  funext x
  refine ContinuousAlternatingMap.ext fun v => ContinuousLinearMap.ext fun z => ?_
  obtain ⟨X, hX, h0⟩ := exists_contMDiff_vectorField_eq I (v 0)
  obtain ⟨Y, hY, h1⟩ := exists_contMDiff_vectorField_eq I (v 1)
  obtain ⟨s, hs, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I F z
  have hv : v = ![X x, Y x] := by
    ext i
    fin_cases i <;> simp [h0, h1]
  rw [hv, hK X Y s hX hY hs x]
  exact (hK' ⊤ X Y s hX.contMDiffOn hY.contMDiffOn hs.contMDiffOn x trivial).symm

/-- **A four-form with these values is a Chern-Weil form.** -/
theorem exists_isRealChernWeilForm_trace (hc : ContMDiffCovariantDerivative cov ∞)
    (hK : ∀ (X Y : (x : M) → TangentSpace I x) (s : (x : M) → V x), CMDiff ∞ (T% X) →
      CMDiff ∞ (T% Y) → CMDiff ∞ (T% s) → ∀ x, K x ![X x, Y x] (s x) =
        cov (fun y => cov s y (Y y)) x (X x) - cov (fun y => cov s y (X y)) x (Y x) -
          cov s x (VectorField.mlieBracket I X Y x)) (s : ∀ x, Basis ι ℝ (V x))
    {p : (x : M) → TangentSpace I x [⋀^Fin 4]→L[ℝ] ℝ}
    (hp : ∀ x v, p x v = -(1 / (4 * Real.pi ^ 2)) *
      (LinearMap.trace ℝ (V x) (K x ![v 0, v 1] ∘L K x ![v 2, v 3]) -
        LinearMap.trace ℝ (V x) (K x ![v 0, v 2] ∘L K x ![v 1, v 3]) +
          LinearMap.trace ℝ (V x) (K x ![v 0, v 3] ∘L K x ![v 1, v 2]))) :
    ∃ η, cov.IsRealChernWeilForm (C (-(1 / (8 * Real.pi ^ 2))) * ∑ i, ∑ j, X (i, j) * X (j, i) :
      MvPolynomial (ι × ι) ℝ) η ∧ η 4 = p := by
  obtain ⟨-, η, h, -⟩ := exists_isRealChernWeilClass hc
    (isInvariantPolynomial_traceSquare (-(1 / (8 * Real.pi ^ 2)))) s
  exact ⟨fun q => (η q).1.1, h, funext fun x => ContinuousAlternatingMap.ext fun v =>
    (h.trace_apply (isCurvature_of_forall hc hK) x v).trans (hp x v).symm⟩

end CovariantDerivative
