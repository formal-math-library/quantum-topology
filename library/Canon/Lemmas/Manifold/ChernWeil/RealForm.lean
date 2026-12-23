/-
Chern-Weil forms of real connections are closed, and two of them differ by an exact form.
-/
import Canon.Lemmas.Manifold.ChernWeil.RealClass

/-!
# Real Chern-Weil forms

The Chern-Weil form of an invariant polynomial and a smooth connection on a real vector bundle is
smooth and closed, and the forms of two connections differ by an exact form.

## Main results

* `CovariantDerivative.IsRealChernWeilForm.isSmoothForm`,
  `CovariantDerivative.IsRealChernWeilForm.extDeriv_eq_zero`: the form is smooth and closed.
* `CovariantDerivative.IsRealChernWeilForm.sub_mem_exactForms`: the forms of two connections.
-/

open Bundle Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

namespace CovariantDerivative.IsRealChernWeilForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {ι : Type*} [Fintype ι] {cov cov' : CovariantDerivative I F V} {P : MvPolynomial (ι × ι) ℝ}
  {η η' : (q : ℕ) → (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}

omit [FiniteDimensional ℝ F] in
private theorem isSmoothForm_and_extDeriv (h : cov.IsRealChernWeilForm P η) (q : ℕ) :
    Manifold.IsSmoothForm I (η q) ∧ Manifold.extDeriv I (η q) = 0 := by
  have h' := h
  obtain ⟨hc, hP, hs, K, hK, -⟩ := h'
  let s (x : M) : Basis ι ℝ (V x) := (hs x).some
  let e (x : M) : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := finBasis ℝ E
  exact ChernWeil.isSmoothForm_and_extDeriv_eq_zero (hasLeibniz cov) hc
    ((isRealCurvatureTensor_iff_isCurvature hc).1 hK) hP fun x =>
      ⟨e x, s x, ((hK.isRealChernWeilForm_iff_apply hc e s).1 h).2 q x⟩

omit [FiniteDimensional ℝ F] in
/-- **The Chern-Weil form is smooth.** -/
theorem isSmoothForm (h : cov.IsRealChernWeilForm P η) (q : ℕ) : Manifold.IsSmoothForm I (η q) :=
  (isSmoothForm_and_extDeriv h q).1

omit [FiniteDimensional ℝ F] in
/-- **The Chern-Weil form is closed.** -/
theorem extDeriv_eq_zero (h : cov.IsRealChernWeilForm P η) (q : ℕ) :
    Manifold.extDeriv I (η q) = 0 :=
  (isSmoothForm_and_extDeriv h q).2

/-- **The Chern-Weil forms of two connections** differ by an exact form. -/
theorem sub_mem_exactForms (h : cov.IsRealChernWeilForm P η) (h' : cov'.IsRealChernWeilForm P η')
    (q : ℕ) : η' q - η q ∈ Manifold.exactForms I M q := by
  have h₀ := h
  have h₁ := h'
  obtain ⟨hc, hP, hs, K, hK, -⟩ := h₀
  obtain ⟨hc', -, -, K', hK', -⟩ := h₁
  let s (x : M) : Basis ι ℝ (V x) := (hs x).some
  let e (x : M) : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := finBasis ℝ E
  exact ChernWeil.sub_mem_exactForms hP (hasLeibniz cov) (hasLeibniz cov') hc hc'
    ((isRealCurvatureTensor_iff_isCurvature hc).1 hK)
    ((isRealCurvatureTensor_iff_isCurvature hc').1 hK') e s
    (((hK.isRealChernWeilForm_iff_apply hc e s).1 h).2 q)
    (((hK'.isRealChernWeilForm_iff_apply hc' e s).1 h').2 q) (ContinuousLinearMap.id ℝ ℝ)

end CovariantDerivative.IsRealChernWeilForm
