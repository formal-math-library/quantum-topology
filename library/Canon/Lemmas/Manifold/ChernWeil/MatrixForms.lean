/-
The connection forms of a real vector bundle as forms with values in the complex matrices.
-/
import Canon.Lemmas.Manifold.ChernWeil.FrameForms
import Canon.Lemmas.Manifold.ChernWeil.OneFormChart
import Canon.Lemmas.Manifold.SphereTangent
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Trace

/-!
# Connection forms as matrices

The forms of a connection in the frames of a real vector bundle, as one-forms with values in the
complex matrices, and their curvature.

## Main definitions

* `ChernWeil.complexMatrix`: the complex matrix of an endomorphism of `ℝ^n`.
* `ChernWeil.FrameForms.matrixForm`: the forms.

## Main results

* `ChernWeil.FrameForms.curvature_matrixForm`: the curvature.
-/

open Bundle Module Set
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernWeil

/-- The complex matrix of an endomorphism of `ℝ^n`. -/
def complexMatrix (n : ℕ) : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →ₐ[ℝ]
    Matrix (Fin n) (Fin n) ℂ :=
  Complex.ofRealAm.mapMatrix.comp
    ((LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).toAlgHom.comp
      (Module.End.toContinuousLinearMap (EuclideanSpace ℝ (Fin n))).symm.toAlgHom)

variable {n : ℕ}

/-- The entries of the matrix. -/
theorem complexMatrix_apply (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (a b : Fin n) : complexMatrix n L a b = (L (EuclideanSpace.single b 1) a : ℂ) := by
  simp [complexMatrix, LinearMap.toMatrixAlgEquiv_apply]
  rfl

/-- The trace of the matrix. -/
theorem trace_complexMatrix (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (complexMatrix n L).trace = (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) L : ℂ) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  simp [Matrix.trace, complexMatrix_apply, LinearMap.toMatrix_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {ι : Type*}
  {Z : VectorBundleCore ℝ M (EuclideanSpace ℝ (Fin n)) ι} (A : FrameForms I Z) {i : ι} {x : M}

/-- The map to the complex matrices is continuous. -/
def complexMatrixCLM (n : ℕ) : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
    Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap (complexMatrix n).toLinearMap

namespace FrameForms

variable (i) in
/-- The form of a connection in a frame, with values in the complex matrices. -/
def matrixForm (x : M) : TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) _ (0 : Fin 1)
    ((complexMatrixCLM n).comp (A.form i x))

/-- The form is smooth. -/
theorem contDiffWithinAt_matrixForm (hi : x ∈ Z.baseSet i) :
    ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I x (A.matrixForm i)) (range I)
      (extChartAt I x x) :=
  contDiffWithinAt_formInChart_of_chartField fun v =>
    (complexMatrixCLM n).contDiff.comp_contMDiffAt (A.contMDiffAt_form i x hi v)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
variable (i) in
/-- An endomorphism of a fibre in a frame. -/
def endInFrame (L : Z.Fiber x →L[ℝ] Z.Fiber x) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Z.coordChange (Z.indexAt x) i x).comp
    (ContinuousLinearMap.comp (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from L)
      (Z.coordChange i (Z.indexAt x) x))

variable [Z.IsContMDiff I ∞]
  {K : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (Z.Fiber x →L[ℝ] Z.Fiber x)}

/-- **The curvature in a frame.** -/
theorem curvature_matrixForm (hK : IsCurvature A.connection K) (hi : x ∈ Z.baseSet i) (u v : E) :
    Manifold.extDeriv I (A.matrixForm i) x ![(u : TangentSpace I x), v] +
        (A.matrixForm i x ![(u : TangentSpace I x)] * A.matrixForm i x ![(v : TangentSpace I x)] -
          A.matrixForm i x ![(v : TangentSpace I x)] * A.matrixForm i x ![(u : TangentSpace I x)]) =
      complexMatrix n (endInFrame i (K x ![u, v])) := by
  have hU := isOpen_extChartAt_source (I := I) x
  have hx := mem_extChartAt_source (I := I) x
  have hX (u : E) : chartField I x u x = u := (tangentCoordChange_self hx :
    tangentCoordChange I x x x u = u)
  have h1 : endInFrame i (K x ![u, v]) =
      A.frameCurvature i (chartField I x u) (chartField I x v) x := by
    refine ContinuousLinearMap.ext fun w => ?_
    have h := A.coordinate_of_isCurvature hK hU hx hi (contMDiffOn_chartField x u)
      (contMDiffOn_chartField x v) (Z.coordChange i (Z.indexAt x) x w)
    have hw : Z.coordChange (Z.indexAt x) i x (Z.coordChange i (Z.indexAt x) x w) = w :=
      (Z.coordChange_comp i _ i x ⟨⟨hi, Z.mem_baseSet_at x⟩, hi⟩ w).trans
        (Z.coordChange_self i x hi w)
    rw [hw, hX, hX] at h
    exact h
  have h2 (u v : E) : mvfderiv I (fun y => A.matrixForm i y ![chartField I x v y]) x u =
      complexMatrix n (mvfderiv I (fun y => A.form i y (chartField I x v y)) x u) :=
    congrArg (fun T => T u) (Manifold.mvfderiv_clm_comp (complexMatrixCLM n)
      ((A.contMDiffAt_form i x hi v).mdifferentiableAt (by simp)))
  rw [h1, extDeriv_apply_chartField ((A.contDiffWithinAt_matrixForm hi).differentiableWithinAt
    (by simp)), h2, h2, frameCurvature, mlieBracket_chartField hx, hX, hX]
  simp only [map_sub, map_add, map_mul, map_zero, sub_zero]
  rfl

end FrameForms

end ChernWeil

end
