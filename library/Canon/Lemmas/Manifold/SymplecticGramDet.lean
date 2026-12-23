import Canon.Geometry.Manifold.Symplectic.Hamiltonian
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# The Gram determinant of a symplectic form in a chart

For a symplectic form `ω` on a manifold without boundary and vectors `e₁, …, eₙ` of the model
space, the matrix `ω(∂ᵢ, ∂ⱼ)` of `ω` on the coordinate vector fields `∂ᵢ = D(φ⁻¹) eᵢ` of a chart
`φ` is the matrix of the coordinate expression of `ω` in that chart on the `eᵢ`. As the
coordinate expression is smooth at the centre of the chart, the determinant of this matrix is
continuous there. This bounds, near the centre of each chart, the density `√(det ω(∂ᵢ, ∂ⱼ))` of
the Liouville volume.

## Main results

* `SymplecticForm.apply_mfderiv_extChartAt_symm`: `ω(D(φ⁻¹) u, D(φ⁻¹) v)` is the coordinate
  expression of `ω` on `u`, `v`.
* `SymplecticForm.continuousAt_det_mfderiv_extChartAt_symm`: the determinant of the matrix
  `ω(D(φ⁻¹) eᵢ, D(φ⁻¹) eⱼ)` is continuous at the centre of the chart.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace SymplecticForm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- On a manifold without boundary, a symplectic form on the images of two vectors of the model
space under the derivative of the inverse of the chart at `x₀` is its coordinate expression in
that chart on the two vectors. -/
theorem apply_mfderiv_extChartAt_symm [I.Boundaryless] (σ : SymplecticForm I M) (x₀ : M)
    (y u v : E) :
    σ.toFun ((extChartAt I x₀).symm y) ![mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y u,
        mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y v] =
      Manifold.localTwoForm I M σ.toFun x₀ y ![u, v] := by
  unfold Manifold.localTwoForm
  rw [I.range_eq_univ, mfderivWithin_univ]
  change _ = σ.toFun _ (_ ∘ ![u, v])
  congr 1
  funext i
  fin_cases i <;> rfl

/-- On a manifold without boundary, the determinant of the matrix of a symplectic form on the
images of finitely many vectors of the model space under the derivative of the inverse of the
chart at `x₀` is continuous at the image of `x₀`. -/
theorem continuousAt_det_mfderiv_extChartAt_symm [I.Boundaryless] (σ : SymplecticForm I M)
    (x₀ : M) {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → E) :
    ContinuousAt (fun y => Matrix.det fun i j =>
      σ.toFun ((extChartAt I x₀).symm y) ![mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y (e i),
        mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y (e j)]) (extChartAt I x₀ x₀) := by
  have h0 : ContinuousAt (Manifold.localTwoForm I M σ.toFun x₀) (extChartAt I x₀ x₀) := by
    have h := (σ.contDiffWithinAt x₀).continuousWithinAt
    rwa [I.range_eq_univ, continuousWithinAt_univ] at h
  have hA : ContinuousAt (fun y => (Matrix.of fun i j =>
      Manifold.localTwoForm I M σ.toFun x₀ y ![e i, e j] : Matrix ι ι ℝ)) (extChartAt I x₀ x₀) :=
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
      (ContinuousAlternatingMap.apply ℝ E ℝ ![e i, e j]).continuous.continuousAt.comp h0
  have h1 := (Continuous.matrix_det (continuous_id (X := Matrix ι ι ℝ))).continuousAt.comp hA
  refine h1.congr (Filter.Eventually.of_forall fun y => ?_)
  simp only [Function.comp_apply, id]
  congr 1
  funext i j
  exact (σ.apply_mfderiv_extChartAt_symm x₀ y (e i) (e j)).symm

end SymplecticForm
