/-
The divergence theorem on an open set of a finite dimensional vector space.
-/
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Trace
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# The divergence theorem in a vector space

Let `U` be an open set of a finite dimensional real vector space with a Haar measure, `Y` a
continuously differentiable vector field on `U` and `g` a continuously differentiable function
with compact support in `U`.  Then the integral of `dg (Y) + (div Y) g` vanishes, where the
divergence of `Y` is the trace of its derivative.  This is integration by parts along the
vectors of a basis, applied to the coordinates of `Y`.

## Main result

* `Manifold.integral_fderiv_apply_add_trace_smul_eq_zero`: the divergence theorem.
-/

open MeasureTheory Set Module

noncomputable section

namespace Manifold

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The trace of an endomorphism in a basis: the sum of the diagonal coordinates. -/
theorem trace_eq_sum_coord {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ ℝ E)
    (L : E →ₗ[ℝ] E) : LinearMap.trace ℝ E L = ∑ k, b.coord k (L (b k)) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ b L, Matrix.trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Matrix.diag, LinearMap.toMatrix_apply]

/-- **The divergence theorem on an open set of a vector space**, for the product of a
continuously differentiable function with compact support in the open set and a continuously
differentiable vector field on it: the integral of `dg (Y) + (div Y) g` vanishes. -/
theorem integral_fderiv_apply_add_trace_smul_eq_zero (μ : Measure E) [μ.IsAddHaarMeasure]
    {U : Set E} (hU : IsOpen U) {g : E → V} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    (hgU : tsupport g ⊆ U) {Y : E → E} (hY : ContDiffOn ℝ 1 Y U) :
    ∫ y, (fderiv ℝ g y (Y y) + LinearMap.trace ℝ E (fderiv ℝ Y y : E →ₗ[ℝ] E) • g y) ∂μ = 0 := by
  classical
  set b := finBasis ℝ E with hb
  -- the coordinates of the field
  have hYk : ∀ k, ContDiffOn ℝ 1 (fun y => b.coord k (Y y)) U := fun k =>
    (b.coord k).toContinuousLinearMap.contDiff.comp_contDiffOn hY
  have hYd : ∀ y ∈ U, DifferentiableAt ℝ Y y := fun y hy =>
    (hY.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
  have hYkd : ∀ k, ∀ y ∈ U, DifferentiableAt ℝ (fun y => b.coord k (Y y)) y := fun k y hy =>
    ((hYk k).contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
  have hfd : ∀ k, ∀ y ∈ U, fderiv ℝ (fun y => b.coord k (Y y)) y =
      (b.coord k).toContinuousLinearMap.comp (fderiv ℝ Y y) := fun k y hy =>
    ((b.coord k).toContinuousLinearMap.hasFDerivAt.comp y (hYd y hy).hasFDerivAt).fderiv
  have hgcont : Continuous g := hg.continuous
  have hdg : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  -- the three integrability statements
  have i1 : ∀ k, Integrable (fun y => fderiv ℝ (fun y => b.coord k (Y y)) y (b k) • g y) μ := by
    intro k
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · refine ContinuousOn.continuous_of_tsupport_subset ?_ hU ?_
      · refine ContinuousOn.smul ?_ hgcont.continuousOn
        exact ((hYk k).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
      · exact (tsupport_smul_subset_right _ _).trans hgU
    · exact hgc.smul_left
  have i2 : ∀ k, Integrable (fun y => b.coord k (Y y) • fderiv ℝ g y (b k)) μ := by
    intro k
    have hsub : tsupport (fun y => fderiv ℝ g y (b k)) ⊆ tsupport g := by
      refine closure_minimal ?_ (isClosed_tsupport g)
      intro y hy
      by_contra hyg
      have h0 : fderiv ℝ g y = 0 := by
        have : g =ᶠ[nhds y] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hyg] with z hz
          exact image_eq_zero_of_notMem_tsupport hz
        rw [this.fderiv_eq]
        simp
      exact hy (by simp [h0])
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · refine ContinuousOn.continuous_of_tsupport_subset ?_ hU ?_
      · exact ((hYk k).continuousOn).smul ((hdg.clm_apply continuous_const).continuousOn)
      · exact (tsupport_smul_subset_right _ _).trans (hsub.trans hgU)
    · exact (hgc.mono' ((subset_tsupport _).trans hsub)).smul_left
  have i3 : ∀ k, Integrable (fun y => b.coord k (Y y) • g y) μ := by
    intro k
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · refine ContinuousOn.continuous_of_tsupport_subset ?_ hU ?_
      · exact ((hYk k).continuousOn).smul hgcont.continuousOn
      · exact (tsupport_smul_subset_right _ _).trans hgU
    · exact hgc.smul_left
  have key : ∀ k, ∫ y, b.coord k (Y y) • fderiv ℝ g y (b k) ∂μ =
      -∫ y, fderiv ℝ (fun y => b.coord k (Y y)) y (b k) • g y ∂μ := fun k =>
    integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (i1 k) (i2 k) (i3 k)
      (fun y hy => hYkd k y (hgU hy))
      (fun y _ => (hg.differentiable one_ne_zero) y)
  have e1 : ∀ y, fderiv ℝ g y (Y y) = ∑ k, b.coord k (Y y) • fderiv ℝ g y (b k) := by
    intro y
    calc fderiv ℝ g y (Y y) = fderiv ℝ g y (∑ k, b.repr (Y y) k • b k) := by rw [b.sum_repr]
      _ = ∑ k, b.coord k (Y y) • fderiv ℝ g y (b k) := by
        simp only [map_sum, map_smul, Basis.coord_apply]
  have e2 : ∀ y, LinearMap.trace ℝ E (fderiv ℝ Y y : E →ₗ[ℝ] E) • g y =
      ∑ k, fderiv ℝ (fun y => b.coord k (Y y)) y (b k) • g y := by
    intro y
    by_cases hy : y ∈ U
    · rw [trace_eq_sum_coord b, Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hfd k y hy]
      rfl
    · have h0 : g y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hgU h)
      simp [h0]
  simp_rw [e1, e2]
  rw [integral_add (integrable_finsetSum _ fun k _ => i2 k)
    (integrable_finsetSum _ fun k _ => i1 k),
    integral_finsetSum _ fun k _ => i2 k, integral_finsetSum _ fun k _ => i1 k]
  simp_rw [key]
  simp

end Euclidean

end Manifold
