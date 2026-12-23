/-
The signature of a closed four-manifold as an integral of its Pontryagin form.
-/
import Canon.Lemmas.Manifold.Diagonalisation.SelfDual.Volume
import Canon.Lemmas.Manifold.SignatureFormula.FormGrading

/-!
# The signature of an immersed four-manifold

The operator `d + δ` of a closed oriented four-manifold, graded by the star, has the signature as
index.  When the manifold is isometrically immersed in a Euclidean space the index density is a
multiple of the Pontryagin form of the tangent spaces, so the integral of that form is three times
the signature.

## Main results

* `Supplements.IsIsometricImmersion.signature_eq_sum_integral`.
* `Supplements.IsIsometricImmersion.integral_form`.
-/

open Set MeasureTheory Module Riemannian.Weitzenbock Manifold FormCoeff
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Supplements.IsIsometricImmersion

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {f : M → F}
  (h : IsIsometricImmersion g f) (o : Manifold.Orientation (𝓡 4) M)
include h

/-- **The signature is twice the integral of the index density** over the charts. -/
theorem signature_eq_sum_integral :
    (signature 1 o : ℝ) = 2 * ∑ c : DiracSystem.SectionCharts.chartIndex (𝓡 4) M,
      ∫ y in weightSupport (c : M), chartWeight (c : M) y * (formCharts g o).chartDensity c y *
        frameDensity (-CliffordFour.volume clifford) clifford (chartFormFrame g o f c) y := by
  let _ := (formCharts g o).normedAddCommGroup volume
  let _ := (formCharts g o).innerProductSpace volume
  have hgr := h.isRealGrading (o := o)
  have hp : finrank ℝ (LinearMap.ker hgr.plusOperator) = finrank ℝ (gradedHarmonic g o 1) :=
    (LinearEquiv.ofEq _ _ (Submodule.ext fun a =>
      hgr.mem_ker_plusOperator.trans (mem_range_harmonicMap a).symm)).finrank_eq.trans
        (finrank_range_harmonicMap 1)
  have hm : finrank ℝ (LinearMap.ker hgr.minusOperator) = finrank ℝ (gradedHarmonic g o (-1)) :=
    (LinearEquiv.ofEq _ _ (Submodule.ext fun a =>
      hgr.mem_ker_minusOperator.trans (mem_range_harmonicMap a).symm)).finrank_eq.trans
        (finrank_range_harmonicMap (-1))
  have hs : (signature 1 o : ℝ) = (finrank ℝ (gradedHarmonic g o 1) : ℝ) -
      finrank ℝ (gradedHarmonic g o (-1)) := by
    exact_mod_cast (finrank_gradedHarmonic_sub_finrank g o).symm
  exact (hs.trans (congrArg₂ (fun a b : ℕ => (a : ℝ) - b) hp hm).symm).trans <|
    RealIndex.finrank_sub_eq_sum_integral (h.isReadingAtlas o)
      finrank_euclideanSpace_fin isClifford_clifford inner_clifford_left
      (isDirac_totalOperator g o).regularOperator hgr
      fun c s y hy => readingLinear_gradingEnd (c : M) s hy

/-- **The signature of an immersed four-manifold** is a third of the integral of its Pontryagin
form. -/
theorem integral_form :
    integral (𝓡 4) o h.tangentData.form = 3 * (signature 1 o : ℝ) := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have hf := h.tangentData.isSmoothForm_form
  rw [integral_eq_integral_topDensity (g := g) hf,
    ← sum_chartIntegral_density_eq_integral (o := o) (continuous_topDensity hf),
    h.signature_eq_sum_integral o, ← Finset.sum_coe_sort, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [chartIntegral_eq_setIntegral, ← integral_const_mul]
  refine setIntegral_congr_fun (isCompact_weightSupport (c : M)).1.measurableSet fun y hy => ?_
  have hy' := (isCompact_weightSupport (c : M)).2 hy
  simp only [h.topDensity_eq o hy', chartFormFrame, (h.isImmersedFrame o c).frameDensity_eq hy',
    DiracSystem.SectionCharts.chartDensity]
  ring

end Supplements.IsIsometricImmersion
