/-
The volume of a frame on the image of a parametrisation, as an integral of a density.
-/
import Mathlib.MeasureTheory.Function.Jacobian
import Canon.Lemmas.Manifold.ChartVolumeOverlap
import Canon.Lemmas.Manifold.Integral.Parametrization

/-!
# The density of the volume of a frame in a parametrisation

For a parametrisation `f : E → M` with image in one chart, the volume of a family `e` of vector
fields on `f '' s` is the integral over `s` of the density of the chart times the absolute
determinant of `f` read in the chart.  At a point where `e` is the image under the differential of
`f` of the family `v`, this product is the inverse of the volume of the parallelepiped of `v`; in
particular it depends neither on the chart nor on the manifold.

## Main statements

* `Manifold.frameVolume_image_eq_lintegral`: the integral.
* `Manifold.abs_det_mul_chartDensity_eq`: the value of the integrand.
-/

open scoped Manifold ContDiff ENNReal Topology
open MeasureTheory Module Set Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {ι : Type*} [Fintype ι]

/-- **The volume of a family of vector fields on the image of a parametrisation** in one chart. -/
theorem frameVolume_image_eq_lintegral (e : ι → (x : M) → TangentSpace I x) {f : E → M}
    {s : Set E} (x₀ : M) (hs : MeasurableSet s) (hfs : MeasurableSet (f '' s))
    (hinj : InjOn f s) (hsub : f '' s ⊆ (chartAt H x₀).source)
    (hf : ∀ t ∈ s, MDifferentiableAt 𝓘(ℝ, E) I f t) :
    frameVolume e (f '' s) = ∫⁻ t in s,
      ENNReal.ofReal |(fderiv ℝ (extChartAt I x₀ ∘ f) t).det| *
        chartDensity e x₀ (extChartAt I x₀ (f t)) ∂(finBasis ℝ E).addHaar := by
  have hsrc : ∀ t ∈ s, f t ∈ (extChartAt I x₀).source := fun t ht => by
    rw [extChartAt_source]
    exact hsub (mem_image_of_mem f ht)
  have hder : ∀ t ∈ s, HasFDerivWithinAt (extChartAt I x₀ ∘ f)
      (fderiv ℝ (extChartAt I x₀ ∘ f) t) s t := fun t ht =>
    ((hasFDerivAt_extChartAt_comp I (hf t ht) (hsrc t ht)).differentiableAt.hasFDerivAt
      ).hasFDerivWithinAt
  have hginj : InjOn (extChartAt I x₀ ∘ f) s := fun t ht u hu htu =>
    hinj ht hu ((extChartAt I x₀).injOn (hsrc t ht) (hsrc u hu) htu)
  have himage : (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' (f '' s) =
      (extChartAt I x₀ ∘ f) '' s := by
    rw [image_comp, (extChartAt I x₀).image_eq_target_inter_inv_preimage]
    rwa [extChartAt_source]
  rw [frameVolume_apply_of_subset e x₀ hfs hsub, chartVolume_apply e x₀ hfs, himage,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul _ hs hder hginj]
  rfl

omit [MeasurableSpace M] [BorelSpace M] in
/-- Where a family of vector fields is the image of `v` under the differential of `f`, the
integrand of the volume is the inverse of the volume of the parallelepiped of `v`. -/
theorem abs_det_mul_chartDensity_eq (e : ι → (x : M) → TangentSpace I x) {f : E → M} {t : E}
    {x₀ : M} (hsrc : f t ∈ (chartAt H x₀).source) (hf : MDifferentiableAt 𝓘(ℝ, E) I f t)
    (himm : Function.Injective (mfderiv 𝓘(ℝ, E) I f t)) (v : ι → E)
    (he : ∀ i, e i (f t) = mfderiv 𝓘(ℝ, E) I f t (v i)) :
    ENNReal.ofReal |(fderiv ℝ (extChartAt I x₀ ∘ f) t).det| *
        chartDensity e x₀ (extChartAt I x₀ (f t)) =
      ((finBasis ℝ E).addHaar (parallelepiped v))⁻¹ := by
  set μ := (finBasis ℝ E).addHaar with hμ
  have hsrc' : f t ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
  set G : E →L[ℝ] E := (tangentCoordChange I (f t) x₀ (f t)).comp (mfderiv 𝓘(ℝ, E) I f t)
    with hG
  have hfd : HasFDerivAt (extChartAt I x₀ ∘ f) G t := hasFDerivAt_extChartAt_comp I hf hsrc'
  rw [hfd.fderiv]
  have hT : Function.Injective (tangentCoordChange I (f t) x₀ (f t)) := by
    have hl : Function.LeftInverse (tangentCoordChange I x₀ (f t) (f t))
        (tangentCoordChange I (f t) x₀ (f t)) := fun w =>
      (tangentCoordChange_comp ⟨⟨mem_extChartAt_source (f t), hsrc'⟩,
        mem_extChartAt_source (f t)⟩).trans (tangentCoordChange_self (mem_extChartAt_source (f t)))
    exact hl.injective
  have hdet : G.det ≠ 0 := by
    intro h
    have hker := LinearMap.bot_lt_ker_of_det_eq_zero (f := (G : E →ₗ[ℝ] E)) h
    exact hker.ne' (LinearMap.ker_eq_bot.2 (hT.comp himm))
  have h0 : ENNReal.ofReal |G.det| ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact abs_pos.mpr hdet
  have hvol : μ (parallelepiped fun i => tangentCoordChange I (f t) x₀ (f t) (e i (f t))) =
      ENNReal.ofReal |G.det| * μ (parallelepiped v) := by
    have h := image_parallelepiped (G : E →ₗ[ℝ] E) v
    rw [ContinuousLinearMap.coe_coe] at h
    have h' : (parallelepiped fun i => tangentCoordChange I (f t) x₀ (f t) (e i (f t))) =
        G '' parallelepiped v :=
      Eq.trans (congrArg parallelepiped (funext fun i =>
        congrArg (tangentCoordChange I (f t) x₀ (f t)) (he i))) h.symm
    exact (congrArg μ h').trans (Measure.addHaar_image_continuousLinearMap μ G (parallelepiped v))
  rw [chartDensity_extChartAt e hsrc', hvol,
    ENNReal.mul_inv (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top), ← mul_assoc,
    ENNReal.mul_inv_cancel h0 ENNReal.ofReal_ne_top, one_mul]

end Manifold
