/-
The volume of a frame of vector fields on the image of a parametrisation.
-/
import Mathlib.MeasureTheory.Function.Jacobian
import Canon.Lemmas.Manifold.ChartVolumeOverlap
import Canon.Lemmas.Manifold.FrameVolumeModel
import Canon.Lemmas.Manifold.Integral.Parametrization

/-!
# The volume of a frame in a parametrisation

Let `f` be a differentiable map from the model vector space `E` to a manifold `M`, injective on
a measurable set `s` and with injective differential there, whose image `f '' s` lies in the
domain of one chart.  If a family `e` of vector fields of `M` is, along `f`, the image under the
differential of `f` of a constant family `v` of vectors of `E`, then the volume of the family
`e` on `f '' s` is the volume of the constant family `v` on `s`
(`Manifold.frameVolume_image_of_mfderiv`): the change of variables formula for `f` read in the
chart.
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

/-- **The volume of a frame on the image of a parametrisation.**  Let `f : E → M` be a map from
the model vector space to the manifold `M` which, on a measurable set `s`, is injective and
differentiable with injective differential, and whose image `f '' s` is measurable and lies in
the domain of the chart at `x₀`.  Let `e` be a family of vector fields of `M` which along `f` is
the image of the constant family `v` of vectors of `E` under the differential of `f`.  Then the
volume of `e` on `f '' s` is the volume of the constant family `v` on `s`. -/
theorem frameVolume_image_of_mfderiv (e : ι → (x : M) → TangentSpace I x) (v : ι → E)
    {f : E → M} {s : Set E} (x₀ : M) (hs : MeasurableSet s) (hfs : MeasurableSet (f '' s))
    (hinj : InjOn f s) (hsub : f '' s ⊆ (chartAt H x₀).source)
    (hf : ∀ t ∈ s, MDifferentiableAt 𝓘(ℝ, E) I f t)
    (himm : ∀ t ∈ s, Function.Injective (mfderiv 𝓘(ℝ, E) I f t))
    (he : ∀ t ∈ s, ∀ i, e i (f t) = mfderiv 𝓘(ℝ, E) I f t (v i)) :
    frameVolume e (f '' s) =
      frameVolume (I := 𝓘(ℝ, E)) (fun i _ => v i : ι → (x : E) → TangentSpace 𝓘(ℝ, E) x) s := by
  set μ := (finBasis ℝ E).addHaar with hμ
  have hsrc : ∀ t ∈ s, f t ∈ (extChartAt I x₀).source := fun t ht => by
    rw [extChartAt_source]
    exact hsub (mem_image_of_mem f ht)
  have hder : ∀ t ∈ s, HasFDerivWithinAt (extChartAt I x₀ ∘ f)
      ((tangentCoordChange I (f t) x₀ (f t)).comp (mfderiv 𝓘(ℝ, E) I f t)) s t := fun t ht =>
    (hasFDerivAt_extChartAt_comp I (hf t ht) (hsrc t ht)).hasFDerivWithinAt
  have hginj : InjOn (extChartAt I x₀ ∘ f) s := by
    intro t ht u hu htu
    exact hinj ht hu ((extChartAt I x₀).injOn (hsrc t ht) (hsrc u hu) htu)
  have himage : (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' (f '' s) =
      (extChartAt I x₀ ∘ f) '' s := by
    ext y
    constructor
    · rintro ⟨hy, t, ht, hty⟩
      refine ⟨t, ht, ?_⟩
      show extChartAt I x₀ (f t) = y
      rw [hty, (extChartAt I x₀).right_inv hy]
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(extChartAt I x₀).map_source (hsrc t ht), t, ht,
        ((extChartAt I x₀).left_inv (hsrc t ht)).symm⟩
  rw [frameVolume_apply_of_subset e x₀ hfs hsub, chartVolume_apply e x₀ hfs, himage,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hs hder hginj,
    frameVolume_vectorSpace_const μ v, Measure.smul_apply, smul_eq_mul, ← setLIntegral_const]
  refine setLIntegral_congr_fun hs fun t ht => ?_
  set G : E →L[ℝ] E := (tangentCoordChange I (f t) x₀ (f t)).comp (mfderiv 𝓘(ℝ, E) I f t)
    with hG
  have hT : Function.Injective (tangentCoordChange I (f t) x₀ (f t)) := by
    have hl : Function.LeftInverse (tangentCoordChange I x₀ (f t) (f t))
        (tangentCoordChange I (f t) x₀ (f t)) := fun w =>
      (tangentCoordChange_comp ⟨⟨mem_extChartAt_source (f t), hsrc t ht⟩,
        mem_extChartAt_source (f t)⟩).trans (tangentCoordChange_self (mem_extChartAt_source (f t)))
    exact hl.injective
  have hdet : G.det ≠ 0 := by
    intro h
    have hker := LinearMap.bot_lt_ker_of_det_eq_zero (f := (G : E →ₗ[ℝ] E)) h
    have hinj' : Function.Injective G := hT.comp (himm t ht)
    exact hker.ne' (LinearMap.ker_eq_bot.2 hinj')
  have h0 : ENNReal.ofReal |G.det| ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact abs_pos.mpr hdet
  have hvol : μ (parallelepiped fun i => tangentCoordChange I (f t) x₀ (f t) (e i (f t))) =
      ENNReal.ofReal |G.det| * μ (parallelepiped v) := by
    have h := image_parallelepiped (G : E →ₗ[ℝ] E) v
    rw [ContinuousLinearMap.coe_coe] at h
    have h' : (parallelepiped fun i => tangentCoordChange I (f t) x₀ (f t) (e i (f t))) =
        G '' parallelepiped v := by
      refine Eq.trans (congrArg parallelepiped (funext fun i => ?_)) h.symm
      exact congrArg (tangentCoordChange I (f t) x₀ (f t)) (he t ht i)
    exact (congrArg μ h').trans (Measure.addHaar_image_continuousLinearMap μ G (parallelepiped v))
  show ENNReal.ofReal |G.det| * chartDensity e x₀ (extChartAt I x₀ (f t)) =
    (μ (parallelepiped v))⁻¹
  rw [chartDensity_extChartAt e (hsrc t ht), hvol,
    ENNReal.mul_inv (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top), ← mul_assoc,
    ENNReal.mul_inv_cancel h0 ENNReal.ofReal_ne_top, one_mul]

end Manifold
