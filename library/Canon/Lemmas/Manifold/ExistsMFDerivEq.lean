import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Every covector is the differential of a smooth function

On a Hausdorff smooth manifold modelled on a finite-dimensional real normed space, every
continuous linear functional on the tangent space at a point is the differential at that point of
a smooth real function on the whole manifold: cut a linear function of a chart off by a smooth
bump function.
-/

open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- Every covector at a point `x` of a Hausdorff smooth manifold is the differential at `x` of a
smooth real function defined on the whole manifold. -/
theorem exists_contMDiffMap_mfderiv_eq (x : M) (α : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) :
    ∃ φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ x = α := by
  obtain ⟨f⟩ : Nonempty (SmoothBumpFunction 𝓘(ℝ, E) x) := inferInstance
  let α' : E →L[ℝ] ℝ := α
  let g : M → ℝ := fun y => α' (extChartAt 𝓘(ℝ, E) x y - extChartAt 𝓘(ℝ, E) x x)
  have hg : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g (chartAt E x).source := by
    have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) x) (chartAt E x).source :=
      contMDiffOn_extChartAt
    have h2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun v : E => α' (v - extChartAt 𝓘(ℝ, E) x x)) :=
      (α'.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff
    exact h2.comp_contMDiffOn h1
  have hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => f y • g y) := f.contMDiff_smul hg
  refine ⟨⟨fun y => f y • g y, hφ⟩, ?_⟩
  have heq : (fun y => f y • g y) =ᶠ[nhds x] g := by
    filter_upwards [f.eventuallyEq_one] with y hy
    simp [hy]
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => f y • g y) x = α
  rw [heq.mfderiv_eq]
  have hd : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x
      (α'.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) x)) := by
    have h1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) x
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) x) :=
      (mdifferentiableAt_extChartAt (mem_chart_source E x)).hasMFDerivAt
    have h2 : HasFDerivAt (fun v : E => α' (v - extChartAt 𝓘(ℝ, E) x x)) α'
        (extChartAt 𝓘(ℝ, E) x x) := by
      have h0 : HasFDerivAt (fun v : E => v - extChartAt 𝓘(ℝ, E) x x)
          (ContinuousLinearMap.id ℝ E) (extChartAt 𝓘(ℝ, E) x x) :=
        (hasFDerivAt_id _).sub_const _
      have h := α'.hasFDerivAt.comp (extChartAt 𝓘(ℝ, E) x x) h0
      rwa [ContinuousLinearMap.comp_id] at h
    exact h2.hasMFDerivAt.comp x h1
  rw [hd.mfderiv, mfderiv_extChartAt_self]
  rfl

end Manifold
