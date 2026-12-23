/-
The fibre coordinates of the cotangent bundle.
-/
import Canon.Lemmas.ComplementaryLemmas.Cotangent.BaseFunction

/-!
# The fibre coordinates of the cotangent bundle

The fibre coordinate `Manifold.covectorInChart` of the cotangent bundle is homogeneous and smooth.
-/

open Bundle
open scoped ContDiff

noncomputable section

namespace Manifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ F HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M]

/-- The fibre coordinate of a multiple. -/
theorem covectorInChart_smul {x₀ x : M} (hx : x ∈ (chartAt HM x₀).source)
    (v : TangentSpace IM x →L[ℝ] ℝ) (c : ℝ) :
    covectorInChart IM x₀ (⟨x, c • v⟩ : CotangentBundle IM M) =
      c • covectorInChart IM x₀ (⟨x, v⟩ : CotangentBundle IM M) := by
  refine ContinuousLinearMap.ext fun u => ?_
  rw [ComplementaryLemmas.covectorInChart_eq_tangentCoordChange IM _ hx]
  exact congrArg (c * ·) (ComplementaryLemmas.covectorInChart_eq_tangentCoordChange IM
    (⟨x, v⟩ : CotangentBundle IM M) hx u).symm

/-- The fibre coordinate is smooth. -/
theorem contMDiffAt_covectorInChart {x₀ : M} {q : CotangentBundle IM M}
    (hq : q.1 ∈ (chartAt HM x₀).source) :
    ContMDiffAt (IM.prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, F →L[ℝ] ℝ) ∞ (covectorInChart IM x₀) q := by
  have h1 : ContMDiffAt (IM.prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, F × (F →L[ℝ] ℝ)) ∞
      (extChartAt (IM.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (⟨x₀, 0⟩ : CotangentBundle IM M)) q :=
    contMDiffAt_extChartAt' ((ComplementaryLemmas.mem_chartAt_cotangentBundle_source IM).2 hq)
  have h2 : ContMDiff 𝓘(ℝ, F × (F →L[ℝ] ℝ)) 𝓘(ℝ, F →L[ℝ] ℝ) ∞
      (Prod.snd : F × (F →L[ℝ] ℝ) → F →L[ℝ] ℝ) := contDiff_snd.contMDiff
  exact h2.contMDiffAt.comp q h1

/-- The derivative of the fibre coordinate at a point over the centre of the chart. -/
theorem hasMFDerivAt_covectorInChart (m : M) (v : F →L[ℝ] ℝ) :
    HasMFDerivAt (IM.prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, F →L[ℝ] ℝ) (covectorInChart IM m)
      (⟨m, v⟩ : CotangentBundle IM M) (ContinuousLinearMap.snd ℝ F (F →L[ℝ] ℝ)) := by
  let q : CotangentBundle IM M := ⟨m, v⟩
  let J := IM.prod 𝓘(ℝ, F →L[ℝ] ℝ)
  have h1 : HasMFDerivAt J 𝓘(ℝ, F × (F →L[ℝ] ℝ)) (extChartAt J q) q
      (ContinuousLinearMap.id ℝ (F × (F →L[ℝ] ℝ))) := by
    have h2 := hasMFDerivAt_extChartAt (I := J) (mem_chart_source _ q)
    rw [mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source _ q)] at h2
    refine h2.congr_mfderiv (ContinuousLinearMap.ext fun u => ?_)
    exact tangentCoordChange_self (mem_extChartAt_source q)
  exact ((ContinuousLinearMap.snd ℝ F (F →L[ℝ] ℝ)).hasMFDerivAt.comp q h1).congr_mfderiv
    (ContinuousLinearMap.comp_id _)

end Manifold
