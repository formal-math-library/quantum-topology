/-
Smooth one-forms on an open set as smooth functions of the tangent vector.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Smooth one-forms as functions on the tangent bundle

## Main result

* `Manifold.contMDiffOn_tangentBundle_iff`: a one-form is smooth on an open set exactly if it is
  smooth there as a function on the tangent bundle.
-/

open Set Filter Bundle
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A one-form is smooth on an open set exactly if it is smooth there as a function of the tangent
vector. -/
theorem contMDiffOn_tangentBundle_iff {W : Set M} (hW : IsOpen W)
    (η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V) :
    ContMDiffOn I.tangent 𝓘(ℝ, V) ∞ (fun v : TangentBundle I M => η v.1 ![v.2])
        (TotalSpace.proj ⁻¹' W) ↔
      ∀ x₀, ContDiffOn ℝ ∞ (formInChartB I x₀ η)
        ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' W) := by
  constructor
  · intro h x₀
    set e := trivializationAt E (TangentSpace I (M := M)) x₀ with he
    have h1 : ContDiffOn ℝ ∞ (fun z =>
        (ContinuousAlternatingMap.ofSubsingleton ℝ E V (0 : Fin 1)).symm (formInChartB I x₀ η z))
        ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' W) := by
      rw [contDiffOn_clm_apply]
      intro w
      have h2 : ContMDiffOn 𝓘(ℝ, E) I.tangent ∞
          (fun z => e.toOpenPartialHomeomorph.symm ((extChartAt I x₀).symm z, w))
          (extChartAt I x₀).target := by
        refine e.contMDiffOn_symm.comp
          ((contMDiffOn_extChartAt_symm x₀).prodMk contMDiffOn_const) fun z hz => ?_
        rw [mem_preimage, e.mem_target, he, TangentBundle.trivializationAt_baseSet,
          ← extChartAt_source (I := I)]
        exact (extChartAt I x₀).map_target hz
      have h3 : ContMDiffOn 𝓘(ℝ, E) I.tangent ∞
          (fun z => e.toOpenPartialHomeomorph.symm ((extChartAt I x₀).symm z, w))
          ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' W) := h2.mono inter_subset_left
      refine contMDiffOn_iff_contDiffOn.1 ((h.comp h3 fun z hz => hz.2).congr fun z _ => ?_)
      exact congrArg (η _) (funext fun i => by fin_cases i; rfl)
    exact ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := V)
      (0 : Fin 1)).contDiff.comp_contDiffOn h1).congr fun z _ =>
        ((ContinuousAlternatingMap.ofSubsingleton ℝ E V (0 : Fin 1)).apply_symm_apply _).symm
  · intro h v₀ hv₀
    refine ContMDiffAt.contMDiffWithinAt ?_
    set e := trivializationAt E (TangentSpace I (M := M)) v₀.1 with he
    have hv : v₀ ∈ e.source := FiberBundle.mem_trivializationAt_proj_source
    have h1 : ContMDiffAt I.tangent 𝓘(ℝ, E) ∞ (fun v : TangentBundle I M => (e v).2) v₀ :=
      contMDiffAt_snd.comp v₀ (e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hv))
    have h2 : ContMDiffAt I.tangent 𝓘(ℝ, E) ∞
        (fun v : TangentBundle I M => extChartAt I v₀.1 v.1) v₀ :=
      (contMDiffAt_extChartAt (x := v₀.1)).comp v₀ (Bundle.contMDiffAt_proj _)
    have h3 : ContDiffWithinAt ℝ ∞ (fun z =>
        (ContinuousAlternatingMap.ofSubsingleton ℝ E V (0 : Fin 1)).symm
          (formInChartB I v₀.1 η z)) (range I) (extChartAt I v₀.1 v₀.1) := by
      refine (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := V)
        (0 : Fin 1)).symm.contDiff.contDiffAt.comp_contDiffWithinAt _
          ((h v₀.1 _ ⟨mem_extChartAt_target _, ?_⟩).mono_of_mem_nhdsWithin ?_)
      · rw [mem_preimage, extChartAt_to_inv]
        exact hv₀
      · exact inter_mem (extChartAt_target_mem_nhdsWithin v₀.1)
          (mem_nhdsWithin_of_mem_nhds (extChartAt_preimage_mem_nhds (hW.mem_nhds hv₀)))
    have h4 : ContMDiffAt I.tangent 𝓘(ℝ, E →L[ℝ] V) ∞ (fun v : TangentBundle I M =>
        (ContinuousAlternatingMap.ofSubsingleton ℝ E V (0 : Fin 1)).symm
          (formInChartB I v₀.1 η (extChartAt I v₀.1 v.1))) v₀ := by
      rw [← contMDiffWithinAt_univ]
      exact ContMDiffWithinAt.comp (t := range I) (g := fun z =>
        (ContinuousAlternatingMap.ofSubsingleton ℝ E V (0 : Fin 1)).symm (formInChartB I v₀.1 η z))
        v₀ h3.contMDiffWithinAt h2.contMDiffWithinAt fun v _ => mem_range_self _
    refine (h4.clm_apply h1).congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds hv] with v hv'
    have hx : v.1 ∈ (extChartAt I v₀.1).source := by
      rwa [extChartAt_source, ← TangentBundle.trivializationAt_baseSet (I := I), ← he,
        ← e.mem_source]
    have hc (w : E) :
        tangentCoordChange I v₀.1 v.1 v.1 (tangentCoordChange I v.1 v₀.1 v.1 w) = w := by
      rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source v.1, hx⟩, mem_extChartAt_source v.1⟩,
        tangentCoordChange_self (mem_extChartAt_source v.1)]
    have h6 : (e v).2 = tangentCoordChange I v.1 v₀.1 v.1 v.2 := rfl
    show η v.1 ![v.2] = formInChartB I v₀.1 η (extChartAt I v₀.1 v.1) fun _ => (e v).2
    rw [formInChart_apply, (extChartAt I v₀.1).left_inv hx, h6]
    exact congrArg (η v.1) (funext fun i => by fin_cases i; exact (hc v.2).symm)

end Manifold
