/-
Families of functions that are continuous in the smooth topology.
-/
import Canon.Lemmas.FloerAnalysis.TR.PathFamily
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Manifold.SmoothFormTopology

/-!
# Continuous families of functions in the smooth topology

A function is a form of degree zero, so the smooth topology on forms gives one on functions.  A
smooth family of functions is continuous in it, and in every continuous family the derivatives are
continuous.

## Main results

* `Manifold.continuous_functionForm`: a smooth family of functions is continuous.
* `Manifold.continuous_mfderiv`: the derivatives of a continuous family are continuous.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth family of functions is continuous in the smooth topology. -/
theorem continuous_functionForm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : V → M → ℝ} (hg : ContMDiff (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℝ) ∞ fun z : V × M => g z.1 z.2) :
    Continuous[_, smoothFormTopology I M ℝ 0] fun v => functionForm I (g v) := by
  refine continuous_iInf_rng.2 fun x₀ => continuous_iInf_rng.2 fun j => continuous_induced_rng.2 ?_
  refine continuous_iff_continuousAt.2 fun v => UniformOnFun.tendsto_iff_tendstoUniformlyOn.2
    fun K hK => ?_
  have h : ContMDiffOn (𝓘(ℝ, V).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun z : V × E => g z.1 ((extChartAt I x₀).symm z.2)) (univ ×ˢ (extChartAt I x₀).target) :=
    hg.comp_contMDiffOn (contMDiffOn_fst.prodMk
      ((contMDiffOn_extChartAt_symm x₀).comp contMDiffOn_snd fun z hz => hz.2))
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffOn_iff_contDiffOn] at h
  rw [← nhdsWithin_univ]
  exact FloerAnalysis.tendstoUniformlyOn_iteratedFDerivWithin_section isOpen_univ
    (uniqueDiffOn_extChartAt_target x₀)
    ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).contDiff.comp_contDiffOn h) j
    (mem_univ v) hK.1 hK.2

/-- In a family of functions that is continuous in the smooth topology, the derivative along a
tangent vector is continuous. -/
theorem continuous_mfderiv {S : Type*} [TopologicalSpace S] {g : S → M → ℝ}
    (hg : ∀ s, MDifferentiable I 𝓘(ℝ, ℝ) (g s))
    (h : Continuous[_, smoothFormTopology I M ℝ 0] fun s => functionForm I (g s)) (x : M)
    (v : TangentSpace I x) : Continuous fun s => (mfderiv I 𝓘(ℝ, ℝ) (g s) x v : ℝ) := by
  let := smoothFormTopology I M ℝ 0
  set T := (extChartAt I x).target
  set z := extChartAt I x x
  have hz : z ∈ T := mem_extChartAt_target x
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_extChartAt_target x
  have h1 : Continuous fun η : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ =>
      UniformOnFun.ofFun {K | IsCompact K ∧ K ⊆ T} (iteratedFDerivWithin ℝ 1 (formInChartB I x η) T) :=
    continuous_iInf_dom (i := x) (continuous_iInf_dom (i := 1) continuous_induced_dom)
  have h2 := (UniformOnFun.uniformContinuous_eval_of_mem
    (β := ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E) (E [⋀^Fin 0]→L[ℝ] ℝ))
    (𝔖 := {K | IsCompact K ∧ K ⊆ T}) (mem_singleton z)
    ⟨isCompact_singleton, singleton_subset_iff.2 hz⟩).continuous.comp (h1.comp h)
  have h3 (w : E) : Continuous fun m : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E)
      (E [⋀^Fin 0]→L[ℝ] ℝ) => m (fun _ => w) (0 : Fin 0 → E) :=
    (continuous_eval_const (F := E [⋀^Fin 0]→L[ℝ] ℝ) (0 : Fin 0 → E)).comp
      (continuous_eval_const fun _ => w)
  have e (s : S) (w : E) :
      iteratedFDerivWithin ℝ 1 (formInChartB I x (functionForm I (g s))) T z (fun _ => w) =
        ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)
          (fderivWithin ℝ (writtenInExtChartAt I 𝓘(ℝ, ℝ) x (g s)) (range I) z w) := by
    rw [iteratedFDerivWithin_one_apply (hT z hz),
      ← fderivWithin_congr_set (extChartAt_target_eventuallyEq_of_mem hz)]
    exact congrArg (fun L : E →L[ℝ] E [⋀^Fin 0]→L[ℝ] ℝ => L w)
      ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).comp_fderivWithin (hT z hz))
  refine ((h3 v).comp h2).congr fun s => ?_
  rw [(hg s x).mfderiv]
  exact congrArg (fun q : E [⋀^Fin 0]→L[ℝ] ℝ => q 0) (e s v)

end Manifold
