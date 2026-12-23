/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarDimension
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PrincipalParts
import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# The normal form of a meromorphic function on a Riemann surface

A meromorphic function may have arbitrary values on a discrete set.  Changed there, it is
holomorphic where it has no pole.

## Main results

* `RiemannSurface.MeromorphicOn.exists_eventuallyEq`
-/

open Filter Set StableMappingClass.Moduli
open scoped Manifold Topology

namespace RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- A meromorphic function agrees, off a discrete set, with one that is holomorphic where the order
is not negative. -/
theorem MeromorphicOn.exists_eventuallyEq {f : X → ℂ} (hf : MeromorphicOn f univ) :
    ∃ F : X → ℂ, F =ᶠ[codiscrete X] f ∧ MeromorphicOn F univ ∧
      ∀ x, 0 ≤ order f x → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x := by
  let N (x : X) := toMeromorphicNFAt (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)
  let F (x : X) : ℂ := N x (chartAt ℂ x x)
  have hF (x : X) : ∀ᶠ w in 𝓝[≠] (chartAt ℂ x x), F ((chartAt ℂ x).symm w) =
      f ((chartAt ℂ x).symm w) := by
    filter_upwards [(hf x trivial).eventually_analyticAt, mem_nhdsWithin_of_mem_nhds
      ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))] with w hw hwt
    set y := (chartAt ℂ x).symm w
    have h1 : ContinuousAt f y := ((chartAt ℂ x).symm.continuousAt_iff_continuousAt_comp_right
      ((chartAt ℂ x).map_target hwt)).2 (by simpa [y, hwt] using hw.continuousAt)
    have h2 := (hf y trivial).analyticAt
      (((chartAt ℂ y).symm.continuousAt_iff_continuousAt_comp_right (mem_chart_source ℂ y)).1 h1)
    simp only [F, N, toMeromorphicNFAt_eq_self.2 h2.meromorphicNFAt]
    simp
  refine ⟨F, mem_codiscrete.2 fun x ↦ ?_, fun x _ ↦ (hf x trivial).congr ((hF x).mono fun _ h ↦
    h.symm), fun x hx ↦ mdifferentiableAt_of_comp_symm ?_⟩
  · rw [disjoint_principal_right, compl_compl]
    filter_upwards [(tendsto_chartAt_punctured x).eventually (hF x), mem_nhdsWithin_of_mem_nhds
      ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x))] with y hy hys
    simpa [hys] using hy
  · refine (((hf x trivial).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.1
      hx).congr ?_).differentiableAt
    filter_upwards [eventually_nhdsWithin_iff.1 (hF x)] with w hw
    by_cases h : w = chartAt ℂ x x
    · simp [h, F, N]
    · exact ((hf x trivial).eqOn_compl_singleton_toMeromorphicNFAt h).symm.trans (hw h).symm

end RiemannSurface
