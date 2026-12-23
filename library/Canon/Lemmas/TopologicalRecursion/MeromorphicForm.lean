/-
The residue theorem for meromorphic forms on a compact Riemann surface.
-/
import Canon.Lemmas.Supplements.RamifiedRoot.Bidifferential
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Residue
import Canon.Lemmas.TopologicalRecursion.ResidueCalculus

/-!
# Residues of meromorphic forms

A one-form is given by the function of its coefficients, the coefficient at a point being taken in
the preferred chart there.

## Main results

* `TopologicalRecursion.IsMeromorphicForm.finite_not_analyticAt`: on a compact Riemann surface a
  meromorphic form has finitely many poles.
* `TopologicalRecursion.IsMeromorphicForm.sum_residue_chartCoeff`: its residues add up to zero.
-/

noncomputable section

open Filter StableMappingClass.Moduli Supplements.RamifiedRoot
open FurtherTheory.RiemannRelations (formOf formOf_eq_chartCoeff isCovariant_formOf)
open scoped Topology Manifold Real

namespace TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- A form that is analytic in one chart is analytic in the preferred chart. -/
theorem analyticAt_chartCoeff_symm {η : X → ℂ} {a : X} {z : ℂ}
    (hz : z ∈ (extChartAt 𝓘(ℂ) a).target) (h : AnalyticAt ℂ (chartCoeff η a) z) :
    AnalyticAt ℂ (chartCoeff η ((extChartAt 𝓘(ℂ) a).symm z))
      (extChartAt 𝓘(ℂ) ((extChartAt 𝓘(ℂ) a).symm z) ((extChartAt 𝓘(ℂ) a).symm z)) := by
  have hz' : z ∈ (chartAt ℂ a).target := by simpa using hz
  set q := (chartAt ℂ a).symm z with hq
  set T := (chartMem q).1.symm.trans (chartMem a).1
  have hs : chartAt ℂ q q ∈ T.source := by
    refine ⟨mem_chart_target ℂ q, ?_⟩
    change (chartAt ℂ q).symm (chartAt ℂ q q) ∈ (chartAt ℂ a).source
    rw [(chartAt ℂ q).left_inv (mem_chart_source ℂ q)]
    exact (chartAt ℂ a).map_target hz'
  have hTz : T (chartAt ℂ q q) = z := by
    change chartAt ℂ a ((chartAt ℂ q).symm (chartAt ℂ q q)) = z
    rw [(chartAt ℂ q).left_inv (mem_chart_source ℂ q), hq, (chartAt ℂ a).right_inv hz']
  have h1 : AnalyticAt ℂ T (chartAt ℂ q q) :=
    (differentiableOn_transition (chartMem a) (chartMem q)).analyticAt (T.open_source.mem_nhds hs)
  have h2 : AnalyticAt ℂ (formOf η (chartMem a)) (T (chartAt ℂ q q)) := by
    rw [hTz]
    refine h.congr ?_
    filter_upwards [(chartAt ℂ a).open_target.mem_nhds hz'] with w hw
    exact (formOf_eq_chartCoeff η hw).symm
  refine ((h2.comp h1).mul h1.deriv).congr ?_
  filter_upwards [T.open_source.mem_nhds hs,
    (chartAt ℂ q).open_target.mem_nhds (mem_chart_target ℂ q)] with w hw hw'
  exact (isCovariant_formOf η (chartMem a) (chartMem q) w hw).symm.trans
    (formOf_eq_chartCoeff η hw')

variable [CompactSpace X] {η : X → ℂ}

/-- A meromorphic form on a compact Riemann surface is holomorphic at all but finitely many
points. -/
theorem IsMeromorphicForm.finite_not_analyticAt (hη : IsMeromorphicForm η) :
    {a | ¬ AnalyticAt ℂ (chartCoeff η a) (extChartAt 𝓘(ℂ) a a)}.Finite := by
  by_contra hinf
  obtain ⟨a, ha⟩ := Set.Infinite.exists_accPt_principal hinf
  refine (accPt_iff_frequently_nhdsNE.1 ha) ?_
  have h1 : Tendsto (extChartAt 𝓘(ℂ) a) (𝓝[≠] a) (𝓝[≠] (extChartAt 𝓘(ℂ) a a)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(continuousAt_extChartAt a).tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℂ)) a)] with q hq hqs h
    exact hq ((extChartAt 𝓘(ℂ) a).injOn hqs (mem_extChartAt_source a) h)
  filter_upwards [h1.eventually (hη a).eventually_analyticAt,
    mem_nhdsWithin_of_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℂ)) a)] with q hq hqs h
  have h2 := analyticAt_chartCoeff_symm ((extChartAt 𝓘(ℂ) a).map_source hqs) hq
  rw [(extChartAt 𝓘(ℂ) a).left_inv hqs] at h2
  exact h h2

/-- **The residue theorem**: the residues of a meromorphic form on a compact Riemann surface add up
to zero. -/
theorem IsMeromorphicForm.sum_residue_chartCoeff (hη : IsMeromorphicForm η) {F : Finset X}
    (hF : ∀ a ∉ F, residue (chartCoeff η a) (extChartAt 𝓘(ℂ) a a) = 0) :
    ∑ a ∈ F, residue (chartCoeff η a) (extChartAt 𝓘(ℂ) a a) = 0 := by
  classical
  set P : Finset X := F ∪ hη.finite_not_analyticAt.toFinset
  have hP : ∀ a ∉ P, AnalyticAt ℂ (chartCoeff η a) (extChartAt 𝓘(ℂ) a a) := fun a ha =>
    by_contra fun h => ha (Finset.mem_union_right _ (hη.finite_not_analyticAt.mem_toFinset.2 h))
  have h1 := sum_circleIntegral_eq_zero P (θ := formOf η) (fun e z hz hzP => ?_)
    fun e e' z hz _ => isCovariant_formOf η e e' z hz
  · have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a ∈ P, circleIntegral (formOf η (chartMem a))
        (chartAt ℂ a a) r = 2 * π * Complex.I * residue (chartCoeff η a) (extChartAt 𝓘(ℂ) a a) := by
      refine (Finset.eventually_all P).2 fun a _ => ?_
      refine ((hasCircleResidue_residue (hη a)).congr (g := formOf η (chartMem a)) ?_).mono
        fun r hr => hr.2
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((chartAt ℂ a).open_target.mem_nhds (mem_chart_target ℂ a))] with z hz
      exact formOf_eq_chartCoeff η hz
    obtain ⟨r, h3, h4⟩ := (h1.and h2).exists
    rw [Finset.sum_congr rfl h4, ← Finset.mul_sum] at h3
    rw [Finset.sum_subset (Finset.subset_union_left (s₂ := hη.finite_not_analyticAt.toFinset))
      fun a _ ha => hF a ha]
    exact (mul_eq_zero.1 h3).resolve_left Complex.two_pi_I_ne_zero
  · refine DifferentiableOn.analyticAt (s := e.1.target ∩ e.1.symm ⁻¹' (P : Set X)ᶜ)
      (fun w hw => (differentiableAt_formOf e hw.1 (hP _ hw.2)).differentiableWithinAt) ?_
    exact (e.1.isOpen_inter_preimage_symm P.finite_toSet.isClosed.isOpen_compl).mem_nhds ⟨hz, hzP⟩

end TopologicalRecursion
