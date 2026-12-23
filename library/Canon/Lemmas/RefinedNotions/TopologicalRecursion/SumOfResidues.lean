/-
The residue theorem for forms given by their coefficients in the preferred charts.
-/
import Canon.Lemmas.FurtherTheory.RiemannRelations.Coefficient
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Residue
import Canon.Lemmas.TopologicalRecursion.ResidueCalculus
import Mathlib.Topology.DiscreteSubset

/-!
# The residue theorem on a compact Riemann surface

## Main results

* `RefinedNotions.TopologicalRecursion.sum_residue_eq_zero`: the residues of a one-form with finitely
  many poles add up to zero.
* `RefinedNotions.TopologicalRecursion.sum_residue_eq_zero_of_isMeromorphicForm`: the same for a
  meromorphic one-form.
-/

noncomputable section

open Filter TopologicalRecursion FurtherTheory.RiemannRelations StableMappingClass.Moduli
open scoped Topology Manifold

namespace RefinedNotions.TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- A form that is holomorphic at a point of one chart is so in every other. -/
theorem analyticAt_formOf {η : X → ℂ} {e e' : atlas ℂ X} {z : ℂ}
    (hz : z ∈ (e.1.symm.trans e'.1).source)
    (h : AnalyticAt ℂ (formOf η e') ((e.1.symm.trans e'.1) z)) : AnalyticAt ℂ (formOf η e) z := by
  set T := e.1.symm.trans e'.1
  have hT : AnalyticAt ℂ T z :=
    (differentiableOn_transition e' e).analyticAt (T.open_source.mem_nhds hz)
  refine ((h.comp hT).mul hT.deriv).congr ?_
  filter_upwards [T.open_source.mem_nhds hz] with w hw
  exact (isCovariant_formOf η e' e w hw).symm

/-- The coefficient in the preferred chart. -/
theorem formOf_eventuallyEq (η : X → ℂ) (q : X) {z : ℂ} (hz : z ∈ (chartAt ℂ q).target) :
    formOf η (chartMem q) =ᶠ[𝓝 z] chartCoeff η q := by
  filter_upwards [(chartAt ℂ q).open_target.mem_nhds hz] with w hw
  exact formOf_eq_chartCoeff η hw

variable [CompactSpace X]

/-- **The residue theorem**: if a one-form is holomorphic off a finite set, then its residues at the
points of this set add up to zero. -/
theorem sum_residue_eq_zero {η v : X → ℂ} {P : Finset X}
    (h : ∀ q ∉ P, AnalyticAt ℂ (chartCoeff η q) (extChartAt 𝓘(ℂ) q q))
    (hv : ∀ q ∈ P, HasCircleResidue (chartCoeff η q) (extChartAt 𝓘(ℂ) q q) (v q)) :
    ∑ q ∈ P, v q = 0 := by
  have h1 := sum_circleIntegral_eq_zero P (θ := formOf η) (fun e z hz hq => ?_)
    fun e e' z hz _ => isCovariant_formOf η e e' z hz
  · have h2 : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ q ∈ P, (∮ z in C(chartAt ℂ q q, r),
        formOf η ⟨chartAt ℂ q, chart_mem_atlas ℂ q⟩ z) = 2 * Real.pi * Complex.I * v q := by
      refine (Finset.eventually_all P).2 fun q hq => ?_
      exact (HasCircleResidue.congr (hv q hq) (mem_nhdsWithin_of_mem_nhds
        (formOf_eventuallyEq η q (mem_chart_target ℂ q)))).mono fun r hr => hr.2
    obtain ⟨r, hr, hr'⟩ := (h1.and h2).exists
    rw [Finset.sum_congr rfl hr', ← Finset.mul_sum] at hr
    exact (mul_eq_zero.1 hr).resolve_left Complex.two_pi_I_ne_zero
  · exact analyticAt_formOf (e' := chartMem (e.1.symm z)) ⟨hz, mem_chart_source ℂ _⟩
      ((h _ hq).congr (formOf_eventuallyEq η _ (mem_chart_target ℂ _)).symm)

/-- **The residue theorem** for a meromorphic one-form. -/
theorem sum_residue_eq_zero_of_isMeromorphicForm {η : X → ℂ} (hη : IsMeromorphicForm η)
    {P : Finset X} (hP : ∀ q ∉ P, residue (chartCoeff η q) (extChartAt 𝓘(ℂ) q q) = 0) :
    ∑ q ∈ P, residue (chartCoeff η q) (extChartAt 𝓘(ℂ) q q) = 0 := by
  classical
  have h1 : {q : X | AnalyticAt ℂ (chartCoeff η q) (extChartAt 𝓘(ℂ) q q)} ∈ codiscrete X := by
    refine mem_codiscrete.2 fun q => disjoint_principal_right.2 ?_
    have hs : (chartAt ℂ q).source ∈ 𝓝[≠] q := mem_nhdsWithin_of_mem_nhds
      ((chartAt ℂ q).open_source.mem_nhds (mem_chart_source ℂ q))
    have h2 : Tendsto (chartAt ℂ q) (𝓝[≠] q) (𝓝[≠] (chartAt ℂ q q)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((chartAt ℂ q).continuousAt (mem_chart_source ℂ q)).mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, hs] with r hr hr' he
      exact hr ((chartAt ℂ q).injOn hr' (mem_chart_source ℂ q) he)
    rw [compl_compl]
    filter_upwards [h2.eventually (hη q).eventually_analyticAt, hs] with r hr hr'
    have hz : (chartAt ℂ r).symm (chartAt ℂ r r) = r :=
      (chartAt ℂ r).left_inv (mem_chart_source ℂ r)
    refine (analyticAt_formOf (e := chartMem r) (e' := chartMem q) (z := chartAt ℂ r r)
      ⟨mem_chart_target ℂ r, ?_⟩ ?_).congr (formOf_eventuallyEq η r (mem_chart_target ℂ r))
    · exact (show (chartAt ℂ r).symm (chartAt ℂ r r) ∈ (chartAt ℂ q).source from hz.symm ▸ hr')
    · have h3 := AnalyticAt.congr hr
        (formOf_eventuallyEq η q ((chartAt ℂ q).map_source hr')).symm
      rwa [← hz] at h3
  have h3 := codiscrete_eq_cofinite (X := X) ▸ h1
  have h4 := sum_residue_eq_zero (η := η) (P := P ∪ (mem_cofinite.1 h3).toFinset)
    (fun q hq => by_contra fun hq' => hq (Finset.mem_union_right _
      ((Set.Finite.mem_toFinset _).2 hq'))) fun q _ => hasCircleResidue_residue (hη q)
  rw [← h4]
  exact Finset.sum_subset Finset.subset_union_left fun q _ hq => hP q hq

end RefinedNotions.TopologicalRecursion
