/-
A form of top degree with small support and non-zero integral.
-/
import Canon.Lemmas.Manifold.Integral.Basic
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.Integral.SupportParametrization
import Canon.Lemmas.Manifold.LocalCohomology.ChartForm
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Bump forms

* `Manifold.LocalCohomology.exists_integral_ne_zero`: near an interior point of a compact oriented
  manifold there is a form of top degree with compact support, inside the interior of a given
  neighbourhood, and non-zero integral.
-/

open Set Filter Module MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.LocalCohomology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

open Classical in
/-- Near an interior point there is a form of top degree with small compact support in the
interior and non-zero integral. -/
theorem exists_integral_ne_zero (o : Orientation I M) {k : ℕ} (hk : k = finrank ℝ E) {V : Set M}
    (hV : IsOpen V) {c : M} (hcV : c ∈ V)
    (hci : extChartAt I c c ∈ interior (extChartAt I c).target) :
    ∃ (θ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (K : Set M),
      IsSmoothForm I θ ∧ IsCompact K ∧ K ⊆ V ∧ (∀ x ∈ K, I.IsInteriorPoint x) ∧
      (∀ x ∉ K, θ x = 0) ∧ integral I o θ ≠ 0 := by
  set e := extChartAt I c
  set s₀ : ℝ := frameSign (o.toFun c) (chartFrame I c c)
  set z₀ := e c
  have hsymm : ContinuousAt e.symm z₀ := continuousAt_extChartAt_symm (I := I) c
  have hgood : ∀ᶠ z in 𝓝 z₀, z ∈ interior e.target ∧ e.symm z ∈ V ∧
      frameSign (o.toFun (e.symm z)) (chartFrame I c (e.symm z)) = s₀ := by
    have h0 : e.symm z₀ = c := extChartAt_to_inv c
    refine Filter.Eventually.and (isOpen_interior.mem_nhds hci) ?_
    have h : ∀ᶠ x in 𝓝 c, x ∈ V ∧ frameSign (o.toFun x) (chartFrame I c x) = s₀ :=
      Filter.Eventually.and (hV.mem_nhds hcV)
        (frameSign_chartFrame_eventuallyEq I o (mem_extChartAt_source c))
    have h' := hsymm.tendsto
    rw [h0] at h'
    exact h'.eventually h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hgood
  let f : ContDiffBump z₀ := ⟨ε / 4, ε / 2, by linarith, by linarith⟩
  have hfε : Metric.closedBall z₀ (ε / 2) ⊆ Metric.ball z₀ ε :=
    Metric.closedBall_subset_ball (by linarith)
  set b := finBasis ℝ E
  have hdet : Continuous (b.reindex (finCongr hk.symm)).det := by
    simp only [funext fun v => (b.reindex (finCongr hk.symm)).det_apply v]
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    simp only [Basis.toMatrix_apply]
    exact ((b.reindex (finCongr hk.symm)).coord i).continuous_of_finiteDimensional.comp
      (continuous_apply j)
  set ω₀ : E [⋀^Fin k]→L[ℝ] ℝ :=
    ⟨⟨(b.reindex (finCongr hk.symm)).det.toMultilinearMap, hdet⟩,
      (b.reindex (finCongr hk.symm)).det.map_eq_zero_of_eq'⟩
  set β : E → E [⋀^Fin k]→L[ℝ] ℝ := fun z => f z • ω₀
  set C : Set E := Metric.closedBall z₀ (ε / 2)
  set K : Set M := e.symm '' C
  have hCt : C ⊆ interior e.target := fun z hz => (hball z (hfε hz)).1
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    ((continuousOn_extChartAt_symm c).mono (hCt.trans interior_subset))
  set θ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ :=
    fun x => if x ∈ e.source then chartForm I c β x else 0
  have h0 : ∀ x ∉ K, θ x = 0 := fun x hx => by
    show (if x ∈ e.source then chartForm I c β x else 0) = 0
    split_ifs with hs
    · have hz : e x ∉ C := fun h => hx ⟨_, h, e.left_inv hs⟩
      have hf : f (e x) = 0 :=
        f.zero_of_le_dist (not_le.1 fun h => hz (Metric.mem_closedBall.2 h)).le
      refine ContinuousAlternatingMap.ext fun v => ?_
      show f (e x) • ω₀ _ = 0
      rw [hf, zero_smul]
    · rfl
  have hθs : IsSmoothForm I θ := isSmoothForm_of_forall_contDiffWithinAt fun x => by
    by_cases hx : x ∈ e.source
    · have heq := formInChart_eventuallyEq_of_eventuallyEq (η := θ) (η' := chartForm I c β) x
        (mem_extChartAt_target x) (by
          rw [extChartAt_to_inv]
          exact eventually_of_mem ((isOpen_extChartAt_source c).mem_nhds hx) fun y hy => if_pos hy)
      refine ContDiffWithinAt.congr_of_eventuallyEq (contDiffWithinAt_chartForm hx ?_) heq
        (heq.self_of_nhdsWithin (mem_range_self _))
      exact (f.contDiff.smul contDiff_const).contDiffWithinAt
    · have hxK : x ∉ K := fun h => hx (by
        obtain ⟨z, hz, rfl⟩ := h
        exact e.map_target (interior_subset (hCt hz)))
      have heq := formInChart_eventuallyEq_of_eventuallyEq (η := θ)
        (η' := (0 : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)) x (mem_extChartAt_target x) (by
          rw [extChartAt_to_inv]
          exact eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hxK) h0)
      refine ContDiffWithinAt.congr_of_eventuallyEq ?_ heq
        (heq.self_of_nhdsWithin (mem_range_self _))
      rw [formInChart_zero]
      exact contDiffWithinAt_const
  refine ⟨θ, K, hθs, hK, ?_, ?_, h0, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hball z (hfε hz)).2.1
  · rintro _ ⟨z, hz, rfl⟩
    refine (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas H c)
      (by rw [← extChartAt_source I c]; exact e.map_target (interior_subset (hCt hz)))).2 ?_
    show e (e.symm z) ∈ interior e.target
    rw [e.right_inv (interior_subset (hCt hz))]
    exact hCt hz
  set U := Metric.ball z₀ ε
  have hUt : ∀ z ∈ U, z ∈ e.target := fun z hz => interior_subset (hball z hz).1
  have hrange : ∀ z ∈ U, range I ∈ 𝓝 z := fun z hz =>
    mem_of_superset (mem_interior_iff_mem_nhds.1 (hball z hz).1) (extChartAt_target_subset_range c)
  have hg : ∀ z ∈ U, MDifferentiableAt 𝓘(ℝ, E) I e.symm z :=
    fun z hz => (mdifferentiableWithinAt_extChartAt_symm (hUt z hz)).mdifferentiableAt (hrange z hz)
  have hDg : ∀ z ∈ U, mfderiv 𝓘(ℝ, E) I e.symm z =
      tangentCoordChange I c (e.symm z) (e.symm z) := fun z hz => by
    have h := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := I)
      (show e.symm z ∈ (chartAt H c).source by
        rw [← extChartAt_source I c]; exact e.map_target (hUt z hz))
    rw [e.right_inv (hUt z hz)] at h
    rw [← h, mfderivWithin_of_mem_nhds (hrange z hz)]
  rw [integral_eq_setIntegral_of_null I o hθs.continuousInCharts hk b
    measurableSet_ball hg (e.symm.injOn.mono hUt) fun x => ?_]
  swap
  · refine measure_mono_null (fun y hy => ?_) measure_empty
    refine hy.2.2 ?_
    obtain ⟨z, hz, hzy⟩ : (extChartAt I x).symm y ∈ K := by
      by_contra h
      exact hy.2.1 (h0 _ h)
    exact ⟨z, hfε hz, hzy⟩
  rw [setIntegral_congr_fun measurableSet_ball (g := fun z => s₀ * f z) fun z hz => ?_,
    integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_]
  · refine mul_ne_zero ?_ f.integral_pos.ne'
    simp only [s₀, frameSign]
    split_ifs <;> norm_num
  · exact f.zero_of_le_dist (by
      have : ε ≤ dist z z₀ := not_lt.1 fun h => hz h
      show ε / 2 ≤ dist z z₀
      linarith)
  · simp only [hDg z hz]
    show frameSign (o.toFun (e.symm z)) (chartFrame I c (e.symm z)) * _ = s₀ * f z
    rw [(hball z hz).2.2]
    congr 1
    have hθc : θ (e.symm z) = chartForm I c β (e.symm z) := if_pos (e.map_target (hUt z hz))
    rw [hθc]
    have h := congrArg (fun a => a (fun i => b (Fin.cast hk i)))
      (formInChartB_chartForm c β (hUt z hz))
    rw [formInChart_apply] at h
    refine h.trans ?_
    show f z • (b.reindex (finCongr hk.symm)).det (fun i => b (Fin.cast hk i)) = f z
    have hb : (fun i => b (Fin.cast hk i)) = ⇑(b.reindex (finCongr hk.symm)) :=
      funext fun i => by simp
    rw [hb, Basis.det_self, smul_eq_mul, mul_one]

end Manifold.LocalCohomology
