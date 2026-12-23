/-
Linear forms on the smooth functions of coordinates are continuous in the smooth topology.
-/
import Canon.Lemmas.Analysis.SmoothDualOrder
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Chart
import Canon.Lemmas.Manifold.SmoothFormTopology.Functions

/-!
# Forms on functions of coordinates

A linear form on the smooth functions on a vector space which takes smooth families to smooth
functions has finite order.  Its value on a function on a manifold that is read in a chart and cut
off there is therefore continuous in the smooth topology.

## Main results

* `Manifold.eventually_norm_iteratedFDerivWithin_sub_lt`: convergence in the smooth topology is
  uniform convergence of the derivatives in charts.
* `Manifold.tendsto_smoothDual_chart`: the values of the form converge.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] {ι : Type*} {l : Filter ι}
  {f : ι → X → ℝ} {f₀ : X → ℝ}

/-- Functions that converge in the smooth topology converge with all their derivatives, uniformly on
the compact subsets of a chart. -/
theorem eventually_norm_iteratedFDerivWithin_sub_lt (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f i))
    (hf₀ : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₀)
    (h : Tendsto (fun i => functionForm I (f i)) l
      (@nhds _ (smoothFormTopology I X ℝ 0) (functionForm I f₀))) (x₀ : X) (j : ℕ) {L : Set E}
    (hL : IsCompact L) (hLs : L ⊆ (extChartAt I x₀).target) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, ∀ y ∈ L, ‖iteratedFDerivWithin ℝ j
      ((fun z => f i ((extChartAt I x₀).symm z)) - fun z => f₀ ((extChartAt I x₀).symm z))
        (extChartAt I x₀).target y‖ < δ := by
  simp only [nhds_iInf, nhds_induced, Filter.tendsto_iInf, Filter.tendsto_comap_iff] at h
  have h1 := UniformOnFun.tendsto_iff_tendstoUniformlyOn.1 (h x₀ j) L ⟨hL, hLs⟩
  set T := (extChartAt I x₀).target
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_extChartAt_target x₀
  let κ := ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)
  have hg {g : X → ℝ} (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) :
      ContDiffOn ℝ ∞ (fun z => g ((extChartAt I x₀).symm z)) T :=
    contMDiffOn_iff_contDiffOn.1 (hg.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
  have hj : ((j : ℕ∞) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h1 δ hδ] with i hi y hy
  have h2 := hi y hy
  rw [dist_comm, dist_eq_norm] at h2
  refine lt_of_eq_of_lt ?_ h2
  rw [← κ.norm_iteratedFDerivWithin_comp_left _ hT (hLs hy) j]
  refine congrArg norm ?_
  refine Eq.trans ?_ (iteratedFDerivWithin_sub_apply
    ((κ.contDiff.comp_contDiffOn (hg (hf i)) y (hLs hy)).of_le hj)
    ((κ.contDiff.comp_contDiffOn (hg hf₀) y (hLs hy)).of_le hj) hT (hLs hy))
  exact iteratedFDerivWithin_congr (fun z _ => map_sub κ _ _) (hLs hy) j

variable [I.Boundaryless]

/-- A smooth function read in a chart and cut off there is smooth. -/
theorem contDiff_mul_chart {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) (x₀ : X)
    (hs : tsupport θ ⊆ (extChartAt I x₀).target) {g : X → ℝ} (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) :
    ContDiff ℝ ∞ fun y => θ y * g ((extChartAt I x₀).symm y) := by
  have h : ContDiffOn ℝ ∞ (fun z => g ((extChartAt I x₀).symm z)) (extChartAt I x₀).target :=
    contMDiffOn_iff_contDiffOn.1 (hg.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ tsupport θ
  · exact hθ.contDiffAt.mul (h.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds (hs hy)))
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
    simp [hz]

/-- **A linear form that respects smooth families is continuous in the smooth topology**: its values
on functions read in a chart and cut off there converge. -/
theorem tendsto_smoothDual_chart {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ X] [I.Boundaryless] {Λ : (E → ℝ) → ℝ}
    (hΛ : SmoothFamily.IsSmoothDual Λ) {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)
    (x₀ : X) (hs : tsupport θ ⊆ (extChartAt I x₀).target)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f i)) (hf₀ : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₀)
    (h : Tendsto (fun i => functionForm I (f i)) l
      (@nhds _ (smoothFormTopology I X ℝ 0) (functionForm I f₀))) :
    Tendsto (fun i => Λ fun y => θ y * f i ((extChartAt I x₀).symm y)) l
      (𝓝 (Λ fun y => θ y * f₀ ((extChartAt I x₀).symm y))) := by
  set T := (extChartAt I x₀).target
  have hTo : IsOpen T := isOpen_extChartAt_target x₀
  have hg {g : X → ℝ} (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) :
      ContDiffOn ℝ ∞ (fun z => g ((extChartAt I x₀).symm z)) T :=
    contMDiffOn_iff_contDiffOn.1 (hg.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
  obtain ⟨N, B, hB, hb⟩ := hΛ.exists_bound
  choose A hA hAb using fun j : ℕ =>
    FloerAnalysis.PathSpace.exists_bound_iteratedFDerivWithin_clm_comp (G := ℝ) (G' := ℝ)
      hTo.uniqueDiffOn hTo.uniqueDiffOn (f := id) contDiffOn_id
      (Λ := fun q => θ q • ContinuousLinearMap.id ℝ ℝ) (hθ.smul contDiff_const).contDiffOn
      (mapsTo_id T) hc hs j
  let A' := ∑ j ∈ Finset.range (N + 1), A j
  have hA' (j) (hj : j ≤ N) : A j ≤ A' :=
    Finset.single_le_sum (fun i _ => hA i) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  have hA0 : 0 ≤ A' := Finset.sum_nonneg fun i _ => hA i
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hδ : 0 < ε / (B * A' + 1) := by positivity
  filter_upwards [(Finset.range (N + 1)).eventually_all.2 fun j _ =>
    eventually_norm_iteratedFDerivWithin_sub_lt hf hf₀ h x₀ j hc hs hδ] with i hi
  have e : (fun y => θ y * f i ((extChartAt I x₀).symm y)) =
      (fun y => θ y * f₀ ((extChartAt I x₀).symm y)) +
        fun y => θ y * (f i ((extChartAt I x₀).symm y) - f₀ ((extChartAt I x₀).symm y)) := by
    funext y
    simp [mul_sub]
  have hd : ContDiff ℝ ∞ fun y =>
      θ y * (f i ((extChartAt I x₀).symm y) - f₀ ((extChartAt I x₀).symm y)) := by
    simpa only [mul_sub] using
      (contDiff_mul_chart hθ x₀ hs (hf i)).sub (contDiff_mul_chart hθ x₀ hs hf₀)
  rw [e, hΛ.map_add _ _ (contDiff_mul_chart hθ x₀ hs hf₀) hd, Real.dist_eq, add_sub_cancel_left]
  refine (hb _ hd (A' * (ε / (B * A' + 1))) (by positivity) fun j hj y => ?_).trans_lt ?_
  · by_cases hy : y ∈ tsupport θ
    · rw [← iteratedFDerivWithin_of_isOpen j hTo (hs hy)]
      refine (hAb j _ ((hg (hf i)).sub (hg hf₀)) y hy (ε / (B * A' + 1)) fun m hm =>
        (hi m (Finset.mem_range.2 (by omega)) y hy).le).trans ?_
      exact mul_le_mul_of_nonneg_right (hA' j hj) hδ.le
    · have h0 : (fun y => θ y * (f i ((extChartAt I x₀).symm y) -
          f₀ ((extChartAt I x₀).symm y))) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
        simp [hz]
      rw [(h0.iteratedFDeriv ℝ j).eq_of_nhds]
      simp only [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
      positivity
  · rw [← mul_assoc, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith

end Manifold
