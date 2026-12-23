/-
The pull-back of smooth forms is continuous in the smooth topology.
-/
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Chart
import Canon.Lemmas.Manifold.DifferentialForm.ChartPullback
import Canon.Lemmas.Manifold.DifferentialForm.PullbackComp
import Canon.Lemmas.Manifold.SmoothFormTopology.FormSpace

/-!
# Continuity of the pull-back of forms

A smooth map between manifolds without boundary pulls smooth forms back continuously for the smooth
topologies.

## Main results

* `Manifold.FormSpace.tendsto_iff_tendstoUniformlyOn`: convergence of forms in charts.
* `Manifold.FormSpace.continuous_pullbackLinear`: **the pull-back of forms is continuous**.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.FormSpace

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] {k : ℕ}

/-- Forms converge exactly when in every chart their derivatives of all orders converge uniformly on
compact sets. -/
theorem tendsto_iff_tendstoUniformlyOn {ι : Type*} {l : Filter ι} {F : ι → FormSpace I X k}
    {η : FormSpace I X k} :
    Tendsto F l (𝓝 η) ↔
      ∀ (x₀ : X) (j : ℕ) (K : Set E), IsCompact K → K ⊆ (extChartAt I x₀).target →
        TendstoUniformlyOn
          (fun i => iteratedFDerivWithin ℝ j (formInChartB I x₀ (F i).1) (extChartAt I x₀).target)
          (iteratedFDerivWithin ℝ j (formInChartB I x₀ η.1) (extChartAt I x₀).target) l K := by
  rw [tendsto_iff]
  simp only [nhds_iInf, nhds_induced, Filter.tendsto_iInf, Filter.tendsto_comap_iff]
  refine forall₂_congr fun x₀ j => ?_
  rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn]
  exact ⟨fun h K hK hKs => h K ⟨hK, hKs⟩, fun h K hK => h K hK.1 hK.2⟩

variable {E' H' Y : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]

omit [IsManifold I ∞ X] [IsManifold J ∞ Y] in
/-- The domain of a continuous map read in two charts is open. -/
theorem isOpen_inter_preimage [I.Boundaryless] {f : X → Y} (hf : Continuous f) (x₀ : X) (y₀ : Y) :
    IsOpen ((extChartAt I x₀).target ∩
      (extChartAt I x₀).symm ⁻¹' (f ⁻¹' (extChartAt J y₀).source)) :=
  (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀)
    ((isOpen_extChartAt_source y₀).preimage hf)

/-- The pull-back along a map, read in charts, is the pull-back along the map read in charts. -/
theorem formInChartB_pullback [I.Boundaryless] {f : X → Y} (hf : ContMDiff I J ∞ f)
    (η : (y : Y) → TangentSpace J y [⋀^Fin k]→L[ℝ] ℝ) {x₀ : X} {y₀ : Y} {z : E}
    (hz : z ∈ (extChartAt I x₀).target ∩
      (extChartAt I x₀).symm ⁻¹' (f ⁻¹' (extChartAt J y₀).source)) :
    formInChartB I x₀ (pullback I J f η) z =
      (formInChartB J y₀ η
        ((extChartAt J y₀ ∘ f ∘ (extChartAt I x₀).symm) z)).compContinuousLinearMap
          (fderiv ℝ (extChartAt J y₀ ∘ f ∘ (extChartAt I x₀).symm) z) := by
  have hu := (isOpen_inter_preimage (I := I) (J := J) hf.continuous x₀ y₀).mem_nhds hz
  have hφ : DifferentiableAt ℝ (extChartAt J y₀ ∘ f ∘ (extChartAt I x₀).symm) z :=
    (((contMDiff_iff.1 hf).2 x₀ y₀).contDiffAt hu).differentiableAt (by simp)
  have hs : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x₀).symm z := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := I) hz.1
    rwa [I.range_eq_univ, mdifferentiableWithinAt_univ] at h
  have h1 := pullback_extChartAt_symm_comp (J := I) (c := x₀) (g := id) (a := z) differentiableAt_id
    (eventually_of_mem hu fun _ h => h.1) (pullback I J f η)
  have h2 := pullback_extChartAt_symm_comp (J := J) (c := y₀) hφ
    (eventually_of_mem hu fun w h => (extChartAt J y₀).map_source h.2) η
  rw [fderiv_id, Function.comp_id] at h1
  refine (h1.symm.trans ?_).trans h2
  rw [pullback_pullback_apply hs (hf.mdifferentiableAt (by simp))]
  refine pullback_congr (eventually_of_mem hu fun w h => ?_) η
  exact ((extChartAt J y₀).left_inv h.2).symm

/-- The pull-back of alternating maps depends smoothly on the linear map. -/
theorem contDiffOn_compContinuousLinearMapCLM [FiniteDimensional ℝ E'] {φ' : E → E →L[ℝ] E'}
    {u : Set E} (hφ : ContDiffOn ℝ ∞ φ' u) :
    ContDiffOn ℝ ∞ (fun z => (ContinuousAlternatingMap.compContinuousLinearMapCLM (φ' z) :
      (E' [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ))) u := by
  have : FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin k => E') ℝ) :=
    FiniteDimensional.of_injective
      (ContinuousMultilinearMap.toMultilinearMapLinear :
        ContinuousMultilinearMap ℝ (fun _ : Fin k => E') ℝ →ₗ[ℝ]
          MultilinearMap ℝ (fun _ : Fin k => E') ℝ)
      ContinuousMultilinearMap.toMultilinearMap_injective
  have : FiniteDimensional ℝ (E' [⋀^Fin k]→L[ℝ] ℝ) := FiniteDimensional.of_injective
    (ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ) (E := E') (F := ℝ)
      (ι := Fin k)).toLinearMap ContinuousAlternatingMap.toContinuousMultilinearMap_injective
  exact contDiffOn_clm_apply.2 fun η =>
    contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      ((contDiffOn_const (c := η)).prodMk hφ)

variable (k) in
/-- The pull-back of the smooth forms of degree `k` along a smooth map. -/
def pullbackLinear {f : X → Y} (hf : ContMDiff I J ∞ f) :
    FormSpace J Y k →ₗ[ℝ] FormSpace I X k where
  toFun η := ⟨pullback I J f η.1, η.2.pullback hf⟩
  map_add' η θ := Subtype.ext (pullback_add f η.1 θ.1)
  map_smul' c η := Subtype.ext (pullback_smul f c η.1)

/-- **The pull-back of forms is continuous** in the smooth topology. -/
theorem continuous_pullbackLinear [I.Boundaryless] [J.Boundaryless] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] {f : X → Y} (hf : ContMDiff I J ∞ f) :
    Continuous (pullbackLinear k hf) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  refine continuous_iff_continuousAt.2 fun η₀ => ?_
  refine tendsto_iff_tendstoUniformlyOn.2 fun x₀ j K hK hKs => ?_
  refine SmoothForms.tendstoUniformlyOn_deriv_iff.2 fun ε hε => ?_
  have hη := tendsto_iff_tendstoUniformlyOn.1 (tendsto_id (x := 𝓝 η₀))
  refine hK.induction_on (p := fun s => ∀ᶠ η : FormSpace J Y k in 𝓝 η₀, ∀ p ∈ s,
    dist (iteratedFDerivWithin ℝ j (formInChartB I x₀ (pullback I J f η₀.1))
        (extChartAt I x₀).target p)
      (iteratedFDerivWithin ℝ j (formInChartB I x₀ (pullback I J f η.1))
        (extChartAt I x₀).target p) < ε)
    (by simp) (fun s s' hs h' => h'.mono fun i hi p hp => hi p (hs hp))
    (fun s s' hs hs' => (hs.and hs').mono fun i hi p hp => hp.elim (hi.1 p) (hi.2 p))
    fun p hp => ?_
  set y₀ : Y := f ((extChartAt I x₀).symm p) with hy₀
  set u : Set E := (extChartAt I x₀).target ∩
    (extChartAt I x₀).symm ⁻¹' (f ⁻¹' (extChartAt J y₀).source) with hu
  set φ : E → E' := extChartAt J y₀ ∘ f ∘ (extChartAt I x₀).symm with hφ
  have huo : IsOpen u := isOpen_inter_preimage hf.continuous x₀ y₀
  have hφu : ContDiffOn ℝ ∞ φ u := (contMDiff_iff.1 hf).2 x₀ y₀
  obtain ⟨ρ, hρ, hρu⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (huo.mem_nhds (show p ∈ u from ⟨hKs hp, mem_extChartAt_source y₀⟩))
  have hmaps : MapsTo φ u (extChartAt J y₀).target := fun z hz => (extChartAt J y₀).map_source hz.2
  have hut : UniqueDiffOn ℝ (extChartAt J y₀).target := (isOpen_extChartAt_target y₀).uniqueDiffOn
  obtain ⟨C, hC, hb⟩ := FloerAnalysis.PathSpace.exists_bound_iteratedFDerivWithin_clm_comp
    (G := E' [⋀^Fin k]→L[ℝ] ℝ) (G' := E [⋀^Fin k]→L[ℝ] ℝ) huo.uniqueDiffOn hut hφu
    (contDiffOn_compContinuousLinearMapCLM (hφu.fderiv_of_isOpen huo (by simp))) hmaps
    (isCompact_closedBall p ρ) hρu j
  have hsmall : C * (ε / (C + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨Metric.closedBall p ρ, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds p hρ), ?_⟩
  filter_upwards [(Finset.range (j + 1)).eventually_all.2 fun i _ =>
    SmoothForms.tendstoUniformlyOn_deriv_iff.1 (hη y₀ i (φ '' Metric.closedBall p ρ)
      ((isCompact_closedBall p ρ).image_of_continuousOn (hφu.continuousOn.mono hρu))
      (image_subset_iff.2 fun z hz => hmaps (hρu hz))) (ε / (C + 1)) (by positivity)] with η h q hq
  have hj : ∀ i : ℕ, ((i : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := fun i => by exact_mod_cast le_top
  have hqu := hρu hq
  have hux : UniqueDiffOn ℝ (extChartAt I x₀).target := (isOpen_extChartAt_target x₀).uniqueDiffOn
  have hset : u = (extChartAt I x₀).target ∩ u := (inter_eq_right.2 fun y hy => hy.1).symm
  have hsub : iteratedFDerivWithin ℝ j
      (fun z => (ContinuousAlternatingMap.compContinuousLinearMapCLM (fderiv ℝ φ z) :
        (E' [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ))
          ((formInChartB J y₀ η₀.1 - formInChartB J y₀ η.1) (φ z))) u q =
      iteratedFDerivWithin ℝ j (formInChartB I x₀ (pullback I J f η₀.1))
          (extChartAt I x₀).target q -
        iteratedFDerivWithin ℝ j (formInChartB I x₀ (pullback I J f η.1))
          (extChartAt I x₀).target q := by
    refine (iteratedFDerivWithin_congr (f := formInChartB I x₀ (pullback I J f η₀.1) -
      formInChartB I x₀ (pullback I J f η.1)) (fun z hz => ?_) hqu j).trans ?_
    · simp only [Pi.sub_apply, map_sub]
      exact congrArg₂ (· - ·) (formInChartB_pullback hf η₀.1 hz).symm
        (formInChartB_pullback hf η.1 hz).symm
    · rw [hset, iteratedFDerivWithin_inter_open huo hqu]
      exact iteratedFDerivWithin_sub_apply ((η₀.2.pullback hf x₀ q hqu.1).of_le (hj j))
        ((η.2.pullback hf x₀ q hqu.1).of_le (hj j)) hux hqu.1
  rw [dist_eq_norm, ← hsub]
  refine (hb _ ((η₀.2 y₀).sub (η.2 y₀)) q hq (ε / (C + 1)) fun i hi => ?_).trans_lt hsmall
  have hd := iteratedFDerivWithin_sub_apply ((η₀.2 y₀ _ (hmaps hqu)).of_le (hj i))
    ((η.2 y₀ _ (hmaps hqu)).of_le (hj i)) hut (hmaps hqu)
  refine le_of_eq_of_le ((congrArg norm hd).trans (dist_eq_norm _ _).symm)
    (h i (Finset.mem_range.2 (Nat.lt_succ_of_le hi)) _ (mem_image_of_mem φ hq)).le

end Manifold.FormSpace

end
