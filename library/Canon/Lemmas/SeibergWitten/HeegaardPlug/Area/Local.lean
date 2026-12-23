/-
One-forms of compact support in a chart, their differentials and periods.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Edges
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Area.Forms

/-!
# One-forms of compact support in a chart

* `SeibergWitten.HeegaardPlug.curl_localForm`: the exterior derivative is that of the plane.
* `SeibergWitten.HeegaardPlug.arcIntegral_localForm_eq_zero`: along a curve that is a line in the
  chart there is no period, if the form is exact on the line.
-/

open Filter Set Topology FloerAnalysis.CPT HeegaardFloer
open FurtherProofs.TautFoliation (arcIntegral)
open scoped Manifold ContDiff Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {φ e : OpenPartialHomeomorph S ℂ}
  {K : Set ℂ} {L : ℂ → ℂ →L[ℝ] ℝ}

/-- A one-form of compact support in a chart, read in another chart at a point of the domain. -/
theorem formPullback_localForm_eventuallyEq (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S) {z : ℂ} (hz : z ∈ e.target)
    (hp : e.symm z ∈ φ.source) : formPullback (localForm φ L) e.symm =ᶠ[𝓝 z]
      fun w => (L ((φ ∘ e.symm) w)).comp (fderiv ℝ (φ ∘ e.symm) w) := by
  filter_upwards [(contMDiffAt_chart_symm he hz).continuousAt.preimage_mem_nhds
    (φ.open_source.mem_nhds hp), e.open_target.mem_nhds hz] with w hw hwt
  exact formPullback_localForm hφ ((contMDiffAt_chart_symm he hwt).mdifferentiableAt (by simp)) hw L

/-- A one-form of compact support in a chart, read in another chart at a point off the domain. -/
theorem formPullback_localForm_eventuallyEq_zero [T2Space S] (hK : IsCompact K)
    (hKt : K ⊆ φ.target) (hL0 : ∀ w ∉ K, L w = 0)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S) {z : ℂ} (hz : z ∈ e.target)
    (hp : e.symm z ∉ φ.source) : formPullback (localForm φ L) e.symm =ᶠ[𝓝 z] 0 := by
  filter_upwards [eventually_notMem_image hK hKt (contMDiffAt_chart_symm he hz).continuousAt hp]
    with w hw
  simp [formPullback, localForm_eq_zero hL0 hw]

variable [RiemannSurface S]

/-- A one-form of compact support in a chart is smooth. -/
theorem isSmoothForm_localForm (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S) (hK : IsCompact K)
    (hKt : K ⊆ φ.target) (hL : ContDiff ℝ ∞ L) (hL0 : ∀ w ∉ K, L w = 0) :
    IsSmoothForm (localForm φ L) := by
  intro e he z hz
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hp : e.symm z ∈ φ.source
  · have hT : ContDiffAt ℝ ∞ (φ ∘ e.symm) z :=
      contDiffAt_chart_comp le_rfl hφ (contMDiffAt_chart_symm he hz) hp
    exact ((hL.contDiffAt.comp z hT).clm_comp (hT.fderiv_right (m := ∞)
      (by simp))).congr_of_eventuallyEq (formPullback_localForm_eventuallyEq hφ he hz hp)
  · exact (contDiffAt_const (c := (0 : ℂ →L[ℝ] ℝ))).congr_of_eventuallyEq
      (formPullback_localForm_eventuallyEq_zero hK hKt hL0 he hz hp)

/-- The exterior derivative of a one-form of compact support in a chart. -/
theorem curl_localForm (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S) (hK : IsCompact K)
    (hKt : K ⊆ φ.target) (hL : ContDiff ℝ ∞ L) (hL0 : ∀ w ∉ K, L w = 0) :
    curl (localForm φ L) = localDensity φ (planarCurl L) := by
  funext p
  set e := chartAt ℂ p
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞) p
  have hps : p ∈ e.source := mem_chart_source ℂ p
  have hz := e.map_source hps
  have hep : e.symm (e p) = p := e.left_inv hps
  by_cases hp : p ∈ φ.source
  · have hp' : e.symm (e p) ∈ φ.source := by rwa [hep]
    have hT : ContDiffAt ℝ ∞ (φ ∘ e.symm) (e p) :=
      contDiffAt_chart_comp le_rfl hφ (contMDiffAt_chart_symm he hz) hp'
    have hd := (contMDiffAt_chart_symm he hz).mdifferentiableAt (by simp)
    rw [curl, planarCurl_congr (formPullback_localForm_eventuallyEq hφ he hz hp'),
      planarCurl_comp (hL.differentiable (by simp) _) (hT.of_le (by norm_cast)),
      ← funJac_comp_mapJac hφ hd hp', localDensity, indicator_of_mem hp,
      FloerAnalysis.mapJac_chartAt_symm_self, ContinuousLinearMap.comp_id, Function.comp_apply, hep]
  · rw [curl, planarCurl_of_eventuallyEq_zero (formPullback_localForm_eventuallyEq_zero hK hKt
      hL0 he hz (by rwa [hep])), localDensity, indicator_of_notMem hp]

variable {γ : Circle → S}

omit [RiemannSurface S] in
/-- The derivative of a chart along a closed curve. -/
theorem hasDerivAt_chart_curve (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => γ (Circle.exp θ)) {θ : ℝ}
    (hp : γ (Circle.exp θ) ∈ φ.source) :
    HasDerivAt (fun θ : ℝ => φ (γ (Circle.exp θ)))
      (funJac φ (γ (Circle.exp θ)) (velocity γ (Circle.exp θ))) θ := by
  have h0 : Circle.exp θ * Circle.exp 0 = Circle.exp θ := by rw [Circle.exp_zero, mul_one]
  have hg : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun u : ℝ => γ (Circle.exp θ * Circle.exp u)) 0 := by
    have h := (hγ.comp (contDiff_const.add contDiff_id).contMDiff :
      ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 ((fun θ : ℝ => γ (Circle.exp θ)) ∘ fun u => θ + u))
    simp only [Function.comp_def, Circle.exp_add] at h
    exact h.mdifferentiable one_ne_zero 0
  rw [FloerAnalysis.MOV.velocity_eq_mfderiv hg]
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (γ (Circle.exp θ * Circle.exp 0)) := by
    rw [h0]
    exact mdifferentiableAt_chart hφ hp
  let L : ℝ →L[ℝ] ℂ := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (γ (Circle.exp θ * Circle.exp 0))).comp
    (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun u : ℝ => γ (Circle.exp θ * Circle.exp u)) 0)
  have h2 : HasFDerivAt (φ ∘ fun u : ℝ => γ (Circle.exp θ * Circle.exp u)) L (θ - θ) := by
    rw [sub_self]
    exact hasMFDerivAt_iff_hasFDerivAt.1 (h1.hasMFDerivAt.comp (0 : ℝ) hg.hasMFDerivAt)
  have h3 : L 1 = funJac φ (γ (Circle.exp θ))
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun u : ℝ => γ (Circle.exp θ * Circle.exp u)) 0 (1 : ℝ)) :=
    congrArg (fun s : Circle => funJac φ (γ s)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun u : ℝ => γ (Circle.exp θ * Circle.exp u)) 0 (1 : ℝ))) h0
  rw [← h3]
  refine (h2.hasDerivAt.comp_sub_const θ θ).congr_of_eventuallyEq (.of_forall fun u => ?_)
  simp only [Function.comp_apply, ← Circle.exp_add, add_sub_cancel]

/-- A one-form of compact support in a chart has no period along a closed curve that the chart
takes to the kernel of `l`, if on this kernel the form is the differential of a function `P` of
compact support. -/
theorem arcIntegral_localForm_eq_zero (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => γ (Circle.exp θ)) {K : Set ℂ} (hK : IsCompact K)
    (hKt : K ⊆ φ.target) {L : ℂ → ℂ →L[ℝ] ℝ} (hL : ContDiff ℝ ∞ L) (hL0 : ∀ w ∉ K, L w = 0)
    {P : ℂ → ℝ} (hP : Differentiable ℝ P) (hP0 : ∀ w ∉ K, P w = 0) {l : ℂ →L[ℝ] ℝ}
    (hl : ∀ p ∈ φ.source, p ∈ range γ → l (φ p) = 0 ∧
      ∀ v, l v = 0 → L (φ p) v = fderiv ℝ P (φ p) v) :
    arcIntegral γ (toForm (localForm φ L)) 0 (2 * π) = 0 := by
  set F : S → ℝ := φ.source.indicator fun p => P (φ p) with hF
  have hF0 : ∀ p ∉ φ.symm '' K, F p = 0 := fun p hp => by
    by_cases hps : p ∈ φ.source
    · rw [hF, indicator_of_mem hps, hP0 _ fun h => hp ⟨_, h, φ.left_inv hps⟩]
    · rw [hF, indicator_of_notMem hps]
  have hd : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => F (γ (Circle.exp θ)))
      (localForm φ L (γ (Circle.exp θ)) (velocity γ (Circle.exp θ))) θ := by
    intro θ
    have hc := hγ.continuous.continuousAt (x := θ)
    by_cases hp : γ (Circle.exp θ) ∈ φ.source
    · have h1 := hasDerivAt_chart_curve hφ hγ hp
      have hs := hc.preimage_mem_nhds (φ.open_source.mem_nhds hp)
      have h2 : l (funJac φ (γ (Circle.exp θ)) (velocity γ (Circle.exp θ))) = 0 := by
        have h3 := l.hasFDerivAt.comp_hasDerivAt θ h1
        refine h3.unique ((hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq ?_)
        filter_upwards [hs] with u hu using (hl _ hu ⟨_, rfl⟩).1
      rw [localForm, indicator_of_mem hp, ContinuousLinearMap.comp_apply,
        (hl _ hp ⟨_, rfl⟩).2 _ h2]
      refine ((hP _).hasFDerivAt.comp_hasDerivAt θ h1).congr_of_eventuallyEq ?_
      filter_upwards [hs] with u hu using
        indicator_of_mem (s := φ.source) hu fun p : S => P (φ p)
    · rw [localForm, indicator_of_notMem hp]
      refine (hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq ?_
      have hKc : IsClosed (φ.symm '' K) :=
        (hK.image_of_continuousOn (φ.continuousOn_symm.mono hKt)).isClosed
      have hn : γ (Circle.exp θ) ∉ φ.symm '' K := fun ⟨w, hw, h⟩ =>
        hp (h ▸ φ.map_target (hKt hw))
      filter_upwards [hc.preimage_mem_nhds (hKc.isOpen_compl.mem_nhds hn)] with u hu
      exact hF0 _ hu
  have hs := isSmoothForm_toForm (isSmoothForm_localForm hφ hK hKt hL hL0)
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * π)
    (fun θ _ => hd θ) ((FurtherProofs.TautFoliation.continuous_velocity hγ
      hs).intervalIntegrable _ _)
  refine h1.trans ?_
  rw [Circle.exp_two_pi, Circle.exp_zero, sub_self]

end SeibergWitten.HeegaardPlug
