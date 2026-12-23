/-
Lemmas only: the boundaries of the curves near a hyperbolic crossing curve.
-/
import Canon.Lemmas.SkeinCount.Bands.Near
import Canon.Lemmas.SkeinCount.Walls.FramingChange.Cores
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.Profile
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.Reference
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.Systems

/-!
# Boundaries near a hyperbolic crossing curve

A nearby lift of a time is a family of lifts to the cover of boundary loops of the curve near the
crossing curve, close to the reference lifts with derivatives.  They exist at all times near the
crossing, so what holds along the filter of the nearby lifts holds at these times.  In the windows
they run along the two lines of the chart at the heights of the branches.

## Main definitions

* `SkeinsOnBranes.HyperbolicData.Reference.IsNearby`,
  `SkeinsOnBranes.HyperbolicData.Reference.nearby`: nearby lifts and their filter.

## Main results

* `SkeinsOnBranes.HyperbolicData.Reference.exists_of_eventually_nearby`: transfer to the times.
* `SkeinsOnBranes.HyperbolicData.Reference.eventually_window`: the lines in the windows.
* `SkeinsOnBranes.HyperbolicData.Reference.eventually_isBandGerm`: with the vector field they give
  the class of the framed boundary.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Topology Skein SkeinStructure.CrossingWindow Manifold
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

open Hyperbolic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
  {S : WeightedScheme B} {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}
  {d : HyperbolicData S γ t₀ c}

namespace HyperbolicData

/-- The lift of the chart at the crossing has injective derivative. -/
theorem injective_fderiv_liftNear_chart (d : HyperbolicData S γ t₀ c) {p₀ : ℝ × ℂ}
    (hdom : B.map (S.time (γ t₀)) (SolidTorus.cover p₀) ∈ d.dom t₀) :
    Function.Injective (fderiv ℝ (fun q => liftNear p₀ (d.chart t₀ q))
      (d.coords t₀ (SolidTorus.cover p₀))) := by
  set q₀ := d.coords t₀ (SolidTorus.cover p₀)
  set g := fun q => liftNear p₀ (d.chart t₀ q) with hg
  have hchart : d.chart t₀ q₀ = SolidTorus.cover p₀ := chart_coords d.mem_times hdom
  let k : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun p => d.coords t₀ (SolidTorus.cover p)
  have hgd : DifferentiableAt ℝ g q₀ :=
    ((contMDiffAt_liftNear contMDiffAt_const
      (HyperbolicData.contMDiff_chart d.mem_times).contMDiffAt
      (hchart.symm ▸ mem_nearPairs p₀)).mdifferentiableAt (by simp)).differentiableAt
  have hgq : g q₀ = p₀ := by simp only [hg, hchart, liftNear_cover]
  have h1 : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (d.coords t₀)
      (SolidTorus.cover p₀) := contMDiffAt_coords d.mem_times hdom
  have hk : DifferentiableAt ℝ k (g q₀) := by
    rw [hgq]
    exact ((h1.comp p₀ SolidTorus.contMDiff_cover.contMDiffAt).mdifferentiableAt
      (by simp)).differentiableAt
  have e : k ∘ g = id := funext fun q => by
    show d.coords t₀ (SolidTorus.cover (liftNear p₀ _)) = q
    rw [cover_liftNear, coords_chart d.mem_times]
  have hc := fderiv_comp q₀ hk hgd
  rw [e, fderiv_id] at hc
  intro v w hvw
  have := congrArg (fderiv ℝ k (g q₀)) hvw
  rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← hc] at this

/-- Where curves in the cover converge to one in the chart, so do their coordinates. -/
theorem tendsto_coords_value (d : HyperbolicData S γ t₀ c) {Λ : Type*} {l : Filter Λ} {τ : Λ → ℝ}
    (hτ : Tendsto τ l (𝓝[d.times] t₀)) (hγ : Continuous γ) {f : Λ → ℝ → ℝ × ℂ} {p₀ : ℝ × ℂ}
    {θ₀ : ℝ} (hval : Tendsto (fun q : Λ × ℝ => f q.1 q.2) (l ×ˢ 𝓝 θ₀) (𝓝 p₀))
    (hdom : B.map (S.time (γ t₀)) (SolidTorus.cover p₀) ∈ d.dom t₀) :
    (∀ᶠ q : Λ × ℝ in l ×ˢ 𝓝 θ₀, τ q.1 ∈ d.times ∧
      B.map (S.time (γ (τ q.1))) (SolidTorus.cover (f q.1 q.2)) ∈ d.dom (τ q.1)) ∧
    Tendsto (fun q : Λ × ℝ => d.coords (τ q.1) (SolidTorus.cover (f q.1 q.2))) (l ×ˢ 𝓝 θ₀)
      (𝓝 (d.coords t₀ (SolidTorus.cover p₀))) := by
  have hsc : Continuous fun t => S.time (γ t) := S.continuous_time.comp hγ
  have hτ' : Tendsto (fun q : Λ × ℝ => τ q.1) (l ×ˢ 𝓝 θ₀) (𝓝[d.times] t₀) := hτ.comp tendsto_fst
  have hpair : Tendsto (fun q : Λ × ℝ => (τ q.1, SolidTorus.cover (f q.1 q.2))) (l ×ˢ 𝓝 θ₀)
      (𝓝[d.times] t₀ ×ˢ 𝓝 (SolidTorus.cover p₀)) :=
    hτ'.prodMk ((SolidTorus.contMDiff_cover.continuous.tendsto _).comp hval)
  obtain ⟨U, hU, hUev⟩ := ChartFamily.eventually_mem d.isOpen_region d.mem_dom_iff d.mem_times hdom
  have hin : ∀ᶠ q : Λ × ℝ in l ×ˢ 𝓝 θ₀, τ q.1 ∈ d.times ∧
      B.map (S.time (γ (τ q.1))) (SolidTorus.cover (f q.1 q.2)) ∈ d.dom (τ q.1) := by
    have h1 : Tendsto (fun q : Λ × ℝ => B.map (S.time (γ (τ q.1))) (SolidTorus.cover (f q.1 q.2)))
        (l ×ˢ 𝓝 θ₀) (𝓝 (B.map (S.time (γ t₀)) (SolidTorus.cover p₀))) := by
      have h2 : Continuous fun p : ℝ × (Circle × ℂ) => B.map (S.time (γ p.1)) p.2 :=
        B.contMDiff_map.continuous.comp ((hsc.comp continuous_fst).prodMk continuous_snd)
      refine (h2.tendsto (t₀, SolidTorus.cover p₀)).comp (hpair.mono_right ?_)
      exact (Filter.prod_mono nhdsWithin_le_nhds le_rfl).trans nhds_prod_eq.ge
    filter_upwards [hτ'.eventually hUev, h1.eventually hU] with q hq hq'
    exact ⟨hq.1, hq.2 _ hq'⟩
  refine ⟨hin, ?_⟩
  exact (modelEquiv.symm.continuous.tendsto _).comp ((ChartFamily.tendstoC1At_lagrangianCoord
      (τ := fun t => S.time (γ t)) d.isOpen_region d.mem_dom_iff d.continuousOn_coord
      d.isAdaptedChart hsc.continuousWithinAt d.mem_times hdom).tendsto.comp hpair)

/-- **Convergence in the coordinates.**  Where curves in the cover converge with their derivatives
to one in the chart, so do their coordinates. -/
theorem tendsto_coords (d : HyperbolicData S γ t₀ c) {Λ : Type*} {l : Filter Λ} {τ : Λ → ℝ}
    (hτ : Tendsto τ l (𝓝[d.times] t₀)) (hγ : Continuous γ) {f : Λ → ℝ → ℝ × ℂ} {f₀ : ℝ → ℝ × ℂ}
    {θ₀ : ℝ} (hf₀ : ContDiff ℝ ∞ f₀) (hf : ∀ᶠ a in l, ContDiff ℝ ∞ (f a))
    (hlim : Tendsto (fun q : Λ × ℝ => (f q.1 q.2, deriv (f q.1) q.2)) (l ×ˢ 𝓝 θ₀)
      (𝓝 (f₀ θ₀, deriv f₀ θ₀)))
    (hdom : B.map (S.time (γ t₀)) (SolidTorus.cover (f₀ θ₀)) ∈ d.dom t₀) :
    (∀ᶠ q : Λ × ℝ in l ×ˢ 𝓝 θ₀,
      B.map (S.time (γ (τ q.1))) (SolidTorus.cover (f q.1 q.2)) ∈ d.dom (τ q.1)) ∧
    Tendsto (fun q : Λ × ℝ => (d.coords (τ q.1) (SolidTorus.cover (f q.1 q.2)),
        deriv (fun θ => d.coords (τ q.1) (SolidTorus.cover (f q.1 θ))) q.2)) (l ×ˢ 𝓝 θ₀)
      (𝓝 (d.coords t₀ (SolidTorus.cover (f₀ θ₀)),
        deriv (fun θ => d.coords t₀ (SolidTorus.cover (f₀ θ))) θ₀)) := by
  set p₀ := f₀ θ₀ with hp₀
  set q₀ := d.coords t₀ (SolidTorus.cover p₀) with hq₀
  have hchart : SolidTorus.cover p₀ = d.chart t₀ q₀ := (chart_coords d.mem_times hdom).symm
  have hsc : Continuous fun t => S.time (γ t) := S.continuous_time.comp hγ
  have hval := hlim.fst_nhds
  have hτ' : Tendsto (fun q : Λ × ℝ => τ q.1) (l ×ˢ 𝓝 θ₀) (𝓝[d.times] t₀) := hτ.comp tendsto_fst
  obtain ⟨hin, hqt⟩ := d.tendsto_coords_value hτ hγ hval hdom
  refine ⟨hin.mono fun q hq => hq.2, ?_⟩
  refine hqt.prodMk_nhds ?_
  -- the lifts of the chart
  let g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ × ℂ := fun t q => liftNear p₀ (d.chart t q)
  let h : Λ → ℝ → EuclideanSpace ℝ (Fin 3) := fun a θ =>
    d.coords (τ a) (SolidTorus.cover (f a θ))
  let h₀ : ℝ → EuclideanSpace ℝ (Fin 3) := fun θ => d.coords t₀ (SolidTorus.cover (f₀ θ))
  have hg := d.tendsto_liftNear_chart hγ hchart
  have hgd : ∀ {t : ℝ} {q : EuclideanSpace ℝ (Fin 3)}, t ∈ d.times →
      (p₀, d.chart t q) ∈ nearPairs → DifferentiableAt ℝ (g t) q := fun ht hn =>
    ((contMDiffAt_liftNear contMDiffAt_const
      (HyperbolicData.contMDiff_chart ht).contMDiffAt hn).mdifferentiableAt
        (by simp)).differentiableAt
  have hhd : ∀ {t : ℝ} {F : ℝ → ℝ × ℂ} {θ : ℝ}, t ∈ d.times → ContDiff ℝ ∞ F →
      B.map (S.time (γ t)) (SolidTorus.cover (F θ)) ∈ d.dom t →
      DifferentiableAt ℝ (fun x => d.coords t (SolidTorus.cover (F x))) θ :=
      fun {t F θ} ht hF hm => by
    have h1 : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (d.coords t)
        (SolidTorus.cover (F θ)) := contMDiffAt_coords ht hm
    exact ((h1.comp θ (SolidTorus.contMDiff_cover.contMDiffAt.comp θ
      hF.contMDiff.contMDiffAt)).mdifferentiableAt (by simp)).differentiableAt
  have hh₀ : DifferentiableAt ℝ h₀ θ₀ := hhd d.mem_times hf₀ hdom
  have hg₀ : DifferentiableAt ℝ (g t₀) q₀ := hgd d.mem_times (hchart ▸ mem_nearPairs p₀)
  -- the lift inverts the coordinates
  have hinv : ∀ (t : ℝ) (F : ℝ → ℝ × ℂ) (θ : ℝ), t ∈ d.times → ContDiff ℝ ∞ F →
      B.map (S.time (γ t)) (SolidTorus.cover (F θ)) ∈ d.dom t → |(F θ).1 - p₀.1| < Real.pi →
      g t ∘ (fun x => d.coords t (SolidTorus.cover (F x))) =ᶠ[𝓝 θ] F := by
    intro t F θ ht hF hm hlt
    have hc : ContinuousAt (fun x => B.map (S.time (γ t)) (SolidTorus.cover (F x))) θ :=
      ((B.isLagrangian _).1.contMDiff.continuous.comp
        (SolidTorus.contMDiff_cover.continuous.comp hF.continuous)).continuousAt
    filter_upwards [hc.preimage_mem_nhds ((d.isAdaptedChart t ht).1.mem_nhds hm),
      ((hF.continuous.fst.sub continuous_const).abs.continuousAt).eventually_lt continuousAt_const
        hlt] with x hx hx'
    show liftNear p₀ (d.chart t (d.coords t (SolidTorus.cover (F x)))) = F x
    rw [chart_coords ht hx]
    exact liftNear_eq rfl hx'
  -- the derivative of the lift of the chart is injective
  have hD : Function.Injective (fderiv ℝ (g t₀) q₀) := d.injective_fderiv_liftNear_chart hdom
  have hcomp : (fderiv ℝ (g t₀) q₀).comp (fderiv ℝ h₀ θ₀) = fderiv ℝ f₀ θ₀ := by
    rw [← (hinv t₀ f₀ θ₀ d.mem_times hf₀ hdom
      (by simpa [hp₀] using Real.pi_pos)).fderiv_eq]
    exact (fderiv_comp θ₀ hg₀ hh₀).symm
  have hfin : Tendsto (fun q : Λ × ℝ => fderiv ℝ (h q.1) q.2) (l ×ˢ 𝓝 θ₀)
      (𝓝 (fderiv ℝ h₀ θ₀)) := by
    have hz : Tendsto (fun q : Λ × ℝ => (τ q.1, h q.1 q.2)) (l ×ˢ 𝓝 θ₀)
        (𝓝[d.times] t₀ ×ˢ 𝓝 q₀) := hτ'.prodMk hqt
    have hgev : ∀ᶠ q : Λ × ℝ in l ×ˢ 𝓝 θ₀, DifferentiableAt ℝ (g (τ q.1)) (h q.1 q.2) := by
      filter_upwards [hin, ((tendsto_const_nhds (x := p₀)).prodMk_nhds
        (hchart ▸ d.tendsto_chart hγ q₀)).comp hz |>.eventually
          (isOpen_nearPairs.mem_nhds (mem_nearPairs p₀))] with q hq hq'
      exact hgd hq.1 hq'
    have hfd : ∀ᶠ q : Λ × ℝ in l ×ˢ 𝓝 θ₀, DifferentiableAt ℝ (h q.1) q.2 := by
      filter_upwards [hin, hf.prod_inl (𝓝 θ₀)] with q hq hq'
      exact hhd hq.1 hq' hq.2
    have hgt : Tendsto (fun q : Λ × ℝ => fderiv ℝ (g (τ q.1)) (h q.1 q.2)) (l ×ˢ 𝓝 θ₀)
        (𝓝 (fderiv ℝ (g t₀) q₀)) :=
      (by
        have h1 := hg.snd_nhds.comp hz
        simp only [Function.comp_def] at h1
        exact h1)
    refine tendsto_fderiv_of_comp (g := fun q : Λ × ℝ => g (τ q.1))
      (f := fun q => h q.1) (x := fun q => q.2) hD hgev hfd hgt ?_
    rw [hcomp]
    have hd : Tendsto (fun q : Λ × ℝ => fderiv ℝ (f q.1) q.2) (l ×ˢ 𝓝 θ₀)
        (𝓝 (fderiv ℝ f₀ θ₀)) := by
      have e : ∀ F : ℝ → ℝ × ℂ, ∀ x, fderiv ℝ F x =
          ContinuousLinearMap.smulRightL ℝ ℝ (ℝ × ℂ) (1 : ℝ →L[ℝ] ℝ) (deriv F x) := fun F x => by
        rw [← toSpanSingleton_deriv]
        refine ContinuousLinearMap.ext_ring ?_
        simp [ContinuousLinearMap.smulRightL_apply_apply]
      simp only [e]
      exact ((ContinuousLinearMap.smulRightL ℝ ℝ (ℝ × ℂ) (1 : ℝ →L[ℝ] ℝ)).continuous.tendsto _).comp
        hlim.snd_nhds
    refine hd.congr' ?_
    have hlt : ∀ᶠ q : Λ × ℝ in l ×ˢ 𝓝 θ₀, |(f q.1 q.2).1 - p₀.1| < Real.pi := by
      have := hval.fst_nhds.eventually (Metric.ball_mem_nhds p₀.1 Real.pi_pos)
      filter_upwards [this] with q hq
      simpa [Real.dist_eq] using hq
    filter_upwards [hin, hf.prod_inl (𝓝 θ₀), hlt] with q hq hq' hql
    exact (hinv _ _ _ hq.1 hq' hq.2 hql).fderiv_eq.symm
  have hev := ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) (1 : ℝ)).continuous.tendsto
    _).comp hfin
  simpa [Function.comp_def, h, h₀, fderiv_apply_one_eq_deriv] using hev

namespace Reference


/-- Lifts of boundary loops of the curve of the time `t` near the crossing curve which are, with
their derivatives, `ε`-close to the reference lifts. -/
structure IsNearby (R : d.Reference) (t : ℝ) (a : Fin R.count → ℝ → ℝ × ℂ) (ε : ℝ) : Prop where
  contDiff : ∀ k, ContDiff ℝ ∞ (a k)
  periodic : ∀ k θ, a k (θ + 1) - a k θ ∈ SolidTorus.deck
  exists_loops : ∃ ℓ : Fin R.count → ℝ → (S.curve (d.curveAt t)).carrier, IsBoundaryLoops ℓ ∧
    ∀ k θ, B.map (S.time (γ t)) (SolidTorus.cover (a k θ)) =
      (S.curve (d.curveAt t)).toFun (ℓ k θ)
  close : ∀ k θ, ‖a k θ - R.core k θ‖ < ε ∧ ‖deriv (a k) θ - deriv (R.core k) θ‖ < ε

/-- The filter of the nearby lifts at the times other than that of the crossing. -/
def nearby (R : d.Reference) : Filter (ℝ × (Fin R.count → ℝ → ℝ × ℂ)) :=
  (𝓝[d.times \ {t₀}] t₀ ×ˢ ⊤) ⊓ ⨅ ε ∈ Ioi (0 : ℝ), 𝓟 {q | R.IsNearby q.1 q.2 ε}

variable (R : d.Reference)

/-- The nearby lifts are eventually as close as wished. -/
theorem eventually_isNearby {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in R.nearby, R.IsNearby q.1 q.2 ε :=
  mem_inf_of_right (mem_iInf_of_mem ε (mem_iInf_of_mem hε (mem_principal_self _)))

/-- The times of the nearby lifts tend to that of the crossing. -/
theorem tendsto_fst_nearby : Tendsto Prod.fst R.nearby (𝓝[d.times \ {t₀}] t₀) :=
  tendsto_fst.mono_left inf_le_left

/-- The times of the nearby lifts are times of the data other than that of the crossing. -/
theorem eventually_times : ∀ᶠ q in R.nearby, q.1 ∈ d.times ∧ d.param q.1 ≠ 0 := by
  filter_upwards [R.tendsto_fst_nearby self_mem_nhdsWithin] with q hq
  refine ⟨hq.1, fun h0 => hq.2 ?_⟩
  exact (d.param_mono.elim StrictMonoOn.injOn StrictAntiOn.injOn) hq.1 d.mem_times
    (h0.trans d.param_zero.symm)

/-- The times of the lifts converge to that of the crossing in the brane. -/
theorem tendsto_time (hγ : Continuous γ) :
    Tendsto (fun q : ℝ × (Fin R.count → ℝ → ℝ × ℂ) => S.time (γ q.1)) R.nearby
      (𝓝 (S.time (γ t₀))) :=
  (((S.continuous_time.comp hγ).tendsto t₀).mono_left nhdsWithin_le_nhds).comp
    R.tendsto_fst_nearby

/-- The lifts converge with their derivatives. -/
theorem tendsto_nearby (k : Fin R.count) (θ₀ : ℝ) :
    Tendsto (fun q : (ℝ × (Fin R.count → ℝ → ℝ × ℂ)) × ℝ => (q.1.2 k q.2, deriv (q.1.2 k) q.2))
      (R.nearby ×ˢ 𝓝 θ₀) (𝓝 (R.core k θ₀, deriv (R.core k) θ₀)) := by
  have h0 : Tendsto (fun θ => (R.core k θ, deriv (R.core k) θ)) (𝓝 θ₀)
      (𝓝 (R.core k θ₀, deriv (R.core k) θ₀)) :=
    ((R.contDiff_core k).continuous.prodMk
      ((R.contDiff_core k).continuous_deriv (by simp))).tendsto θ₀
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [(R.eventually_isNearby (half_pos hε)).prod_inl (𝓝 θ₀),
    (Metric.tendsto_nhds.1 h0 (ε / 2) (half_pos hε)).prod_inr R.nearby] with q hq hθ
  refine (dist_triangle _ (R.core k q.2, deriv (R.core k) q.2) _).trans_lt ?_
  have : dist (q.1.2 k q.2, deriv (q.1.2 k) q.2) (R.core k q.2, deriv (R.core k) q.2) < ε / 2 := by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_lt (hq.close k q.2).1 (hq.close k q.2).2
  linarith

variable [T2Space X] in
/-- At the times near the crossing there are nearby lifts, as close as wished. -/
theorem eventually_exists_isNearby (hγ : Continuous γ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[d.times \ {t₀}] t₀, ∃ a, R.IsNearby t a ε := by
  set u := S.curve c
  set U := u.toFun ⁻¹' (∅ : Set X)ᶜ
  obtain ⟨ps, hps, pf, hpf, hP⟩ := eventually_prod_iff.1 (eventually_all.2 fun k =>
    u.eventually_exists_lift (B := B) (R := U) (V := fun _ => (0 : ℝ)) (R.isBoundaryLoops.1 k).1
      (fun θ => ((R.isBoundaryLoops.1 k).2 θ).1) (fun _ => notMem_empty _) (R.contDiff_core k)
      (R.map_core k) continuous_const (fun _ _ _ _ => rfl) (lt_min hε one_pos))
  have hrep := S.hasCurveTopology.eventually_exists_reparam c isOpen_empty
    (fun p q hpq => absurd hpq (d.nodes_eq ▸ Finset.notMem_empty _)) hpf
  have hle : 𝓝[d.times \ {t₀}] t₀ ≤ 𝓝[d.times] t₀ := nhdsWithin_mono _ sdiff_subset
  filter_upwards [hle (d.tendsto_curveAt hrep),
    (((S.continuous_time.comp hγ).tendsto t₀).mono_left nhdsWithin_le_nhds).eventually hps,
    self_mem_nhdsWithin] with t hrt hts ht
  obtain ⟨-, W, ψ, -, hsub, hψ, hinj, hp, hpx, hrest⟩ := hrt
  have hW : W = univ := univ_subset_iff.1 fun p _ => hsub (notMem_empty _)
  subst hW
  have hsurj : Function.Surjective ψ := fun y => by
    by_contra hy
    exact hrest ⟨y, fun ⟨p, _, hpy⟩ => hy ⟨p, hpy⟩, rfl⟩
  have hψs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ := contMDiffOn_univ.1 hψ
  have hloops := IsBoundaryLoops.comp (v := S.curve (d.curveAt t)) R.isBoundaryLoops isOpen_univ
    (subset_univ _) hψ hinj hp fun y _ => (hsurj y).imp fun q hq => ⟨trivial, hq⟩
  choose a ha hac hap hclose using fun k => hP hts hpx k
    (fun θ => (((S.curve (d.curveAt t)).contMDiff_toFun.comp hψs) _))
    (fun θ => (S.isMapTo _ _ (d.curveAt_mem ht.1).2).1 ((hloops.1 k).2 θ).2.1)
  have hall := fun k => norm_sub_lt_of_forall_mem_Icc (ha k) (R.contDiff_core k) (hap k)
    (R.core_add_one k) (min_le_right ε 1) fun θ hθ => ⟨(hclose k θ hθ).1, (hclose k θ hθ).2.1⟩
  exact ⟨a, ha, hap, ⟨_, hloops, hac⟩, fun k θ =>
    ⟨(hall k θ).1.trans_le (min_le_left _ _), (hall k θ).2.trans_le (min_le_left _ _)⟩⟩

variable [T2Space X] in
/-- **What holds along the nearby lifts holds at the times near the crossing.** -/
theorem exists_of_eventually_nearby (hγ : Continuous γ)
    {P : ℝ → (Fin R.count → ℝ → ℝ × ℂ) → Prop} (h : ∀ᶠ q in R.nearby, P q.1 q.2) :
    ∀ᶠ t in 𝓝[d.times \ {t₀}] t₀, ∃ a, P t a := by
  obtain ⟨s₁, hs₁, s₂, hs₂, hs⟩ := mem_inf_iff.1 h
  have hdir : DirectedOn
      ((fun ε => 𝓟 {q : ℝ × (Fin R.count → ℝ → ℝ × ℂ) | R.IsNearby q.1 q.2 ε}) ⁻¹'o (· ≥ ·))
      (Ioi (0 : ℝ)) := fun a ha b hb => by
    have hmono : ∀ {r r' : ℝ}, r ≤ r' → 𝓟 {q : ℝ × (Fin R.count → ℝ → ℝ × ℂ) |
        R.IsNearby q.1 q.2 r} ≤ 𝓟 {q | R.IsNearby q.1 q.2 r'} := fun hr =>
      principal_mono.2 fun q hq => ⟨hq.contDiff, hq.periodic, hq.exists_loops, fun k θ =>
        ⟨(hq.close k θ).1.trans_le hr, (hq.close k θ).2.trans_le hr⟩⟩
    exact ⟨min a b, mem_Ioi.2 (lt_min ha hb), hmono (min_le_left _ _), hmono (min_le_right _ _)⟩
  obtain ⟨ε, hε, hεs⟩ := (mem_biInf_of_directed hdir ⟨1, mem_Ioi.2 one_pos⟩).1 hs₂
  obtain ⟨pt, hpt, pa, hpa, hp⟩ := eventually_prod_iff.1 (show ∀ᶠ q in _, q ∈ s₁ from hs₁)
  filter_upwards [hpt, R.eventually_exists_isNearby hγ hε] with t ht ⟨a, ha⟩
  exact ⟨a, show (t, a) ∈ {q : ℝ × (Fin R.count → ℝ → ℝ × ℂ) | P q.1 q.2} from
    hs.ge ⟨hp ht (eventually_top.1 hpa a), hεs ha⟩⟩

/-- **The boundary is on the two lines.**  A boundary point of a nearby curve in the chart is on
one of the two lines at the heights of the branches. -/
theorem exists_strand {t : ℝ} {a : Fin R.count → ℝ → ℝ × ℂ} {ε : ℝ} (h : R.IsNearby t a ε)
    (ht : t ∈ d.times) {k : Fin R.count} {x : ℝ}
    (hx : B.map (S.time (γ t)) (SolidTorus.cover (a k x)) ∈ d.dom t) :
    ∃ w, d.coords t (SolidTorus.cover (a k x)) =
      point (strandSign w * d.coords t (SolidTorus.cover (a k x)) 1)
        (d.coords t (SolidTorus.cover (a k x)) 1) (level (d.param t) w) := by
  obtain ⟨ℓ, hℓ, hmap⟩ := h.exists_loops
  obtain ⟨χ, hχ⟩ := NodalMap.isModelPiece_iff.1 (d.isModelPiece t ht)
  obtain ⟨b, z, hz, hbz⟩ := mem_iUnion.1 (hχ.iUnion_image.symm ▸
    (show ℓ k x ∈ (S.curve (d.curveAt t)).toFun ⁻¹' d.dom t by rw [mem_preimage, ← hmap]; exact hx))
  have hint := (hχ.mem_boundary_iff (fun i => isModelDomain_hyperbolicBranches _ i)
    (d.isAdaptedChart t ht).1 (d.isAdaptedChart t ht).2.2.1.continuousOn hz).1
    (hbz ▸ ((hℓ.1 k).2 x).2.1)
  have him : z.im = 0 := by
    rw [interior_upperPlane, mem_ofPred_eq, not_lt] at hint
    exact le_antisymm hint hz
  obtain ⟨w, rfl⟩ : ∃ w, branchOf w = b := by
    cases b
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  refine ⟨w, ?_⟩
  have he : d.coord t (B.map (S.time (γ t)) (SolidTorus.cover (a k x))) =
      realIncl
      (modelEquiv (point (strandSign w * (z.re / 2)) (z.re / 2) (level (d.param t) w))) := by
    have hzr : ((2 * (z.re / 2) : ℝ) : ℂ) = z := Complex.ext (by simp; ring) (by simp [him])
    rw [hmap, ← hbz, hχ.eq_model _ z hz]
    conv_lhs => rw [← hzr]
    exact realIncl_modelEquiv_line _ w _
  have hc : d.coords t (SolidTorus.cover (a k x)) =
      point (strandSign w * (z.re / 2)) (z.re / 2) (level (d.param t) w) := by
    rw [coords, BraneFamily.lagrangianCoord, he, realCoord_realIncl,
      ContinuousLinearEquiv.symm_apply_apply]
  rw [hc]
  simp [point]

/-- The parameter of the coordinate `θ` of a window. -/
theorem tendsto_nearby_window (w : Fin 2) (θ₀ : ℝ) :
    Tendsto (fun q : (ℝ × (Fin R.count → ℝ → ℝ × ℂ)) × ℝ =>
        (q.1.2 (R.wins.idx w) (R.wins.pos w + R.wins.speed w * q.2),
          deriv (fun θ => q.1.2 (R.wins.idx w) (R.wins.pos w + R.wins.speed w * θ)) q.2))
      (R.nearby ×ˢ 𝓝 θ₀)
      (𝓝 (R.core (R.wins.idx w) (R.wins.pos w + R.wins.speed w * θ₀),
        deriv (fun θ => R.core (R.wins.idx w) (R.wins.pos w + R.wins.speed w * θ)) θ₀)) := by
  have e : ∀ (F : ℝ → ℝ × ℂ) θ, deriv (fun x => F (R.wins.pos w + R.wins.speed w * x)) θ =
      R.wins.speed w • deriv F (R.wins.pos w + R.wins.speed w * θ) := fun F θ => by
    rw [deriv_comp_mul_left (R.wins.speed w) (fun y => F (R.wins.pos w + y)) θ,
      deriv_comp_const_add]
  have hp : Tendsto (fun q : (ℝ × (Fin R.count → ℝ → ℝ × ℂ)) × ℝ =>
      (q.1, R.wins.pos w + R.wins.speed w * q.2)) (R.nearby ×ˢ 𝓝 θ₀)
      (R.nearby ×ˢ 𝓝 (R.wins.pos w + R.wins.speed w * θ₀)) :=
    tendsto_id.prodMap ((continuous_const.add (continuous_const.mul continuous_id)).tendsto θ₀)
  simp only [e]
  have h := (R.tendsto_nearby (R.wins.idx w) _).comp hp
  exact h.fst_nhds.prodMk_nhds (h.snd_nhds.const_smul (R.wins.speed w))

/-- The reference lift in the chart of a window. -/
theorem map_core_window_mem (w : Fin 2) {θ : ℝ} (hθ : |θ| ≤ R.wins.half) :
    B.map (S.time (γ t₀))
        (SolidTorus.cover (R.core (R.wins.idx w) (R.wins.pos w + R.wins.speed w * θ))) ∈ d.dom t₀ ∧
      d.coords t₀ (SolidTorus.cover (R.core (R.wins.idx w) (R.wins.pos w + R.wins.speed w * θ))) =
        point (strandSign w * θ) θ 0 := by
  have h := R.cover_core_window w 0 hθ
  rw [Int.cast_zero, add_zero] at h
  rw [h]
  exact ⟨map_chart_mem d.mem_times _, coords_chart d.mem_times _⟩

/-- **The lines in the windows.**  In a window a nearby lift is in the chart, on the line of the
branch at its height. -/
theorem eventually_window (hγ : Continuous γ) :
    ∀ᶠ q in R.nearby, ∀ (w : Fin 2), ∀ θ ∈ Icc (-R.wins.half) R.wins.half,
      B.map (S.time (γ q.1))
          (SolidTorus.cover (q.2 (R.wins.idx w) (R.wins.pos w + R.wins.speed w * θ))) ∈ d.dom q.1 ∧
        d.coords q.1 (SolidTorus.cover (q.2 (R.wins.idx w) (R.wins.pos w + R.wins.speed w * θ))) =
          point (strandSign w *
              d.coords q.1 (SolidTorus.cover (q.2 (R.wins.idx w)
                (R.wins.pos w + R.wins.speed w * θ))) 1)
            (d.coords q.1 (SolidTorus.cover (q.2 (R.wins.idx w)
              (R.wins.pos w + R.wins.speed w * θ))) 1) (level (d.param q.1) w) := by
  refine eventually_all.2 fun w => ?_
  set F : (ℝ × (Fin R.count → ℝ → ℝ × ℂ)) → ℝ → ℝ × ℂ := fun q θ =>
    q.2 (R.wins.idx w) (R.wins.pos w + R.wins.speed w * θ) with hF
  have hτ : Tendsto Prod.fst R.nearby (𝓝[d.times] t₀) :=
    R.tendsto_fst_nearby.mono_right (nhdsWithin_mono _ sdiff_subset)
  have haff : ContDiff ℝ ∞ fun θ => R.wins.pos w + R.wins.speed w * θ :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  have hc : ∀ θ₀ ∈ Icc (-R.wins.half) R.wins.half, _ := fun θ₀ hθ₀ =>
    d.tendsto_coords hτ hγ (f := F) ((R.contDiff_core (R.wins.idx w)).comp haff)
      ((R.eventually_isNearby one_pos).mono fun q hq => (hq.contDiff _).comp haff)
      (R.tendsto_nearby_window w θ₀) (R.map_core_window_mem w (abs_le.2 hθ₀)).1
  have hdom := eventually_forall_mem_of_isCompact (P := fun q θ =>
      B.map (S.time (γ q.1)) (SolidTorus.cover (F q θ)) ∈ d.dom q.1)
    (isCompact_Icc (a := -R.wins.half) (b := R.wins.half)) fun θ hθ =>
    (hc θ hθ).1.filter_mono (Filter.prod_mono le_rfl nhdsWithin_le_nhds)
  -- at the end of the window
  have hh : |R.wins.half| ≤ R.wins.half := (abs_of_pos R.wins.half_pos).le
  have hend : ∀ᶠ q in R.nearby, ∀ w' ≠ w, d.coords q.1 (SolidTorus.cover (F q R.wins.half)) 0 ≠
      strandSign w' * d.coords q.1 (SolidTorus.cover (F q R.wins.half)) 1 := by
    refine eventually_all.2 fun w' => ?_
    by_cases hne : w' = w
    · exact Eventually.of_forall fun q h => absurd hne h
    have h1 := ((hc _ (abs_le.1 hh)).2.fst_nhds.comp
      (tendsto_id.prodMk (tendsto_const_nhds (x := R.wins.half))))
    simp only [Function.comp_def, (R.map_core_window_mem w hh).2, id_eq] at h1
    have hcont : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 0 - strandSign w' * p 1 :=
      (PiLp.continuous_apply 2 _ 0).sub (continuous_const.mul (PiLp.continuous_apply 2 _ 1))
    have hpos := R.wins.half_pos
    have h2 : (point (strandSign w * R.wins.half) R.wins.half 0) 0 -
        strandSign w' * (point (strandSign w * R.wins.half) R.wins.half 0) 1 ≠ 0 := by
      fin_cases w <;> fin_cases w' <;> simp [point, strandSign] at hne ⊢ <;> linarith
    filter_upwards [((hcont.tendsto _).comp h1).eventually_ne h2] with q hq _
    exact sub_ne_zero.1 hq
  filter_upwards [hdom, hend, R.eventually_isNearby one_pos, R.eventually_times]
    with q hqd hqe hq ⟨hqt, hqg⟩ θ hθ
  refine ⟨hqd θ hθ, ?_⟩
  have hline := fun x (hx : x ∈ Icc (-R.wins.half) R.wins.half) =>
    R.exists_strand hq hqt (hqd x hx)
  set H : ℝ → ℝ := fun x => d.coords q.1 (SolidTorus.cover (F q x)) 2
  have hH : ∀ x ∈ Icc (-R.wins.half) R.wins.half, H x = 0 ∨ H x = d.param q.1 := fun x hx => by
    obtain ⟨v, hv⟩ := hline x hx
    have h2 : H x = level (d.param q.1) v :=
      (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) hv).trans (by simp [point])
    fin_cases v
    exacts [Or.inl h2, Or.inr h2]
  have hHc : ContinuousOn H (Icc (-R.wins.half) R.wins.half) := fun x hx => by
    refine ((PiLp.continuous_apply 2 _ 2).continuousAt.comp ?_).continuousWithinAt
    exact ContinuousAt.comp (f := fun y => SolidTorus.cover (F q y))
      (contMDiffAt_coords hqt (hqd x hx)).continuousAt
      (SolidTorus.contMDiff_cover.continuous.comp
        ((hq.contDiff (R.wins.idx w)).continuous.comp haff.continuous)).continuousAt
  have hlev : ∀ x ∈ Icc (-R.wins.half) R.wins.half, H x = H R.wins.half := fun x hx => by
    by_contra hne
    have hh' : R.wins.half ∈ Icc (-R.wins.half) R.wins.half :=
      right_mem_Icc.2 (by linarith [R.wins.half_pos])
    have hsub := ordConnected_Icc.uIcc_subset hx hh'
    obtain ⟨y, hy, hyv⟩ := intermediate_value_uIcc (hHc.mono hsub)
      (show d.param q.1 / 2 ∈ uIcc (H x) (H R.wins.half) by
        have hmid : d.param q.1 / 2 ∈ uIcc 0 (d.param q.1) := by
          rcases le_total 0 (d.param q.1) with h0 | h0
          · exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
          · exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
        rcases hH x hx with h | h <;> rcases hH _ hh' with h' | h' <;> rw [h, h'] at hne ⊢
        exacts [absurd rfl hne, hmid, uIcc_comm (0 : ℝ) _ ▸ hmid, absurd rfl hne])
    rcases hH y (hsub hy) with h | h <;> (rw [h] at hyv; apply hqg; linarith)
  obtain ⟨v, hv⟩ := hline θ hθ
  obtain ⟨v', hv'⟩ := hline R.wins.half (right_mem_Icc.2 (by linarith [R.wins.half_pos]))
  have hv'w : v' = w := by
    by_contra hne
    refine hqe v' hne ((congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hv').trans ?_)
    simp [point, hF]
  have : v = w := by
    have h1 := hlev θ hθ
    simp only [H] at h1
    rw [hv, hv', hv'w] at h1
    simp [point] at h1
    fin_cases v <;> fin_cases w <;> simp [level] at h1 ⊢ <;>
      exact hqg (by linarith)
  subst this
  exact hv

/-- **The framed boundary from the nearby lifts.**  With the vector field they are transverse and,
for an embedded curve, give a germ of bands of the class of the framed boundary. -/
theorem eventually_isBandGerm (hγ : Continuous γ) {V : ℝ × (ℝ × ℂ) → ℝ × ℂ}
    (hV : ContDiff ℝ ∞ V) (hVper : ∀ s x, ∀ z ∈ SolidTorus.deck, V (s, x + z) = V (s, x))
    (hVξ : ∀ s x, tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover ⟨x, V (s, x)⟩ =
      ⟨SolidTorus.cover x, B.vectorField s (SolidTorus.cover x)⟩) :
    ∀ᶠ q in R.nearby,
      (∀ k θ, LinearIndependent ℝ ![deriv (q.2 k) θ, V (S.time (γ q.1), q.2 k θ)]) ∧
      ((S.curve (d.curveAt q.1)).IsEmbedded →
        (∀ i j (x y : ℝ), SolidTorus.cover (q.2 i x) = SolidTorus.cover (q.2 j y) →
          i = j ∧ ∃ m : ℤ, y = x + m) ∧
        ∃ hg : IsBandGerm ((𝓡 1).prod 𝓘(ℝ, ℂ)) fun k p => SolidTorus.cover
            (SolidTorus.fieldLift (q.2 k) (fun θ => V (S.time (γ q.1), q.2 k θ)) p),
          ∀ L, (S.curve (d.curveAt q.1)).HasLink B (S.time (γ q.1)) L → L = hg.linkClass) := by
  set s₀ := S.time (γ t₀)
  have hfield : ∀ k θ, V (s₀, R.core k θ) = R.field k θ := fun k θ =>
    (SolidTorus.bijective_mfderiv_cover (R.core k θ)).1 ((congrArg
      (fun y : TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) =>
        (y.2 : EuclideanSpace ℝ (Fin 1) × ℂ)) (hVξ s₀ (R.core k θ))).trans
      (R.mfderiv_field k θ).symm)
  have hind : ∀ᶠ q in R.nearby, ∀ k, ∀ θ ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![deriv (q.2 k) θ, V (S.time (γ q.1), q.2 k θ)] := by
    refine eventually_all.2 fun k => eventually_forall_mem_of_isCompact isCompact_Icc
      fun θ₀ _ => ?_
    have h1 : Tendsto (fun q : (ℝ × (Fin R.count → ℝ → ℝ × ℂ)) × ℝ =>
        (deriv (q.1.2 k) q.2, V (S.time (γ q.1.1), q.1.2 k q.2))) (R.nearby ×ˢ 𝓝 θ₀)
        (𝓝 (deriv (R.core k) θ₀, R.field k θ₀)) := by
      rw [← hfield]
      exact (R.tendsto_nearby k θ₀).snd_nhds.prodMk_nhds ((hV.continuous.tendsto _).comp
        (((R.tendsto_time hγ).comp tendsto_fst).prodMk_nhds (R.tendsto_nearby k θ₀).fst_nhds))
    have hO : IsOpen {p : (ℝ × ℂ) × (ℝ × ℂ) | LinearIndependent ℝ ![p.1, p.2]} := by
      have hc : Continuous fun p : (ℝ × ℂ) × (ℝ × ℂ) => (![p.1, p.2] : Fin 2 → ℝ × ℂ) := by
        refine continuous_pi fun i => ?_
        fin_cases i
        exacts [continuous_fst, continuous_snd]
      exact isOpen_setOfPred_linearIndependent.preimage hc
    exact (h1.eventually (hO.mem_nhds (R.linearIndependent_field k θ₀))).filter_mono
      (Filter.prod_mono le_rfl nhdsWithin_le_nhds)
  filter_upwards [hind, R.eventually_isNearby one_pos] with q hq hn
  obtain ⟨t, a⟩ := q
  set s := S.time (γ t)
  set v : Fin R.count → ℝ → ℝ × ℂ := fun k θ => V (s, a k θ)
  have hvs : ∀ k, ContDiff ℝ ∞ (v k) := fun k =>
    hV.comp (contDiff_const.prodMk (hn.contDiff k))
  have hvp : ∀ k, Function.Periodic (v k) 1 := fun k θ => by
    simp only [v]
    rw [← hVper s (a k θ) _ (hn.periodic k θ), add_sub_cancel]
  have hLI : ∀ k θ, LinearIndependent ℝ ![deriv (a k) θ, v k θ] := fun k θ => by
    obtain ⟨m, hm⟩ := exists_int_sub_mem_Icc θ
    have h := hq k (θ - m) hm
    have e1 := (deriv_periodic (hn.contDiff k).continuous (hn.periodic k)).sub_int_mul_eq m (x := θ)
    have e2 := (hvp k).sub_int_mul_eq m (x := θ)
    simp only [mul_one] at e1 e2
    simp only [e1] at h
    rw [← e2]
    exact h
  refine ⟨hLI, fun hemb => ?_⟩
  obtain ⟨ℓ, hℓ, hmap⟩ := hn.exists_loops
  have hinj : ∀ i j x y, SolidTorus.cover (a i x) = SolidTorus.cover (a j y) →
      i = j ∧ ∃ m : ℤ, y = x + m := fun i j x y h => by
    obtain ⟨hij, m, hm⟩ :=
      hℓ.eq_iff (hemb.2.1 ((hmap i x).symm.trans ((congrArg _ h).trans (hmap j y))))
    exact ⟨hij, -m, by push_cast; linarith⟩
  refine ⟨hinj, isBandGerm_cover_fieldLift hn.contDiff hvs hn.periodic hvp hLI hinj, fun L hL => ?_⟩
  set hg := isBandGerm_cover_fieldLift hn.contDiff hvs hn.periodic hvp hLI hinj
  obtain ⟨w, hw, hfam⟩ := hg.exists_pos_isBandFamily_thinBand
  obtain ⟨n, b, hb, hbb, rfl⟩ := hL
  rw [hg.linkClass_eq_mk_thinBand hw (hfam w hw le_rfl)]
  refine hbb.mk_eq ⟨hfam w hw le_rfl, ℓ, hℓ.1, hℓ.2, fun k θ => ?_⟩
  have e : thinBand w (fun k p => SolidTorus.cover (SolidTorus.fieldLift (a k) (v k) p)) k (θ, 0) =
      SolidTorus.cover (a k θ) := by rw [thinBand_apply, mul_zero, SolidTorus.fieldLift_core]
  refine ⟨by rw [e, hmap], w, 0, hw, ?_⟩
  refine (mfderiv_thinBand_fieldLift_snd (hn.contDiff k) (hvs k) w θ).trans ?_
  refine (congrArg (fun y : TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) =>
    w • (y.2 : EuclideanSpace ℝ (Fin 1) × ℂ)) (hVξ s (a k θ))).trans ?_
  exact (congrArg (fun m => w • (show EuclideanSpace ℝ (Fin 1) × ℂ from B.vectorField s m))
    e.symm).trans ((congrArg (_ + ·) (zero_smul ℝ _)).trans (add_zero _)).symm

end Reference

end HyperbolicData

end SkeinsOnBranes

end
