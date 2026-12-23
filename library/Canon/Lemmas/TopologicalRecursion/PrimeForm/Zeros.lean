/-
Zeros of theta functions on a compact Riemann surface.
-/
import Canon.Lemmas.TopologicalRecursion.PrimeForm.AbelMap
import Canon.Lemmas.TopologicalRecursion.PrimeForm.Theta

/-!
# Zeros of theta functions on a curve

Let `a` take the values of the Abel map of a compact Riemann surface.  The function
`ϑ[μ, ν] (a p - w)` of the point `p` is defined up to factors without zero.  It has finitely many
zeros if it is not zero everywhere.

## Main results

* `TopologicalRecursion.IsAbelMap.eventually_ne`: the zeros are isolated.
* `TopologicalRecursion.IsAbelMap.finite_zeros`: there are finitely many.
-/

noncomputable section

open Set Filter Metric RiemannSurface
open scoped Topology Manifold

namespace TopologicalRecursion

/-- Charts respect punctured neighbourhoods. -/
theorem tendsto_nhdsNE {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) {x : X} (hx : x ∈ e.source) :
    Tendsto e (𝓝[≠] x) (𝓝[≠] (e x)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(e.continuousAt hx).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hx)]
    with q hq hqs h
  exact hq (e.injOn hqs hx h)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Near a point the zeros of a theta function of the Abel map are those of an analytic function. -/
theorem IsAbelMap.exists_analyticAt {g : ℕ} {η : Fin g → X → ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {a : X → Fin g → ℂ} (ha : IsAbelMap η τ a) (hτ : τ.IsSymm) (hτ' : (τ.map Complex.im).PosDef)
    (μ ν w₀ : Fin g → ℂ) (y : X) : ∃ f : ℂ → ℂ, AnalyticAt ℂ f (chartAt ℂ y y) ∧
      ∀ᶠ z in 𝓝 (chartAt ℂ y y), f z = 0 ↔
        thetaWithCharacteristic τ μ ν (a ((chartAt ℂ y).symm z) - w₀) = 0 := by
  obtain ⟨H, hH⟩ := ha y
  refine ⟨fun z => thetaWithCharacteristic τ μ ν ((fun k => H k z) - w₀),
    Complex.analyticAt_iff_eventually_differentiableAt.2 ?_, ?_⟩
  · filter_upwards [hH] with z hz
    exact (Checks.RiemannTheta.differentiable_thetaWithCharacteristic hτ' μ ν _).comp z
      ((differentiableAt_pi.2 fun k => (hz.1 k).differentiableAt).sub_const w₀)
  · filter_upwards [hH] with z hz
    rw [← thetaWithCharacteristic_add_eq_zero_iff hτ hz.2]
    refine Eq.congr (congrArg _ ?_) rfl
    abel

variable [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] {g : ℕ} {A B : Fin g → ℝ → X}
  {η : Fin g → X → ℂ} {τ : Matrix (Fin g) (Fin g) ℂ} {a : X → Fin g → ℂ} {μ ν w₀ : Fin g → ℂ}

omit [RiemannSurface X] [CompactSpace X] in
/-- **The zeros are isolated.** -/
theorem IsAbelMap.eventually_ne (ha : IsAbelMap η τ a) (hτ : τ.IsSymm)
    (hτ' : (τ.map Complex.im).PosDef)
    (hex : ∃ p, thetaWithCharacteristic τ μ ν (a p - w₀) ≠ 0) (y : X) :
    ∀ᶠ z in 𝓝[≠] (chartAt ℂ y y),
      thetaWithCharacteristic τ μ ν (a ((chartAt ℂ y).symm z) - w₀) ≠ 0 := by
  set E : Set X := {p | thetaWithCharacteristic τ μ ν (a p - w₀) = 0}
  have h1 : ∀ y : X, E ∉ 𝓝 y → ∀ᶠ z in 𝓝[≠] (chartAt ℂ y y), (chartAt ℂ y).symm z ∉ E :=
    fun y hy => by
      obtain ⟨f, hf, hfE⟩ := ha.exists_analyticAt hτ hτ' μ ν w₀ y
      obtain h2 | h2 := hf.eventually_eq_zero_or_eventually_ne_zero
      · refine (hy ?_).elim
        filter_upwards [((chartAt ℂ y).continuousAt (mem_chart_source ℂ y)).eventually
          (h2.and hfE), (chartAt ℂ y).open_source.mem_nhds (mem_chart_source ℂ y)] with p hp hps
        have h3 := hp.2.1 hp.1
        rwa [(chartAt ℂ y).left_inv hps] at h3
      · filter_upwards [h2, mem_nhdsWithin_of_mem_nhds hfE] with z hz hz' hzE
        exact hz (hz'.2 hzE)
  have hloc : IsLocallyConstant fun y => E ∈ 𝓝 y := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
    by_cases hy : E ∈ 𝓝 y
    · exact (eventually_mem_nhds_iff.2 hy).mono fun p hp => by simp [hp, hy]
    · have h2 := eventually_nhdsWithin_iff.1
        ((tendsto_nhdsNE _ (mem_chart_source ℂ y)).eventually (h1 y hy))
      filter_upwards [h2, (chartAt ℂ y).open_source.mem_nhds (mem_chart_source ℂ y)] with p hp hps
      obtain rfl | hpy := eq_or_ne p y
      · rfl
      · have h3 := hp hpy
        rw [(chartAt ℂ y).left_inv hps] at h3
        have h4 : E ∉ 𝓝 p := fun h => h3 (mem_of_mem_nhds h)
        simp [hy, h4]
  obtain ⟨p, hp⟩ := hex
  refine h1 y fun hy => hp ?_
  exact mem_of_mem_nhds (s := E) ((hloc.apply_eq_of_preconnectedSpace y p).mp hy)

omit [RiemannSurface X] in
/-- **There are finitely many zeros.** -/
theorem IsAbelMap.finite_zeros (ha : IsAbelMap η τ a) (hτ : τ.IsSymm)
    (hτ' : (τ.map Complex.im).PosDef)
    (hex : ∃ p, thetaWithCharacteristic τ μ ν (a p - w₀) ≠ 0) :
    {p | thetaWithCharacteristic τ μ ν (a p - w₀) = 0}.Finite := by
  by_contra hinf
  obtain ⟨y, hy⟩ := Set.Infinite.exists_accPt_principal hinf
  refine accPt_iff_frequently_nhdsNE.1 hy ?_
  filter_upwards [(tendsto_nhdsNE _ (mem_chart_source ℂ y)).eventually
    (ha.eventually_ne hτ hτ' hex y), mem_nhdsWithin_of_mem_nhds
      ((chartAt ℂ y).open_source.mem_nhds (mem_chart_source ℂ y))] with p hp hps
  rwa [(chartAt ℂ y).left_inv hps] at hp

end TopologicalRecursion

end
