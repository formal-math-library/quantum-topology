/-
The involution of a spectral curve fixes no ramification point.
-/
import Canon.Lemmas.Supplements.RamifiedRoot.Involution

/-!
# The involution fixes no ramification point

The involution `(m, ℓ) ↦ (1/m, 1/ℓ)` changes the sign of `du`.  At a fixed point that is a simple
zero of `du` the square of its derivative would be `-1`, while for an involution it is `1`.

## Main result

* `RefinedNotions.TopologicalRecursion.involution_ne_of_mem_ramification`: this fact.
-/

noncomputable section

open Filter TopologicalRecursion Supplements.RamifiedRoot
open scoped Topology Manifold

namespace RefinedNotions.TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {x ℓ : X → ℂ}
  {σ : X → X}

/-- The involution changes the sign of `dx / x`, here in the charts at a point and at its image. -/
theorem chartCoeff_dlog_involution (hσ : IsInversion x ℓ σ) {a : X}
    (hx : MeromorphicAt (x ∘ (extChartAt 𝓘(ℂ) a).symm) (extChartAt 𝓘(ℂ) a a))
    (hx' : MeromorphicAt (x ∘ (extChartAt 𝓘(ℂ) (σ a)).symm) (extChartAt 𝓘(ℂ) (σ a) (σ a))) :
    deriv (extChartAt 𝓘(ℂ) (σ a) ∘ σ ∘ (extChartAt 𝓘(ℂ) a).symm) * chartCoeff (dlog x) (σ a) ∘
      (extChartAt 𝓘(ℂ) (σ a) ∘ σ ∘ (extChartAt 𝓘(ℂ) a).symm) =ᶠ[𝓝[≠] extChartAt 𝓘(ℂ) a a]
      -chartCoeff (dlog x) a := by
  obtain ⟨h1, h2⟩ := analyticAt_chart_involution hσ a
  set s := extChartAt 𝓘(ℂ) (σ a) ∘ σ ∘ (extChartAt 𝓘(ℂ) a).symm with hs
  set c := extChartAt 𝓘(ℂ) a a
  have h3 : s c = extChartAt 𝓘(ℂ) (σ a) (σ a) := by
    rw [hs, Function.comp_apply, Function.comp_apply, extChartAt_to_inv]
  have h5 : ∀ᶠ z in 𝓝 c, σ ((extChartAt 𝓘(ℂ) a).symm z) ∈ (extChartAt 𝓘(ℂ) (σ a)).source := by
    refine (hσ.contMDiff.continuous.continuousAt.comp (continuousAt_extChartAt_symm a)).eventually
      ((isOpen_extChartAt_source (σ a)).mem_nhds ?_)
    rw [Function.comp_apply, extChartAt_to_inv]
    exact mem_extChartAt_source (σ a)
  have h6 : (x ∘ (extChartAt 𝓘(ℂ) (σ a)).symm) ∘ s =ᶠ[𝓝 c]
      fun z => (x ∘ (extChartAt 𝓘(ℂ) a).symm) z ^ (-1 : ℤ) := by
    filter_upwards [h5] with z hz
    simp only [hs, Function.comp_apply, (extChartAt 𝓘(ℂ) (σ a)).left_inv hz, hσ.map_x,
      zpow_neg_one]
  have h7 : Tendsto s (𝓝[≠] c) (𝓝[≠] (s c)) := h1.differentiableAt.hasDerivAt.tendsto_nhdsNE h2
  filter_upwards [mem_nhdsWithin_of_mem_nhds h5, mem_nhdsWithin_of_mem_nhds h6.eventuallyEq_nhds,
    h7.eventually (h3 ▸ hx').eventually_analyticAt, hx.eventually_analyticAt,
    mem_nhdsWithin_of_mem_nhds h1.eventually_analyticAt,
    mem_nhdsWithin_of_mem_nhds (extChartAt_target_mem_nhds (I := 𝓘(ℂ)) a)]
    with z h9 h10 h11 h12 h13 h14
  have h15 := (logDeriv_congr_nhds h10).eq_of_nhds
  rw [logDeriv_comp h11.differentiableAt h13.differentiableAt,
    logDeriv_fun_zpow h12.differentiableAt, ← chartCoeff_dlog x h14, ← chartCoeff_dlog x] at h15
  · rw [Pi.mul_apply, Pi.neg_apply, Function.comp_apply, mul_comm, h15, Int.cast_neg, Int.cast_one,
      neg_one_mul]
  · exact (extChartAt 𝓘(ℂ) (σ a)).map_source h9

variable [CompactSpace X] [ConnectedSpace X] {g d : ℕ} {A B : Fin g → ℝ → X}
  {S : EynardOrantin.SpectralCurve x ℓ A B d}

/-- No ramification point is fixed by the involution. -/
theorem involution_ne_of_mem_ramification (hσ : IsInversion x ℓ σ) {a : X}
    (ha : a ∈ S.ramification) : σ a ≠ a := by
  intro h
  obtain ⟨h1, -⟩ := analyticAt_chart_involution hσ a
  have h3 := chartCoeff_dlog_involution hσ (S.meromorphic a).1 (S.meromorphic (σ a)).1
  obtain ⟨-, -, -, -, h4, h5, h6⟩ := S.isDeckInvolution_conj a ha
  rw [h] at h1 h3
  set s := extChartAt 𝓘(ℂ) a ∘ σ ∘ (extChartAt 𝓘(ℂ) a).symm with hs
  set c := extChartAt 𝓘(ℂ) a a
  set f := chartCoeff (fun p => dlog x p / d) a with hf
  have hc : s c = c := by rw [hs, Function.comp_apply, Function.comp_apply, extChartAt_to_inv, h]
  have h7 : s ∘ s =ᶠ[𝓝 c] id := by
    have h8 : ∀ᶠ z in 𝓝 c, σ ((extChartAt 𝓘(ℂ) a).symm z) ∈ (extChartAt 𝓘(ℂ) a).source := by
      refine (hσ.contMDiff.continuous.continuousAt.comp (continuousAt_extChartAt_symm a)).eventually
        ((isOpen_extChartAt_source a).mem_nhds ?_)
      rw [Function.comp_apply, extChartAt_to_inv, h]
      exact mem_extChartAt_source a
    filter_upwards [h8, extChartAt_target_mem_nhds (I := 𝓘(ℂ)) a] with z hz hz'
    simp only [hs, Function.comp_apply, (extChartAt 𝓘(ℂ) a).left_inv hz, hσ.involutive _,
      (extChartAt 𝓘(ℂ) a).right_inv hz', id]
  have h8 : deriv s c * deriv s c = 1 := by
    have h9 := h7.deriv_eq
    rwa [deriv_comp _ (by rw [hc]; exact h1.differentiableAt) h1.differentiableAt, hc,
      deriv_id] at h9
  have h9 : AnalyticAt ℂ (f ∘ s) c := AnalyticAt.comp (by rwa [hc]) h1
  have h10 : deriv s * f ∘ s =ᶠ[𝓝[≠] c] -f := by
    filter_upwards [h3] with z hz
    have h11 : ∀ w, f w = chartCoeff (dlog x) a w / d := fun w => div_mul_eq_mul_div _ _ _
    simp only [Pi.mul_apply, Function.comp_apply, Pi.neg_apply, h11] at hz ⊢
    rw [← mul_div_assoc, hz, neg_div]
  have h11 := ((h1.deriv.mul h9).frequently_eq_iff_eventually_eq h4.neg).1 h10.frequently
  have h12 := Filter.EventuallyEq.deriv_eq h11
  rw [deriv_mul h1.deriv.differentiableAt h9.differentiableAt, Function.comp_apply, hc, h5,
    mul_zero, zero_add, deriv_comp _ (by rw [hc]; exact h4.differentiableAt) h1.differentiableAt,
    hc, deriv.neg, mul_left_comm, h8, mul_one] at h12
  exact h6 (self_eq_neg.1 h12)

end RefinedNotions.TopologicalRecursion

end
