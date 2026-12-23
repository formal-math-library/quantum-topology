/-
The exchange of the sheets near a ramification point.
-/
import Canon.Lemmas.Supplements.RamifiedRoot.Involution
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Retraction.Identity
import Canon.Lemmas.TopologicalRecursion.SheetInvolution.Pullback
import Canon.Lemmas.TopologicalRecursion.Symmetry.RootCoordinate

/-!
# Sheet involutions near a ramification point

## Main results

* `TopologicalRecursion.IsSheetInvolution.eventually_rootParam`: in the square root coordinate at a
  ramification point that it fixes, a sheet involution is the change of sign.
* `TopologicalRecursion.IsSheetInvolution.comp_comm`: it commutes with the involution of the curve.
-/

noncomputable section

open Filter Set
open scoped Topology Manifold ContDiff

namespace TopologicalRecursion.IsSheetInvolution

open Symmetry

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {j : X → X} {g d : ℕ} {A B : Fin g → ℝ → X}
  {S : EynardOrantin.SpectralCurve x ℓ A B d}

/-- The square root coordinate takes all values near `0`. -/
theorem eventually_nhds_ramification (a : S.ramification) {P : X → Prop}
    (h : ∀ᶠ ζ in 𝓝 0, P ((extChartAt 𝓘(ℂ) a.1).symm (rootParam S a ζ))) : ∀ᶠ p in 𝓝 a.1, P p := by
  obtain ⟨φ, hφ, hφ0, -, -, h1⟩ := exists_localInverse (analyticAt_rootParam S a)
    (deriv_rootParam_zero S a ▸ one_ne_zero)
  rw [rootParam_zero] at hφ hφ0 h1
  have h2 : Tendsto φ (𝓝 (extChartAt 𝓘(ℂ) a.1 a.1)) (𝓝 0) := by
    simpa only [hφ0] using hφ.continuousAt.tendsto
  filter_upwards [(continuousAt_extChartAt (I := 𝓘(ℂ)) a.1).eventually (h1.and (h2.eventually h)),
    extChartAt_source_mem_nhds (I := 𝓘(ℂ)) a.1] with p h3 h4
  rw [h3.1, (extChartAt 𝓘(ℂ) a.1).left_inv h4] at h3
  exact h3.2

/-- A sheet involution preserves `du`. -/
theorem eventually_du (hj : IsSheetInvolution x j) {a : X} (hS : a ∈ S.ramification)
    (ha : j a = a) : ∀ᶠ w in 𝓝 (extChartAt 𝓘(ℂ) a a),
      chartCoeff S.du a (inCharts j a w) * deriv (inCharts j a) w = chartCoeff S.du a w := by
  have h1 := analyticAt_inCharts hj.contMDiff a
  have h2 := eventually_symm_inCharts hj.contMDiff.continuous a
  have h3 := inCharts_self (κ := j) (p := a)
  rw [ha] at h2 h3
  set e := extChartAt 𝓘(ℂ) a
  have h4 : Tendsto (inCharts j a) (𝓝 (e a)) (𝓝 (e a)) := by
    simpa only [h3] using h1.continuousAt.tendsto
  have h5 : ∀ᶠ w in 𝓝 (e a), w ∈ e.target := extChartAt_target_mem_nhds (I := 𝓘(ℂ)) a
  have h6 : Tendsto (inCharts j a) (𝓝[≠] (e a)) (𝓝[≠] (e a)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨h4.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds h2, mem_nhdsWithin_of_mem_nhds h5,
      self_mem_nhdsWithin] with w e1 e2 (e3 : w ≠ e a) (e4 : inCharts j a w = e a)
    rw [e4, extChartAt_to_inv] at e1
    refine e3 ((e.right_inv e2).symm.trans (congrArg e ?_))
    exact hj.involutive.injective (e1.symm.trans ha.symm)
  have h7 := eventually_nhdsWithin_iff.1 (h6.eventually (S.meromorphic a).1.eventually_analyticAt)
  have h8 : (x ∘ e.symm) ∘ inCharts j a =ᶠ[𝓝 (e a)] x ∘ e.symm := by
    filter_upwards [h2] with w e1
    exact (congrArg x e1).trans (hj.map_x _)
  filter_upwards [h5, h4.eventually h5, h7, h8.eventuallyEq_nhds, h1.eventually_analyticAt]
    with w e1 e2 e3 e4 e5
  rcases eq_or_ne w (e a) with rfl | hw
  · have h9 : chartCoeff S.du a (e a) = 0 := (S.isDeckInvolution_conj a hS).2.2.2.2.2.1
    rw [h3, h9, zero_mul]
  · have h9 := (logDeriv_congr_nhds e4).eq_of_nhds
    rw [logDeriv_comp (e3 hw).differentiableAt e5.differentiableAt, ← chartCoeff_dlog x e1,
      ← chartCoeff_dlog x e2] at h9
    have h10 : ∀ w, chartCoeff S.du a w = chartCoeff (dlog x) a w / d :=
      fun w => div_mul_eq_mul_div _ _ _
    rw [h10, h10, ← h9, div_mul_eq_mul_div]

/-- **In the square root coordinate a sheet involution is the change of sign.** -/
theorem eventually_rootParam (hj : IsSheetInvolution x j) (a : S.ramification) (ha : j a = a) :
    ∀ᶠ ζ in 𝓝 0, j ((extChartAt 𝓘(ℂ) a.1).symm (rootParam S a ζ)) =
      (extChartAt 𝓘(ℂ) a.1).symm (rootParam S a (-ζ)) := by
  have h1 := analyticAt_inCharts hj.contMDiff a.1
  have h2 := eventually_symm_inCharts hj.contMDiff.continuous a.1
  have h3 := hj.eventually_du a.2 ha
  have h4 := inCharts_self (κ := j) (p := a.1)
  rw [ha] at h2 h4
  set e := extChartAt 𝓘(ℂ) a.1
  set J := inCharts j a.1
  have h5 : Tendsto J (𝓝 (e a)) (𝓝 (e a)) := by
    simpa only [h4] using h1.continuousAt.tendsto
  obtain ⟨φ, hφ, hφ0, -, -, h7⟩ := exists_localInverse (analyticAt_rootParam S a)
    (deriv_rootParam_zero S a ▸ one_ne_zero)
  rw [rootParam_zero] at hφ hφ0 h7
  obtain ⟨κ, hκ, h8⟩ := exists_rootCoeff_du S a
  have hψ := tendsto_rootParam S a
  set K := fun ζ => φ (J (rootParam S a ζ))
  have hK0 : K 0 = 0 := (congrArg (fun w => φ (J w)) (rootParam_zero S a)).trans
    ((congrArg φ h4).trans hφ0)
  have hKa : AnalyticAt ℂ K 0 := by
    refine AnalyticAt.fun_comp (g := φ) (f := fun ζ => J (rootParam S a ζ)) ?_
      (AnalyticAt.fun_comp (g := J) ?_ (analyticAt_rootParam S a))
    · rwa [rootParam_zero, h4]
    · rwa [rootParam_zero]
  have hKt : Tendsto K (𝓝 0) (𝓝 0) := by simpa only [hK0] using hKa.continuousAt.tendsto
  have h9 : ∀ᶠ ζ in 𝓝 0, rootParam S a (K ζ) = J (rootParam S a ζ) := (h5.comp hψ).eventually h7
  -- the squares of the coordinate at a point and at its image agree
  have h10 : ∀ᶠ ζ in 𝓝 0, HasDerivAt (fun ζ => K ζ ^ 2 - ζ ^ 2) 0 ζ := by
    filter_upwards [h8, hKt.eventually h8, hψ.eventually h3, h9.eventually_nhds,
      hKa.eventually_analyticAt, hψ.eventually h1.eventually_analyticAt,
      (analyticAt_rootParam S a).eventually_analyticAt,
      hKt.eventually (analyticAt_rootParam S a).eventually_analyticAt]
      with ζ e1 e2 e3 e4 e5 e6 e7 e8
    have h11 := ((e8.differentiableAt.hasDerivAt.comp ζ
      e5.differentiableAt.hasDerivAt).congr_of_eventuallyEq (EventuallyEq.symm e4)).unique
        (e6.differentiableAt.hasDerivAt.comp ζ e7.differentiableAt.hasDerivAt)
    refine ((e5.differentiableAt.hasDerivAt.fun_pow 2).fun_sub
      ((hasDerivAt_id ζ).fun_pow 2)).congr_deriv ?_
    have h12 : κ * (K ζ * deriv K ζ - ζ) = 0 := by
      rw [rootCoeff, e4.self_of_nhds] at e2
      rw [rootCoeff, ← e3] at e1
      linear_combination e1 - deriv K ζ * e2 + chartCoeff S.du a (J (rootParam S a ζ)) * h11
    have h13 := (mul_eq_zero.1 h12).resolve_left hκ
    simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    linear_combination 2 * h13
  obtain ⟨ε, hε, h11⟩ := Metric.eventually_nhds_iff_ball.1 h10
  have h12 : ∀ ζ ∈ Metric.ball (0 : ℂ) ε, K ζ ^ 2 - ζ ^ 2 = 0 := fun ζ hζ => by
    have h13 := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 ε).isPreconnected
      (fun w hw => (h11 w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (h11 w hw).deriv) hζ (Metric.mem_ball_self hε)
    rw [h13, hK0]
    ring
  rcases (hKa.fun_sub analyticAt_id).eventually_eq_zero_or_eventually_ne_zero with h13 | h13
  · refine absurd (funext fun p => ?_) hj.ne_id
    refine StableMappingClass.Moduli.apply_eq_of_eventuallyEq (x₀ := a.1)
      (hj.contMDiff.mdifferentiable (by simp)) mdifferentiable_id ?_
      (PreconnectedSpace.connectedComponent_eq_univ a.1 ▸ mem_univ p)
    refine eventually_nhds_ramification a ?_
    filter_upwards [h13, h9, hψ.eventually h2] with ζ e1 e2 e3
    rw [← e3, ← e2, sub_eq_zero.1 e1]
    rfl
  · filter_upwards [Metric.ball_mem_nhds 0 hε, eventually_nhdsWithin_iff.1 h13, h9,
      hψ.eventually h2] with ζ e1 e2 e3 e4
    have h14 : K ζ = -ζ := by
      rcases eq_or_ne ζ 0 with rfl | hζ
      · rw [hK0, neg_zero]
      · exact (sq_eq_sq_iff_eq_or_eq_neg.1 (sub_eq_zero.1 (h12 ζ e1))).resolve_left
          fun h => e2 hζ (sub_eq_zero.2 h)
    rw [← e4, ← e3, h14]

/-- There is one sheet involution at most that fixes a given ramification point. -/
theorem eq_of_mem_ramification (hj : IsSheetInvolution x j) {j' : X → X}
    (hj' : IsSheetInvolution x j') (a : S.ramification) (ha : j a = a) (ha' : j' a = a) :
    j = j' := by
  refine funext fun p => StableMappingClass.Moduli.apply_eq_of_eventuallyEq (x₀ := a.1)
    (hj.contMDiff.mdifferentiable (by simp)) (hj'.contMDiff.mdifferentiable (by simp)) ?_
    (PreconnectedSpace.connectedComponent_eq_univ a.1 ▸ mem_univ p)
  refine eventually_nhds_ramification a ?_
  filter_upwards [hj.eventually_rootParam a ha, hj'.eventually_rootParam a ha'] with ζ h1 h2
  rw [h1, h2]

/-- **The involution of the curve** and the exchange of the sheets commute. -/
theorem comp_comm (hj : IsSheetInvolution x j) {σ : X → X} (hσ : IsInversion x ℓ σ)
    (hjS : ∀ a ∈ S.ramification, j a = a) (a : S.ramification) : σ ∘ j = j ∘ σ := by
  have h1 : IsSheetInvolution x (σ ∘ j ∘ σ) :=
    ⟨hσ.contMDiff.comp (hj.contMDiff.comp hσ.contMDiff), fun p => by
        simp only [Function.comp_apply, hσ.involutive _, hj.involutive _],
      fun h => hj.ne_id (funext fun p => by
        have h2 := congrFun h (σ p)
        simp only [Function.comp_apply, hσ.involutive _, id] at h2
        exact hσ.involutive.injective h2), fun p => by
        simp only [Function.comp_apply, hσ.map_x, hj.map_x, inv_inv]⟩
  have h2 := hj.eq_of_mem_ramification h1 a (hjS a a.2) (by
    simp only [Function.comp_apply, hjS _ ((Supplements.RamifiedRoot.involution_mem_ramification
      hσ).2 a.2), hσ.involutive _])
  exact funext fun p => (congrArg σ (congrFun h2 p)).trans (hσ.involutive _)

end TopologicalRecursion.IsSheetInvolution

end
