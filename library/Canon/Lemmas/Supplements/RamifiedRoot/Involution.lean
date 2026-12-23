/-
The involution of a spectral curve and its ramification points.
-/
import Canon.Analysis.Complex.TopologicalRecursion.EynardOrantin
import Canon.Lemmas.FurtherNotions.InversionForms
import Canon.Lemmas.StatementNotions.EynardOrantin.Chart

/-!
# The involution and the ramification points

The involution `(m, ℓ) ↦ (1/m, 1/ℓ)` changes the sign of `du`, so it preserves the ramification
points.

## Main results

* `Supplements.RamifiedRoot.formAlong_dlog_involution`: the sign along any path.
* `Supplements.RamifiedRoot.involution_mem_ramification`: the ramification points.
-/

noncomputable section

open Filter Set TopologicalRecursion
open scoped Topology Manifold ContDiff

namespace Supplements.RamifiedRoot

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {x ℓ : X → ℂ}
  {σ : X → X}

/-- In charts the involution is holomorphic and has a derivative that is not zero. -/
theorem analyticAt_chart_involution (hσ : IsInversion x ℓ σ) (a : X) :
    AnalyticAt ℂ (extChartAt 𝓘(ℂ) (σ a) ∘ σ ∘ (extChartAt 𝓘(ℂ) a).symm) (extChartAt 𝓘(ℂ) a a) ∧
      deriv (extChartAt 𝓘(ℂ) (σ a) ∘ σ ∘ (extChartAt 𝓘(ℂ) a).symm) (extChartAt 𝓘(ℂ) a a) ≠ 0 := by
  have h1 : ∀ b, AnalyticAt ℂ (extChartAt 𝓘(ℂ) (σ b) ∘ σ ∘ (extChartAt 𝓘(ℂ) b).symm)
      (extChartAt 𝓘(ℂ) b b) := fun b => by
    have h := (contMDiffAt_iff.1 (hσ.contMDiff b)).2
    rw [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ] at h
    exact h.analyticAt
  refine ⟨h1 a, fun h2 => ?_⟩
  have h3 := h1 (σ a)
  rw [hσ.involutive a] at h3
  set c := extChartAt 𝓘(ℂ) a a
  have hc : (extChartAt 𝓘(ℂ) a).symm c = a := extChartAt_to_inv a
  have h4 : (extChartAt 𝓘(ℂ) a ∘ σ ∘ (extChartAt 𝓘(ℂ) (σ a)).symm) ∘
      (extChartAt 𝓘(ℂ) (σ a) ∘ σ ∘ (extChartAt 𝓘(ℂ) a).symm) =ᶠ[𝓝 c] id := by
    have h5 : ∀ᶠ z in 𝓝 c, σ ((extChartAt 𝓘(ℂ) a).symm z) ∈ (extChartAt 𝓘(ℂ) (σ a)).source := by
      refine (hσ.contMDiff.continuous.continuousAt.comp (continuousAt_extChartAt_symm a)).eventually
        ((isOpen_extChartAt_source (σ a)).mem_nhds ?_)
      rw [Function.comp_apply, hc]
      exact mem_extChartAt_source (σ a)
    filter_upwards [h5, extChartAt_target_mem_nhds (I := 𝓘(ℂ)) a] with z hz hz'
    simp only [Function.comp_apply, (extChartAt 𝓘(ℂ) (σ a)).left_inv hz, hσ.involutive _,
      (extChartAt 𝓘(ℂ) a).right_inv hz', id]
  have h6 : extChartAt 𝓘(ℂ) (σ a) (σ a) =
      (extChartAt 𝓘(ℂ) (σ a) ∘ σ ∘ (extChartAt 𝓘(ℂ) a).symm) c := by
    rw [Function.comp_apply, Function.comp_apply, hc]
  rw [h6] at h3
  have h7 := h4.deriv_eq
  rw [deriv_comp _ h3.differentiableAt (h1 a).differentiableAt, h2, mul_zero, deriv_id] at h7
  exact zero_ne_one h7

/-- If `x` is differentiable and not zero at a point, it is differentiable at the image. -/
theorem differentiableAt_involution (hσ : IsInversion x ℓ σ) {p : X} (hx : DifferentiableAt ℂ
    (x ∘ (chartAt ℂ p).symm) (chartAt ℂ p p)) (h0 : x p ≠ 0) : DifferentiableAt ℂ
      (x ∘ (chartAt ℂ (σ p)).symm) (chartAt ℂ (σ p) (σ p)) := by
  have h1 : x ∘ (chartAt ℂ (σ p)).symm = fun z => ((x ∘ σ ∘ (chartAt ℂ (σ p)).symm) z)⁻¹ :=
    funext fun z => ((congrArg _ (hσ.map_x _)).trans (inv_inv _)).symm
  have h2 : (chartAt ℂ (σ p)).symm (chartAt ℂ (σ p) (σ p)) = σ p :=
    (chartAt ℂ (σ p)).left_inv (mem_chart_source ℂ _)
  have h3 : (σ ∘ (chartAt ℂ (σ p)).symm) (chartAt ℂ (σ p) (σ p)) = p := by
    rw [Function.comp_apply, h2, hσ.involutive]
  have h4 := FurtherNotions.InversionForms.differentiableAt_chart hσ.contMDiff (σ p)
  rw [hσ.involutive] at h4
  rw [h1]
  refine DifferentiableAt.inv (FurtherNotions.InversionForms.differentiableAt_comp (by rwa [h3])
    (hσ.contMDiff.continuous.continuousAt.comp
      ((chartAt ℂ (σ p)).continuousAt_symm (mem_chart_target ℂ _))) (by rwa [h3])) ?_
  rwa [Function.comp_apply, h3]

/-- Along the image of a path under the involution the form `dx / x` changes its sign. -/
theorem formAlong_dlog_involution (hσ : IsInversion x ℓ σ) {γ : ℝ → X} {t : ℝ}
    (hc : ContinuousAt γ t) (hγ : DifferentiableAt ℝ (chartAt ℂ (γ t) ∘ γ) t) :
    formAlong (dlog x) (σ ∘ γ) t = -formAlong (dlog x) γ t := by
  have h0 : ∀ p, x p = 0 → dlog x p = 0 := fun p hp => by
    rw [dlog, logDeriv_apply, Function.comp_apply, extChartAt_to_inv, hp, div_zero]
  by_cases hp : x (γ t) = 0
  · have h1 : dlog x ((σ ∘ γ) t) = 0 := h0 _ ((hσ.map_x _).trans (by rw [hp, inv_zero]))
    rw [formAlong, formAlong, h0 _ hp, h1]
    simp
  by_cases hx : DifferentiableAt ℂ (x ∘ (chartAt ℂ (γ t)).symm) (chartAt ℂ (γ t) (γ t))
  · exact FurtherNotions.InversionForms.formAlong_dlog_comp hσ hx hp hc hγ
  have h1 : ¬DifferentiableAt ℂ (x ∘ (chartAt ℂ (σ (γ t))).symm)
      (chartAt ℂ (σ (γ t)) (σ (γ t))) := fun h => hx (by
    have h2 := differentiableAt_involution hσ h (by rw [hσ.map_x]; exact inv_ne_zero hp)
    rwa [hσ.involutive] at h2)
  have h2 : dlog x (γ t) = 0 := logDeriv_eq_zero_of_not_differentiableAt _ _ hx
  have h3 : dlog x ((σ ∘ γ) t) = 0 := logDeriv_eq_zero_of_not_differentiableAt _ _ h1
  rw [formAlong, formAlong, h2, h3]
  simp

variable [CompactSpace X] [ConnectedSpace X] {g d : ℕ} {A B : Fin g → ℝ → X}
  {S : EynardOrantin.SpectralCurve x ℓ A B d}

/-- Along the image of a path under the involution the form `du` changes its sign. -/
theorem formAlong_du_comp (hσ : IsInversion x ℓ σ) {γ : ℝ → X}
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) : formAlong S.du (σ ∘ γ) = -formAlong S.du γ := by
  funext t
  have h1 : ∀ δ : ℝ → X, formAlong S.du δ t = formAlong (dlog x) δ t / d := fun δ =>
    div_mul_eq_mul_div _ _ _
  rw [Pi.neg_apply, h1, h1, formAlong_dlog_involution hσ hγ.continuous.continuousAt
    ((FurtherTheory.RiemannRelations.contDiffAt_chart hγ t).differentiableAt one_ne_zero), neg_div]

/-- The involution preserves the ramification points. -/
theorem involution_mem_ramification (hσ : IsInversion x ℓ σ) {a : X} :
    σ a ∈ S.ramification ↔ a ∈ S.ramification := by
  rw [S.mem_ramification, S.mem_ramification]
  obtain ⟨h1, h2⟩ := analyticAt_chart_involution hσ a
  set s := extChartAt 𝓘(ℂ) (σ a) ∘ σ ∘ (extChartAt 𝓘(ℂ) a).symm with hs
  set c := extChartAt 𝓘(ℂ) a a
  have h3 : s c = extChartAt 𝓘(ℂ) (σ a) (σ a) := by
    rw [hs, Function.comp_apply, Function.comp_apply, extChartAt_to_inv]
  have h4 : deriv s * chartCoeff (fun p => dlog x p / d) (σ a) ∘ s =ᶠ[𝓝[≠] c]
      -chartCoeff (fun p => dlog x p / d) a := by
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
    have h8 : MeromorphicAt (x ∘ (extChartAt 𝓘(ℂ) (σ a)).symm) (s c) := h3 ▸ (S.meromorphic (σ a)).1
    filter_upwards [mem_nhdsWithin_of_mem_nhds h5, mem_nhdsWithin_of_mem_nhds h6.eventuallyEq_nhds,
      h7.eventually h8.eventually_analyticAt, (S.meromorphic a).1.eventually_analyticAt,
      mem_nhdsWithin_of_mem_nhds h1.eventually_analyticAt,
      mem_nhdsWithin_of_mem_nhds (extChartAt_target_mem_nhds (I := 𝓘(ℂ)) a)]
      with z h9 h10 h11 h12 h13 h14
    have h15 := (logDeriv_congr_nhds h10).eq_of_nhds
    rw [logDeriv_comp h11.differentiableAt h13.differentiableAt,
      logDeriv_fun_zpow h12.differentiableAt, ← chartCoeff_dlog x h14, ← chartCoeff_dlog x] at h15
    · have h16 : ∀ b w, chartCoeff (fun p => dlog x p / d) b w = chartCoeff (dlog x) b w / d :=
        fun b w => div_mul_eq_mul_div _ _ _
      rw [Pi.mul_apply, Pi.neg_apply, Function.comp_apply, h16, h16, mul_comm, div_mul_eq_mul_div,
        h15, Int.cast_neg, Int.cast_one, neg_one_mul, neg_div]
    · exact (extChartAt 𝓘(ℂ) (σ a)).map_source h9
  rw [← h3, ← meromorphicOrderAt_comp_of_deriv_ne_zero h1 h2,
    ← meromorphicOrderAt_mul_of_ne_zero h1.deriv h2]
  rw [meromorphicOrderAt_congr h4, ← meromorphicOrderAt_neg]

end Supplements.RamifiedRoot
