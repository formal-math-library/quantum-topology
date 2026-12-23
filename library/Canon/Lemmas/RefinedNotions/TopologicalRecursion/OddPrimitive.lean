/-
Odd primitives of forms from a ramification point.
-/
import Canon.Lemmas.Supplements.RamifiedRoot.RamifiedBase

/-!
# Odd primitives from a ramification point

Near a simple ramification point `o` a function that changes its sign under the conjugation of the
two sheets is an odd Laurent series in `√(u - u(o))`.  So it has no constant term, and the finite
part of the integral of its differential from `o` to `p` is its value at `p`.

## Main results

* `RefinedNotions.TopologicalRecursion.hasFinitePart_of_odd`: functions of the coordinate.
* `RefinedNotions.TopologicalRecursion.finitePart_eq_of_odd`: functions on the curve.
-/

noncomputable section

open Filter Set TopologicalRecursion EynardOrantin FurtherTheory Supplements.RamifiedRoot
open FurtherTheory.RiemannRelations StableMappingClass.Moduli
open scoped Topology Manifold ContDiff

namespace RefinedNotions.TopologicalRecursion

/-- The finite part of an integrand whose primitive `F` is near `0` an odd meromorphic function of
the coordinate is the value of `F` at the end. -/
theorem hasFinitePart_of_odd {z f F : ℝ → ℂ} {G : ℂ → ℂ} (hz : Tendsto z (𝓝[>] 0) (𝓝[≠] 0))
    (hF : ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt F (f t) t) (hf : ContinuousOn f (Ioc 0 1))
    (hG : MeromorphicAt G 0) (hodd : ∀ᶠ w in 𝓝[≠] 0, G (-w) = -G w)
    (hFG : ∀ᶠ s in 𝓝[>] 0, F s = G (z s)) : HasFinitePart z f (F 1) := by
  obtain ⟨N, k, h, hh, h1⟩ := exists_eq_sum_add_analyticAt hG
  have hn : Tendsto (fun s => -z s) (𝓝[>] 0) (𝓝[≠] 0) := by
    obtain ⟨h2, h3⟩ := tendsto_nhdsWithin_iff.1 hz
    exact tendsto_nhdsWithin_iff.2
      ⟨neg_zero (G := ℂ) ▸ h2.neg, h3.mono fun s hs => neg_ne_zero.2 hs⟩
  have hl {y : ℝ → ℂ} (hy : Tendsto y (𝓝[>] 0) (𝓝[≠] 0)) :
      Tendsto (fun s => h (y s)) (𝓝[>] 0) (𝓝 (h 0)) :=
    hh.continuousAt.tendsto.comp (hy.mono_right nhdsWithin_le_nhds)
  have e1 := hasFinitePart_of_hasDerivAt hz hF hf
    (∑ j ∈ Finset.range N, Polynomial.C (k j) * Polynomial.X ^ (j + 1)) (by simp)
    (d := h 0) ((hl hz).congr' (by
      filter_upwards [hFG, hz.eventually h1] with s h2 h3
      rw [h2, h3]
      simp [Polynomial.eval_finsetSum]))
  have e2 := hasFinitePart_of_hasDerivAt hz hF hf
    (-∑ j ∈ Finset.range N, Polynomial.C (k j) * (-Polynomial.X) ^ (j + 1))
    (by simp [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_finsetSum])
    (d := -h 0) ((hl hn).neg.congr' (by
      filter_upwards [hFG, hz.eventually hodd, hn.eventually h1] with s h2 h3 h4
      rw [h2, ← neg_eq_iff_eq_neg.2 h3, h4]
      simp only [sub_zero, Polynomial.eval_neg, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ← inv_neg, inv_pow]
      ring))
  have e3 := e1.unique e2
  have e4 : h 0 = 0 := by linear_combination -(1 / 2) * e3
  rwa [e4, sub_zero] at e1

/-- Let `σ` be an involution at `c` that keeps the form `f dw`, and let `Θ` be a coordinate in which
the primitive of this form is the square.  Then `Θ` turns the sign into `σ`.  It is enough to know
the primitive along a path `y` from `c`. -/
theorem eventually_comp_neg_eq {Θ σ f : ℂ → ℂ} {c : ℂ} {z y : ℝ → ℂ}
    (hz : Tendsto z (𝓝[>] 0) (𝓝[≠] 0)) (hΘ : AnalyticAt ℂ Θ 0) (hΘ0 : Θ 0 = c)
    (hΘ1 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), Θ w ≠ c) (hσ0 : σ c = c) (hσ : AnalyticAt ℂ σ c)
    (hσ1 : deriv σ c = -1) (hf : AnalyticAt ℂ f c)
    (hσf : ∀ᶠ w in 𝓝 c, f (σ w) * deriv σ w = f w) (hy : ContDiffAt ℝ 1 y 0) (hy0 : y 0 = c)
    (hyz : ∀ᶠ s in 𝓝[>] (0 : ℝ), y s = Θ (z s))
    (hz2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), z s ^ 2 = ∫ t in (0 : ℝ)..s, f (y t) * deriv y t) :
    ∀ᶠ w in 𝓝 (0 : ℂ), Θ (-w) = σ (Θ w) := by
  obtain ⟨r, hr, hfr⟩ := Metric.eventually_nhds_iff_ball.1 hf.eventually_analyticAt
  have hfd : DifferentiableOn ℂ f (Metric.ball c r) := fun w hw =>
    (hfr w hw).differentiableAt.differentiableWithinAt
  obtain ⟨U, hU⟩ : ∃ U : ℂ → ℂ, ∀ w ∈ Metric.ball c r, HasDerivAt U (f w) w :=
    hfd.isExactOn_ball
  have hB : Metric.ball c r ∈ 𝓝 c := Metric.ball_mem_nhds c hr
  have hUd : DifferentiableOn ℂ U (Metric.ball c r) := fun w hw =>
    (hU w hw).differentiableAt.differentiableWithinAt
  have hUa : AnalyticAt ℂ U c := hUd.analyticAt hB
  have hσt := hσ.continuousAt.tendsto
  rw [hσ0] at hσt
  have hΘt := hΘ.continuousAt.tendsto
  rw [hΘ0] at hΘt
  have hyt := hy.continuousAt.tendsto
  rw [hy0] at hyt
  have e1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), U (Θ (z s)) - U c = z s ^ 2 := by
    obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1
      ((hy.eventually (by simp)).and (hyt.eventually_mem hB))
    filter_upwards [hyz, hz2, Ioo_mem_nhdsGT hε] with s h2 h3 h4
    have h5 : ∀ t ∈ uIcc 0 s, t ∈ Metric.ball (0 : ℝ) ε := fun t ht => by
      rw [uIcc_of_le h4.1.le] at ht
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact ht.2.trans_lt h4.2
    have h6 : ∀ t ∈ uIcc 0 s, HasDerivAt (U ∘ y) (f (y t) * deriv y t) t := fun t ht =>
      (hU _ (h1 t (h5 t ht)).2).comp t
        ((h1 t (h5 t ht)).1.differentiableAt (by simp)).hasDerivAt
    have h7 : ContinuousOn (fun t => f (y t) * deriv y t) (uIcc 0 s) := fun t ht => by
      obtain ⟨h8, h9⟩ := h1 t (h5 t ht)
      have h10 : ContDiffAt ℝ 0 (fderiv ℝ y) t := h8.fderiv_right (by simp)
      have h11 : ContinuousAt (fun t => fderiv ℝ y t 1) t :=
        h10.continuousAt.clm_apply continuousAt_const
      exact (((hfr _ h9).continuousAt.comp h8.continuousAt).mul h11).continuousWithinAt
    have h8 := intervalIntegral.integral_eq_sub_of_hasDerivAt h6 h7.intervalIntegrable
    rw [h3, h8]
    simp only [Function.comp_apply, hy0, h2]
  have e2 : ∀ᶠ w in 𝓝 (0 : ℂ), U (Θ w) - U c = w ^ 2 := by
    have h1 : AnalyticAt ℂ (fun w => U (Θ w) - U c) 0 :=
      (hUa.comp_of_eq hΘ hΘ0).sub analyticAt_const
    have h2 : AnalyticAt ℂ (fun w : ℂ => w ^ 2) 0 := analyticAt_id.pow 2
    refine (h1.eventually_eq_or_eventually_ne h2).resolve_right fun h3 => ?_
    obtain ⟨s, h4, h5⟩ := (e1.and (hz.eventually h3)).exists
    exact h5 h4
  have e3 : ∀ᶠ w in 𝓝 c, U (σ w) = U w := by
    have h1 : ∀ᶠ w in 𝓝 c, w ∈ Metric.ball c r := hB
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1
      (((hσt.eventually_mem hB).and h1).and (hσ.eventually_analyticAt.and hσf))
    filter_upwards [Metric.ball_mem_nhds c hε] with w hw
    have h3 : ∀ v ∈ Metric.ball c ε,
        HasDerivWithinAt (fun v => U (σ v) - U v) 0 (Metric.ball c ε) v := fun v hv => by
      obtain ⟨⟨h4, h5⟩, h6, h7⟩ := h2 v hv
      have h8 := ((hU _ h4).comp v h6.differentiableAt.hasDerivAt).sub (hU v h5)
      rw [h7, sub_self] at h8
      exact h8.hasDerivWithinAt
    have h4 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ => (0 : ℂ))
      (C := 0) h3 (fun _ _ => by simp) (convex_ball c ε) (Metric.mem_ball_self hε) hw
    simp only [zero_mul, norm_le_zero_iff, hσ0, sub_self, sub_zero, sub_eq_zero] at h4
    exact h4
  have e4 : ∀ᶠ w in 𝓝[≠] c, σ w ≠ w := by
    refine (hσ.eventually_eq_or_eventually_ne analyticAt_id).resolve_left fun h => ?_
    have h1 : deriv σ c = deriv id c := Filter.EventuallyEq.deriv_eq h
    rw [hσ1, deriv_id] at h1
    norm_num at h1
  have e5 : 𝓝 c ≤ Filter.map Θ (𝓝 0) := by
    rw [← hΘ0]
    refine hΘ.eventually_constant_or_nhds_le_map_nhds.resolve_left fun h => ?_
    obtain ⟨w, h1, h2⟩ := (hΘ1.and (h.filter_mono nhdsWithin_le_nhds)).exists
    exact h1 (h2.trans hΘ0)
  have e6 := (hσt.comp hΘt).eventually_mem (e5 (Filter.image_mem_map e2))
  filter_upwards [e2, e6, hΘt.eventually e3, hΘt.eventually (eventually_nhdsWithin_iff.1 e4),
    eventually_nhdsWithin_iff.1 hΘ1] with w h3 h4 h5 h6 h7
  obtain ⟨p, h8, h9⟩ := h4
  replace h9 : Θ p = σ (Θ w) := h9
  have h10 : p ^ 2 = w ^ 2 := by
    have h11 : U (Θ p) - U c = p ^ 2 := h8
    have h12 : U (σ (Θ w)) = U (Θ w) := h5
    rw [← h11, h9, h12, h3]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h10 with h11 | h11
  · have h12 : w = 0 := by_contra fun h => h6 (h7 h) (h9.symm.trans (congrArg Θ h11))
    rw [← h9, h11, h12, neg_zero]
  · rw [← h9, h11]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {g d : ℕ} {A B : Fin g → ℝ → X}

/-- **The finite part of an odd primitive.**  Let the path `γ` start at a ramification point `o` and
meet none after it, and let `z` be `√(u - u(o))` along `γ`.  If a primitive `F` of the form `φ`
changes its sign under the conjugation of the two sheets at `o`, the finite part of the integral of
`φ` over `γ` is the value of `F` at the end of `γ`. -/
theorem finitePart_eq_of_odd (S : SpectralCurve x ℓ A B d) {γ : ℝ → X} {z : ℝ → ℂ}
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ γ) (h0 : γ 0 ∈ S.ramification)
    (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification) (hz : ContinuousOn z (Icc 0 1))
    (hz2 : ∀ s ∈ Icc (0 : ℝ) 1, z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t) {F φ : X → ℂ}
    (hF : MeromorphicAt (F ∘ (extChartAt 𝓘(ℂ) (γ 0)).symm) (extChartAt 𝓘(ℂ) (γ 0) (γ 0)))
    (hodd : ∀ᶠ w in 𝓝[≠] (extChartAt 𝓘(ℂ) (γ 0) (γ 0)),
      F ((extChartAt 𝓘(ℂ) (γ 0)).symm (S.conj (γ 0) w)) = -F ((extChartAt 𝓘(ℂ) (γ 0)).symm w))
    (hφ : ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt (F ∘ γ) (formAlong φ γ t) t)
    (hc : ContinuousOn (formAlong φ γ) (Ioc 0 1)) : finitePart z (formAlong φ γ) = F (γ 1) := by
  have hγ1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ := hγ.of_le (by simp)
  have h2 : ∀ᶠ s in 𝓝[>] 0, γ s ≠ γ 0 := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs h
    exact h1 s hs (h ▸ h0)
  obtain ⟨hz0, Θ, hΘ, hΘ0, h3⟩ := exists_coordinate hγ1 (S.isDeckInvolution_conj _ h0) h2 hz
    one_ne_zero fun s hs => (one_mul _).trans (hz2 s hs)
  have h5 : ∀ᶠ s in 𝓝[>] 0, γ s ∈ (chartAt ℂ (γ 0)).source :=
    ((eventually_chart hγ1 0).mono fun _ h => h.1).filter_mono nhdsWithin_le_nhds
  have h6 : ∀ᶠ w in 𝓝[≠] 0, Θ w ≠ chartAt ℂ (γ 0) (γ 0) := by
    refine (hΘ.eventually_eq_or_eventually_ne analyticAt_const).resolve_left fun h => ?_
    obtain ⟨s, h7, h8, h9, h10⟩ := (h2.and (h3.and (h5.and
      (hz0.eventually (h.filter_mono nhdsWithin_le_nhds))))).exists
    exact h7 ((chartAt ℂ (γ 0)).injOn h9 (mem_chart_source ℂ (γ 0)) (h8.trans h10))
  have hy : ContDiffAt ℝ 1 (fun s => chartAt ℂ (γ 0) (γ s)) 0 := by
    have h := (contMDiffAt_iff.1 (hγ1 0)).2
    exact h.contDiffAt (by simp)
  have hform : ∀ᶠ s in 𝓝 (0 : ℝ), formAlong S.du γ s =
      chartCoeff S.du (γ 0) (chartAt ℂ (γ 0) (γ s)) *
        deriv (fun t => chartAt ℂ (γ 0) (γ t)) s := by
    filter_upwards [eventually_chart hγ1 0, hy.eventually (by simp)] with s h7 h8
    have h9 := (chartAt ℂ (γ 0)).left_inv h7.1
    have h10 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 (chartAt ℂ (γ s)) (γ s) :=
      contMDiffOn_chart.contMDiffAt
        ((chartAt ℂ (γ s)).open_source.mem_nhds (mem_chart_source ℂ (γ s)))
    have h11 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 (chartAt ℂ (γ 0)).symm (chartAt ℂ (γ 0) (γ s)) :=
      contMDiffOn_chart_symm.contMDiffAt
        ((chartAt ℂ (γ 0)).open_target.mem_nhds ((chartAt ℂ (γ 0)).map_source h7.1))
    have h12 : DifferentiableAt ℂ (fun w => chartAt ℂ (γ s) ((chartAt ℂ (γ 0)).symm w))
        (chartAt ℂ (γ 0) (γ s)) :=
      (contMDiffAt_iff_contDiffAt.1 (h10.comp_of_eq h11 h9)).differentiableAt (by simp)
    have h13 := h12.hasDerivAt.comp s (h8.differentiableAt (by simp)).hasDerivAt
    have h14 : (fun t => chartAt ℂ (γ s) (γ t)) =ᶠ[𝓝 s]
        (fun w => chartAt ℂ (γ s) ((chartAt ℂ (γ 0)).symm w)) ∘
          fun t => chartAt ℂ (γ 0) (γ t) := by
      filter_upwards [hγ1.continuous.continuousAt.preimage_mem_nhds
        ((chartAt ℂ (γ 0)).open_source.mem_nhds h7.1)] with t ht
      exact congrArg (chartAt ℂ (γ s)) ((chartAt ℂ (γ 0)).left_inv ht).symm
    have h15 := (h13.congr_of_eventuallyEq h14).deriv
    change S.du (γ s) * deriv (fun t => chartAt ℂ (γ s) (γ t)) s =
      S.du ((chartAt ℂ (γ 0)).symm (chartAt ℂ (γ 0) (γ s))) *
        deriv (fun w => chartAt ℂ ((chartAt ℂ (γ 0)).symm (chartAt ℂ (γ 0) (γ s)))
          ((chartAt ℂ (γ 0)).symm w)) (chartAt ℂ (γ 0) (γ s)) *
        deriv (fun t => chartAt ℂ (γ 0) (γ t)) s
    rw [h9, h15, mul_assoc]
  have h4 : ∀ᶠ w in 𝓝 (0 : ℂ), Θ (-w) = S.conj (γ 0) (Θ w) := by
    obtain ⟨hσ0, hσ, hσ1, hσu, hu, -⟩ := S.isDeckInvolution_conj _ h0
    refine eventually_comp_neg_eq (f := chartCoeff S.du (γ 0)) hz0 hΘ hΘ0 h6 hσ0 hσ hσ1 hu hσu hy
      rfl h3 ?_
    obtain ⟨ε, hε, h7⟩ := Metric.eventually_nhds_iff_ball.1 hform
    filter_upwards [Ioo_mem_nhdsGT hε, Ioc_mem_nhdsGT zero_lt_one] with s h8 h9
    rw [hz2 s ⟨h9.1.le, h9.2⟩]
    refine intervalIntegral.integral_congr fun t ht => h7 t ?_
    rw [uIcc_of_le h8.1.le] at ht
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2.trans_lt h8.2
  have h7 : Tendsto Θ (𝓝[≠] 0) (𝓝[≠] (chartAt ℂ (γ 0) (γ 0))) := tendsto_nhdsWithin_iff.2
    ⟨hΘ0 ▸ hΘ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, h6⟩
  refine (hasFinitePart_of_odd (F := F ∘ γ) (G := (F ∘ (extChartAt 𝓘(ℂ) (γ 0)).symm) ∘ Θ) hz0 hφ hc
    ((hΘ0.symm ▸ hF : MeromorphicAt _ (Θ 0)).comp_analyticAt hΘ) ?_ ?_).finitePart_eq
  · filter_upwards [h4.filter_mono nhdsWithin_le_nhds, h7.eventually hodd] with w h8 h9
    exact (congrArg _ h8).trans h9
  · filter_upwards [h3, h5] with s h8 h9
    exact congrArg F (((chartAt ℂ (γ 0)).left_inv h9).symm.trans (congrArg _ h8))

end RefinedNotions.TopologicalRecursion
