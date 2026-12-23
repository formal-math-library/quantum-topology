/-
Finite parts of the integrals of the topological recursion from a ramification point.
-/
import Canon.Lemmas.Supplements.RamifiedRoot.CutKernel
import Canon.Lemmas.Supplements.RamifiedRoot.FiniteParts
import Canon.Lemmas.Supplements.RamifiedRoot.Involution

/-!
# The integrals of the recursion from a ramification point

The forms of the recursion have poles without residue at a ramification point `o`, and `√(u - u(o))`
is a coordinate there.  So the integrals from `o` have finite parts in this coordinate.

## Main definition

* `Supplements.RamifiedRoot.HasFiniteParts`: all finite parts in an integral over several paths
  exist.

## Main results

* `Supplements.RamifiedRoot.exists_hasFinitePart_polarForm`: the finite part of a polar form.
* `Supplements.RamifiedRoot.hasFiniteParts_form_of_mem_ramification`: those of the forms of the
  recursion.
-/

noncomputable section

open Filter Set TopologicalRecursion EynardOrantin FurtherTheory MeasureTheory
open FurtherTheory.RiemannRelations StableMappingClass.Moduli
open scoped Topology Manifold

namespace Supplements.RamifiedRoot

/-- A function whose primitive near `0` is a meromorphic function of the coordinate has a finite
part. -/
theorem exists_hasFinitePart {z f F : ℝ → ℂ} {G : ℂ → ℂ} (hz : Tendsto z (𝓝[>] 0) (𝓝[≠] 0))
    (hf : ContinuousOn f (Ioc 0 1)) (hG : MeromorphicAt G 0)
    (hF : ∀ᶠ s in 𝓝[>] 0, HasDerivAt F (f s) s ∧ F s = G (z s)) : ∃ c, HasFinitePart z f c := by
  obtain ⟨N, k, h, hh, h1⟩ := exists_eq_sum_add_analyticAt hG
  obtain ⟨s₀, hs₀ : 0 < s₀, h2⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (hF.and (Ioc_mem_nhdsGT zero_lt_one))
  have h3 : s₀ ∈ Ioc (0 : ℝ) 1 := (h2 ⟨hs₀, le_rfl⟩).2
  have hI : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, IntervalIntegrable f volume s t :=
    fun s hs t ht => (hf.mono (ordConnected_Ioc.uIcc_subset hs ht)).intervalIntegrable
  have h1' : Tendsto (fun s => h (z s)) (𝓝[>] 0) (𝓝 (h 0)) :=
    hh.continuousAt.tendsto.comp (hz.mono_right nhdsWithin_le_nhds)
  refine ⟨F s₀ + (∫ t in s₀..1, f t) - h 0, hz, fun s hs => hI s hs 1 (right_mem_Ioc.2 zero_lt_one),
    -∑ j ∈ Finset.range N, Polynomial.C (k j) * Polynomial.X ^ (j + 1), by simp,
    (tendsto_const_nhds.sub h1').congr' ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hs₀, hz.eventually h1] with s hs h4
  have h5 : s ∈ Ioc (0 : ℝ) 1 := (h2 hs).2
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI s h5 s₀ h3)
    (hI s₀ h3 1 (right_mem_Ioc.2 zero_lt_one)), intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := F) (fun t ht => ?_) (hI s h5 s₀ h3), (h2 hs).1.2, h4]
  · simp only [sub_zero, Polynomial.eval_neg, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, inv_pow]
    ring
  · rw [uIcc_of_le hs.2] at ht
    exact (h2 ⟨hs.1.trans_le ht.1, ht.2⟩).1.1

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {γ : ℝ → X}
  {z : ℝ → ℂ}

/-- Near a point of a path where a form is analytic it is continuous along the path. -/
theorem eventually_continuousAt_formAlong {η : X → ℂ} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) {t : ℝ}
    (h : AnalyticAt ℂ (chartCoeff η (γ t)) (extChartAt 𝓘(ℂ) (γ t) (γ t))) :
    ∀ᶠ s in 𝓝 t, ContinuousAt (formAlong η γ) s := by
  filter_upwards [(eventually_chart hγ t).eventually_nhds,
    (contDiffAt_chart hγ t).eventually (by simp),
    (contDiffAt_chart hγ t).continuousAt.eventually (analyticAt_formOf h).eventually_analyticAt]
    with s h1 h2 h3
  have h4 : ContinuousAt (deriv fun s => (chartMem (γ t)).1 (γ s)) s :=
    ((h2.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      (continuousAt_const (y := (1 : ℝ)))).congr (.of_forall fun _ => fderiv_apply_one_eq_deriv)
  refine ((ContinuousAt.comp (g := formOf η (chartMem (γ t)))
    (f := fun s => (chartMem (γ t)).1 (γ s)) h3.continuousAt h2.continuousAt).mul h4).congr ?_
  filter_upwards [h1] with r hr
  exact (formAlong_eq_formOf η hγ.continuous hr.1 hr.2).symm

omit [RiemannSurface X] in
/-- In the chart at its start a path that leaves this point tends to it from outside. -/
theorem tendsto_chart_nhdsNE (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (h0 : ∀ᶠ s in 𝓝[>] 0, γ s ≠ γ 0) :
    Tendsto (fun s => chartAt ℂ (γ 0) (γ s)) (𝓝[>] 0) (𝓝[≠] (extChartAt 𝓘(ℂ) (γ 0) (γ 0))) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(contDiffAt_chart hγ 0).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds, ?_⟩
  filter_upwards [h0, mem_nhdsWithin_of_mem_nhds (eventually_chart hγ 0)] with s h1 h2 h3
  exact h1 ((chartAt ℂ (γ 0)).injOn h2.1 (mem_chart_source ℂ (γ 0)) h3)

/-- Near a ramification point the root of the integral of `du` is a multiple of every square root
coordinate. -/
theorem exists_eq_mul_coordinate {η : X → ℂ} {τ : ℂ → ℂ} {D κ : ℂ}
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (hτ : AnalyticAt ℂ τ (extChartAt 𝓘(ℂ) (γ 0) (γ 0)))
    (hτ0 : τ (extChartAt 𝓘(ℂ) (γ 0) (γ 0)) = 0)
    (hτ1 : deriv τ (extChartAt 𝓘(ℂ) (γ 0) (γ 0)) ≠ 0) (hD : D ≠ 0)
    (h4 : ∀ᶠ w in 𝓝 (extChartAt 𝓘(ℂ) (γ 0) (γ 0)), chartCoeff η (γ 0) w = D * τ w * deriv τ w)
    (h0 : ∀ᶠ s in 𝓝[>] 0, γ s ≠ γ 0) (hz : ContinuousOn z (Icc 0 1)) (hκ : κ ≠ 0)
    (hz2 : ∀ s ∈ Icc (0 : ℝ) 1, κ * z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong η γ t) :
    ∃ r ≠ 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), z s = r * τ (chartAt ℂ (γ 0) (γ s)) := by
  set c := extChartAt 𝓘(ℂ) (γ 0) (γ 0) with hc
  have h1 : AnalyticAt ℂ (chartCoeff η (γ 0)) c :=
    ((analyticAt_const.fun_mul hτ).fun_mul hτ.deriv).congr (h4.mono fun w hw => hw.symm)
  have hζ : Tendsto (fun s => chartAt ℂ (γ 0) (γ s)) (𝓝 0) (𝓝 c) :=
    (contDiffAt_chart hγ 0).continuousAt.tendsto
  have h7 : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s => D / 2 * τ (chartAt ℂ (γ 0) (γ s)) ^ 2)
      (formAlong η γ s) s ∧ ContinuousAt (fun s => τ (chartAt ℂ (γ 0) (γ s))) s := by
    filter_upwards [eventually_chart hγ 0, hζ.eventually h4, hζ.eventually hτ.eventually_analyticAt]
      with s h8 h9 h10
    have h11 := h10.differentiableAt.hasDerivAt.scomp s h8.2.hasDerivAt
    refine ⟨((h11.pow 2).const_mul (D / 2)).congr_deriv ?_, h11.continuousAt⟩
    rw [formAlong_eq_formOf η hγ.continuous (e := chartMem (γ 0)) h8.1 h8.2,
      formOf_eq_chartCoeff η ((chartAt ℂ (γ 0)).map_source h8.1)]
    refine Eq.trans ?_ (congrArg (· * _) h9.symm)
    simp only [Function.comp_apply, smul_eq_mul]
    ring
  have h8 : ∀ᶠ s in 𝓝[>] (0 : ℝ), κ * z s ^ 2 = D / 2 * τ (chartAt ℂ (γ 0) (γ s)) ^ 2 := by
    obtain ⟨ε, hε, h9⟩ := Metric.eventually_nhds_iff_ball.1
      (h7.and (eventually_continuousAt_formAlong hγ h1))
    filter_upwards [Ioo_mem_nhdsGT hε, Ioc_mem_nhdsGT zero_lt_one] with s hs hs1
    have h10 : ∀ t ∈ uIcc 0 s, t ∈ Metric.ball (0 : ℝ) ε := fun t ht => by
      rw [uIcc_of_le hs.1.le] at ht
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht.1]
      exact ht.2.trans_lt hs.2
    rw [hz2 s ⟨hs1.1.le, hs1.2⟩, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => (h9 t (h10 t ht)).1.1)
      (ContinuousOn.intervalIntegrable fun t ht => (h9 t (h10 t ht)).2.continuousWithinAt)]
    have h11 : τ (chartAt ℂ (γ 0) (γ 0)) = 0 := hτ0
    rw [h11]
    ring
  have h9 : ∀ᶠ s in 𝓝[>] (0 : ℝ), τ (chartAt ℂ (γ 0) (γ s)) ≠ 0 :=
    (tendsto_chart_nhdsNE hγ h0).eventually (hτ.differentiableAt.hasDerivAt.eventually_ne hτ1)
  obtain ⟨q, hq⟩ : ∃ q, q ^ 2 = D / (2 * κ) := ⟨_, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  have hq0 : q ≠ 0 := fun h => by
    rw [h, zero_pow two_ne_zero, eq_comm, div_eq_zero_iff] at hq
    exact hq.elim hD (mul_ne_zero two_ne_zero hκ)
  obtain ⟨ε, hε : 0 < ε, h10⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((h7.filter_mono nhdsWithin_le_nhds).and (h8.and (h9.and (Ioc_mem_nhdsGT zero_lt_one))))
  have h12 : EqOn (z ^ 2) ((fun s => q * τ (chartAt ℂ (γ 0) (γ s))) ^ 2) (Ioo 0 ε) := by
    intro s hs
    have h11 := (h10 hs).2.1
    simp only [Pi.pow_apply, mul_pow, hq]
    field_simp
    linear_combination 2 * h11
  rcases isPreconnected_Ioo.eq_or_eq_neg_of_sq_eq
    (hz.mono fun s hs => Ioc_subset_Icc_self (h10 hs).2.2.2)
    (fun s hs => (continuousAt_const.mul (h10 hs).1.2).continuousWithinAt) h12
    (fun hs => mul_ne_zero hq0 (h10 hs).2.2.1) with h11 | h11
  · exact ⟨q, hq0, by filter_upwards [Ioo_mem_nhdsGT hε] with s hs using h11 hs⟩
  · refine ⟨-q, neg_ne_zero.2 hq0, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hε] with s hs
    rw [h11 hs, Pi.neg_apply, neg_mul, Pi.mul_apply]

/-- Near a ramification point the integral of `du` is the square of a coordinate. -/
theorem exists_coordinate {η : X → ℂ} {σ : ℂ → ℂ} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ)
    (hη : IsDeckInvolution (chartCoeff η (γ 0)) (extChartAt 𝓘(ℂ) (γ 0) (γ 0)) σ)
    (h0 : ∀ᶠ s in 𝓝[>] 0, γ s ≠ γ 0) (hz : ContinuousOn z (Icc 0 1)) {κ : ℂ} (hκ : κ ≠ 0)
    (hz2 : ∀ s ∈ Icc (0 : ℝ) 1, κ * z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong η γ t) :
    Tendsto z (𝓝[>] 0) (𝓝[≠] 0) ∧ ∃ Θ : ℂ → ℂ, AnalyticAt ℂ Θ 0 ∧
      Θ 0 = chartAt ℂ (γ 0) (γ 0) ∧ ∀ᶠ s in 𝓝[>] 0, chartAt ℂ (γ 0) (γ s) = Θ (z s) := by
  obtain ⟨-, -, -, -, h1, h2, h3⟩ := hη
  obtain ⟨τ, hτ, hτ0, hτ1, h4⟩ := exists_squareRootCoordinate h1 h2 h3
  have hτ1' : deriv τ (extChartAt 𝓘(ℂ) (γ 0) (γ 0)) ≠ 0 := hτ1 ▸ one_ne_zero
  obtain ⟨Φ, hΦ, hΦ0, -, h5, -⟩ := exists_localInverse hτ hτ1'
  rw [hτ0] at hΦ hΦ0
  obtain ⟨r, hr, h6⟩ := exists_eq_mul_coordinate hγ hτ hτ0 hτ1' h3 h4 h0 hz hκ hz2
  have h7 := tendsto_chart_nhdsNE hγ h0
  have hΦr : AnalyticAt ℂ (fun w => Φ (w / r)) 0 :=
    AnalyticAt.fun_comp (g := Φ) (f := fun w => w / r) (by rwa [zero_div]) (by fun_prop)
  refine ⟨tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩, fun w => Φ (w / r), hΦr,
    (congrArg Φ (zero_div r)).trans hΦ0, ?_⟩
  · have h8 := ((hτ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp h7).const_mul r
    rw [hτ0, mul_zero] at h8
    exact h8.congr' (h6.mono fun s hs => hs.symm)
  · filter_upwards [h7.eventually (hτ.differentiableAt.hasDerivAt.eventually_ne hτ1'), h6]
      with s h8 h9
    rw [h9]
    exact mul_ne_zero hr h8
  · filter_upwards [h6, (h7.mono_right nhdsWithin_le_nhds).eventually h5] with s h8 h9
    rw [h8, mul_div_cancel_left₀ _ hr, h9]

variable [CompactSpace X] [ConnectedSpace X] {g : ℕ} {A B : Fin g → ℝ → X} {x ℓ : X → ℂ} {d : ℕ}
  {S : SpectralCurve x ℓ A B d} {σ : X → X}

/-- The polar forms have meromorphic primitives, as they have no residues. -/
theorem exists_meromorphicAt_primitive {φ : X → ℂ} (hφ : φ ∈ polarForms S) (a : X) :
    ∃ G : ℂ → ℂ, MeromorphicAt G (extChartAt 𝓘(ℂ) a a) ∧
      ∀ᶠ w in 𝓝[≠] (extChartAt 𝓘(ℂ) a a), HasDerivAt G (chartCoeff φ a w) w := by
  obtain ⟨b, -, k, rfl⟩ := hφ
  obtain ⟨r, h, hh, h1⟩ : ∃ (r : ℂ) (h : ℂ → ℂ), AnalyticAt ℂ h (extChartAt 𝓘(ℂ) a a) ∧
      ∀ᶠ w in 𝓝[≠] (extChartAt 𝓘(ℂ) a a), chartCoeff (polarForm S.bergman b k) a w =
        r * ((k + 1) / (w - extChartAt 𝓘(ℂ) a a) ^ (k + 2)) + h w := by
    by_cases hab : a = b
    · subst hab
      obtain ⟨h, hh, h1⟩ := exists_polarForm_eq S.isNormalised a k
      exact ⟨1, h, hh, by simpa only [one_mul] using h1⟩
    · exact ⟨0, _, analyticAt_polarForm S.isNormalised hab k, .of_forall fun w => by simp⟩
  obtain ⟨H, hH, h2, -⟩ := exists_valueDiff_eq_sub hh
  refine ⟨fun w => r * -((w - extChartAt 𝓘(ℂ) a a) ^ (k + 1))⁻¹ + H w,
    ((MeromorphicAt.const r _).fun_mul ((analyticAt_id.fun_sub analyticAt_const).fun_pow
      (k + 1)).meromorphicAt.fun_inv.fun_neg).fun_add hH.meromorphicAt, ?_⟩
  filter_upwards [h1, mem_nhdsWithin_of_mem_nhds h2,
    mem_nhdsWithin_of_mem_nhds hH.eventually_analyticAt, self_mem_nhdsWithin]
    with w h3 h4 h5 (h6 : w ≠ _)
  have h7 : w - extChartAt 𝓘(ℂ) a a ≠ 0 := sub_ne_zero.2 h6
  have h8 := ((((hasDerivAt_id w).sub_const (extChartAt 𝓘(ℂ) a a)).fun_pow (k + 1)).fun_inv
    (pow_ne_zero _ h7)).fun_neg.const_mul r
  refine (h8.fun_add h5.differentiableAt.hasDerivAt).congr_deriv ?_
  rw [h3, h4]
  simp only [id, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_one]
  refine congrArg (· + _) (congrArg (r * ·) ?_)
  field_simp
  ring

/-- **A polar form from a ramification point.**  Its integral over a path that starts there and
does not return has a finite part in the coordinate whose square is a multiple of the integral of
`du`. -/
theorem exists_hasFinitePart_polarForm {φ : X → ℂ} (hφ : φ ∈ polarForms S)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (h0 : γ 0 ∈ S.ramification)
    (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification) (hz : ContinuousOn z (Icc 0 1)) {κ : ℂ}
    (hκ : κ ≠ 0)
    (hz2 : ∀ s ∈ Icc (0 : ℝ) 1, κ * z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t) :
    ∃ c, HasFinitePart z (formAlong φ γ) c := by
  have h2 : ∀ᶠ s in 𝓝[>] 0, γ s ≠ γ 0 := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs h
    exact h1 s hs (h ▸ h0)
  obtain ⟨hz0, Θ, hΘ, hΘ0, h3⟩ :=
    exists_coordinate hγ (S.isDeckInvolution_conj _ h0) h2 hz hκ hz2
  obtain ⟨G, hG, h4⟩ := exists_meromorphicAt_primitive hφ (γ 0)
  have h5 : ContinuousOn (formAlong φ γ) (Ioc 0 1) := by
    obtain ⟨b, hb, k, rfl⟩ := hφ
    exact continuousOn_formAlong hγ fun t ht =>
      analyticAt_polarForm S.isNormalised (ne_of_mem_of_not_mem hb (h1 t ht)).symm k
  refine exists_hasFinitePart (F := fun s => G (chartAt ℂ (γ 0) (γ s))) hz0 h5
    ((hΘ0.symm ▸ hG : MeromorphicAt G (Θ 0)).comp_analyticAt hΘ) ?_
  have h6 : ∀ᶠ s in 𝓝[>] 0, γ s ∈ (chartAt ℂ (γ 0)).source ∧
      DifferentiableAt ℝ (fun s => chartAt ℂ (γ 0) (γ s)) s :=
    (eventually_chart hγ 0).filter_mono nhdsWithin_le_nhds
  filter_upwards [h3, h6, (tendsto_chart_nhdsNE hγ h2).eventually h4] with s h8 h9 h10
  refine ⟨(h10.scomp s h9.2.hasDerivAt).congr_deriv ?_, congrArg G h8⟩
  rw [formAlong_eq_formOf φ hγ.continuous (e := chartMem (γ 0)) h9.1 h9.2,
    formOf_eq_chartCoeff φ ((chartAt ℂ (γ 0)).map_source h9.1)]
  exact mul_comm _ _

omit [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] in
/-- All finite parts exist in the finite part of an integral over several paths. -/
def HasFiniteParts (z : ℝ → ℂ) : (n : ℕ) → (Fin n → ℝ → X) → ((Fin n → X) → ℂ) → Prop
  | 0, _, _ => True
  | n + 1, γ, f => (∀ t ∈ Ioc (0 : ℝ) 1,
      HasFiniteParts z n (Fin.tail γ) fun q => f (Fin.cons (γ 0 t) q)) ∧
    ∃ c, HasFinitePart z (formAlong
      (fun p => iteratedFinitePart z n (Fin.tail γ) fun q => f (Fin.cons p q)) (γ 0)) c

omit [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] in
/-- This is so for sums of products of one-forms that have finite parts. -/
theorem hasFiniteParts_of_eq {A : Type*} [Fintype A] (hz : Tendsto z (𝓝[>] 0) (𝓝[≠] 0)) {n : ℕ}
    {γ : Fin n → ℝ → X} {f : (Fin n → X) → ℂ} {φ : A → Fin n → X → ℂ} {k : A → ℂ}
    {c : A → Fin n → ℂ} (hf : ∀ q : Fin n → X, (∀ i, q i ∈ γ i '' Ioc 0 1) →
      f q = ∑ a, k a * ∏ i, φ a i (q i))
    (hc : ∀ a i, HasFinitePart z (formAlong (φ a i) (γ i)) (c a i)) : HasFiniteParts z n γ f := by
  induction n generalizing k with
  | zero => trivial
  | succ n ih =>
    have h0 : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ q : Fin n → X, (∀ i, q i ∈ Fin.tail γ i '' Ioc 0 1) →
        f (Fin.cons (γ 0 t) q) = ∑ a, k a * φ a 0 (γ 0 t) * ∏ i, φ a i.succ (q i) :=
      fun t ht q hq => by
        rw [hf _ (Fin.cases ⟨t, ht, rfl⟩ hq)]
        simp [Fin.prod_univ_succ, mul_assoc]
    refine ⟨fun t ht => ih (φ := fun a i => φ a i.succ) (h0 t ht) fun a i => hc a i.succ, _,
      (hasFinitePart_sum (fun a => k a * ∏ i, c a (Fin.succ i)) hz fun a => hc a 0).congr
        fun t ht => ?_⟩
    refine Eq.trans ?_ (congrArg (· * velocity (γ 0) t) (iteratedFinitePart_eq hz (h0 t ht)
      fun a i => hc a i.succ)).symm
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show formAlong (φ a 0) (γ 0) t = φ a 0 (γ 0 t) * velocity (γ 0) t from rfl]
    ring

/-- All finite parts of the forms of the recursion exist if those of the polar forms do. -/
theorem hasFiniteParts_form (hz : Tendsto z (𝓝[>] 0) (𝓝[≠] 0)) {h n : ℕ} (hn : 2 < 2 * h + n)
    {γ : Fin n → ℝ → X} (h1 : ∀ i, ∀ s ∈ Ioc (0 : ℝ) 1, γ i s ∉ S.ramification)
    (h2 : ∀ i, ∀ φ ∈ polarForms S, ∃ c, HasFinitePart z (formAlong φ (γ i)) c) :
    HasFiniteParts z n γ (S.form h n) := by
  obtain ⟨v, hv, h3⟩ := exists_form_eq S hn
  obtain ⟨N, k, φ, hφ, h4⟩ := exists_eq_sum_of_mem_productSpan hv
  choose c hc using fun a i => h2 i (φ a i) (hφ a i)
  refine hasFiniteParts_of_eq (k := k) hz (fun q hq => ?_) hc
  rw [h3 q fun i => ?_, h4]
  obtain ⟨t, ht, h5⟩ := hq i
  exact h5 ▸ h1 i t ht

/-- Let the path `γ` start at a ramification point `o` and meet none after it, and let `z` be
`√(u - u(o))` along `γ`.  Then `γ`, its image under the involution and the cycles `B i` meet no
ramification point after their start, and the polar forms have finite parts along them. -/
theorem exists_hasFinitePart_of_mem_ramification (hσ : IsInversion x ℓ σ)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (h0 : γ 0 ∈ S.ramification)
    (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification)
    (hB : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, B i s ∉ S.ramification) (hz : ContinuousOn z (Icc 0 1))
    (hz2 : ∀ s ∈ Icc (0 : ℝ) 1, z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t) :
    Tendsto z (𝓝[>] 0) (𝓝[≠] 0) ∧ ∀ i : Fin 2 ⊕ Fin g,
      (∀ s ∈ Ioc (0 : ℝ) 1, Sum.elim ![γ, σ ∘ γ] B i s ∉ S.ramification) ∧
        ∀ φ ∈ polarForms S, ∃ c, HasFinitePart z (formAlong φ (Sum.elim ![γ, σ ∘ γ] B i)) c := by
  have h2 : ∀ᶠ s in 𝓝[>] 0, γ s ≠ γ 0 := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs h
    exact h1 s hs (h ▸ h0)
  have hz1 : ∀ s ∈ Icc (0 : ℝ) 1, 1 * z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t := by
    simpa only [one_mul] using hz2
  have hz3 : ∀ s ∈ Icc (0 : ℝ) 1, -1 * z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du (σ ∘ γ) t := by
    intro s hs
    simp only [formAlong_du_comp hσ hγ, Pi.neg_apply, intervalIntegral.integral_neg, ← hz2 s hs,
      neg_one_mul]
  have h3 : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (σ ∘ γ) :=
    ((contMDiff_real hσ.contMDiff).of_le le_top).comp hγ
  have hz0 := (exists_coordinate hγ (S.isDeckInvolution_conj _ h0) h2 hz one_ne_zero hz1).1
  refine ⟨hz0, ?_⟩
  rintro (i | i)
  · fin_cases i
    · exact ⟨h1, fun φ hφ => exists_hasFinitePart_polarForm hφ hγ h0 h1 hz one_ne_zero hz1⟩
    · have h4 : ∀ s ∈ Ioc (0 : ℝ) 1, (σ ∘ γ) s ∉ S.ramification := fun s hs h =>
        h1 s hs ((involution_mem_ramification hσ).1 h)
      exact ⟨h4, fun φ hφ => exists_hasFinitePart_polarForm hφ h3
        ((involution_mem_ramification hσ).2 h0) h4 hz (neg_ne_zero.2 one_ne_zero) hz3⟩
  · refine ⟨fun s hs => hB i s ⟨hs.1.le, hs.2⟩, ?_⟩
    rintro _ ⟨b, hb, k, rfl⟩
    refine ⟨_, hasFinitePart_of_intervalIntegrable hz0 (ContinuousOn.intervalIntegrable
      (continuousOn_formAlong (S.isMarking.contMDiff i).2 fun t ht => ?_))⟩
    rw [uIcc_of_le zero_le_one] at ht
    exact analyticAt_polarForm S.isNormalised (ne_of_mem_of_not_mem hb (hB i t ht)).symm k

/-- **The finite parts exist.**  Let the path `γ` start at a ramification point `o` and meet none
after it, and let `z` be `√(u - u(o))` along `γ`.  Then the integrals of the forms of the recursion
over `γ`, its image under the involution and the cycles `B i` have finite parts. -/
theorem hasFiniteParts_form_of_mem_ramification (hσ : IsInversion x ℓ σ)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (h0 : γ 0 ∈ S.ramification)
    (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification)
    (hB : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, B i s ∉ S.ramification) (hz : ContinuousOn z (Icc 0 1))
    (hz2 : ∀ s ∈ Icc (0 : ℝ) 1, z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t) {h n : ℕ}
    (hn : 2 < 2 * h + n) (e : Fin n → Fin 2 ⊕ Fin g) :
    HasFiniteParts z n (Sum.elim ![γ, σ ∘ γ] B ∘ e) (S.form h n) := by
  obtain ⟨hz0, h2⟩ := exists_hasFinitePart_of_mem_ramification hσ hγ h0 h1 hB hz hz2
  exact hasFiniteParts_form hz0 hn (fun i => (h2 (e i)).1) fun i => (h2 (e i)).2

end Supplements.RamifiedRoot
