/-
Divisors of meromorphic functions on a compact Riemann surface have degree zero.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Residue
import Canon.Lemmas.StableMappingClass.Moduli.Covers.ChartOrder

/-!
# The argument principle

A meromorphic function on a compact Riemann surface which vanishes near no point has finitely many
zeros and poles, and their orders add up to zero on every open and closed part: the residue theorem
for its logarithmic derivative.

## Main results

* `StableMappingClass.Moduli.finite_setOf_order_ne_zero`.
* `StableMappingClass.Moduli.finsum_order_eq_zero`, `finsum_mem_order_eq_zero`.
-/

open Complex Set Filter Metric
open scoped Topology ContDiff Manifold Real

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {f : X → ℂ}

/-- Next to every point a meromorphic function which is not zero nearby has order zero. -/
theorem eventually_order_eq_zero (hf : RiemannSurface.MeromorphicOn f univ) {x : X}
    (hx : RiemannSurface.order f x ≠ ⊤) :
    ∀ᶠ y in 𝓝 x, y ≠ x → RiemannSurface.order f y = 0 := by
  have h := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf x trivial)).1 hx
  have hne : ∀ᶠ w in 𝓝[≠] (chartAt ℂ x x),
      AnalyticAt ℂ (f ∘ (chartAt ℂ x).symm) w ∧ (f ∘ (chartAt ℂ x).symm) w ≠ 0 :=
    (hf x trivial).eventually_analyticAt.and h
  rw [eventually_nhdsWithin_iff] at hne
  filter_upwards [((chartAt ℂ x).continuousAt (mem_chart_source ℂ x)).eventually hne,
    (chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with y hy hys hyx
  obtain ⟨ha, h0⟩ := hy fun he => hyx <| (chartAt ℂ x).injOn hys (mem_chart_source ℂ x) he
  rw [order_eq_meromorphicOrderAt f hys]
  rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.2 h0]
  rfl

variable [CompactSpace X]

/-- The zeros and poles are finitely many. -/
theorem finite_setOf_order_ne_zero (hf : RiemannSurface.MeromorphicOn f univ)
    (hne : ∀ x, RiemannSurface.order f x ≠ ⊤) : {x | RiemannSurface.order f x ≠ 0}.Finite := by
  classical
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover _
    fun x => eventually_order_eq_zero hf (hne x)
  refine t.finite_toSet.subset fun y hy => ?_
  obtain ⟨x, hxt, hx⟩ := mem_iUnion₂.1 (ht.ge (mem_univ y))
  by_contra hyt
  exact hy (hx fun h => hyt (h ▸ hxt))

/-- The circle integrals of a logarithmic derivative give the order. -/
theorem eventually_circleIntegral_logDeriv {G : ℂ → ℂ} {c : ℂ} {m : ℤ} (hG : MeromorphicAt G c)
    (hm : meromorphicOrderAt G c = m) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (∮ z in C(c, r), deriv G z / G z) = 2 * π * I * m := by
  obtain ⟨h, ha, h0, heq⟩ := (meromorphicOrderAt_eq_int_iff hG).1 hm
  have hev : ∀ᶠ z in 𝓝[≠] c, deriv G z / G z = m * (z - c)⁻¹ + deriv h z / h z := by
    filter_upwards [eventually_nhdsNE_eventually_nhds_iff.2 heq, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ha.eventually_analyticAt),
      mem_nhdsWithin_of_mem_nhds (ha.continuousAt.eventually_ne h0)] with z hz hzc hza hz0
    have hzc' : z - c ≠ 0 := sub_ne_zero.2 hzc
    have hd : DifferentiableAt ℂ (fun w => (w - c) ^ m) z :=
      DifferentiableAt.zpow (by fun_prop) (Or.inl hzc')
    have hderiv : deriv (fun w => (w - c) ^ m) z = m * (z - c) ^ (m - 1) := by
      rw [deriv_comp_sub_const (f := fun w : ℂ => w ^ m), deriv_zpow]
    have hz' : G =ᶠ[𝓝 z] fun w => (w - c) ^ m • h w := hz
    rw [hz'.deriv_eq, hz'.eq_of_nhds]
    simp only [smul_eq_mul]
    rw [deriv_fun_mul hd hza.differentiableAt, hderiv, zpow_sub_one₀ hzc']
    field_simp [zpow_ne_zero m hzc']
  have hq : ∀ᶠ z in 𝓝 c, AnalyticAt ℂ (fun z => deriv h z / h z) z := by
    filter_upwards [ha.eventually_analyticAt, ha.continuousAt.eventually_ne h0] with z hza hz0
    exact hza.deriv.div hza hz0
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((eventually_nhdsWithin_iff.1 hev).and hq)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε)] with r hr hrε
  have hsub : closedBall c r ⊆ ball c ε := closedBall_subset_ball hrε
  have hint : (∮ z in C(c, r), deriv h z / h z) = 0 :=
    (DiffContOnCl.mk_ball (fun z hz => (hball z (hsub (ball_subset_closedBall hz))).2
        |>.differentiableAt.differentiableWithinAt)
      fun z hz => (hball z (hsub hz)).2.continuousAt.continuousWithinAt).circleIntegral_eq_zero
      hr.le
  have hci : CircleIntegrable (fun z => deriv h z / h z) c r :=
    ContinuousOn.circleIntegrable hr.le fun z hz =>
      (hball z (hsub (sphere_subset_closedBall hz))).2.continuousAt.continuousWithinAt
  have hci' : CircleIntegrable (fun z => (m : ℂ) * (z - c)⁻¹) c r :=
    ContinuousOn.circleIntegrable hr.le fun z hz =>
      (continuousWithinAt_const.mul ((continuousWithinAt_id.sub continuousWithinAt_const).inv₀
        (sub_ne_zero.2 (ne_of_mem_sphere hz hr.ne'))))
  rw [circleIntegral.integral_congr hr.le (g := fun z => m * (z - c)⁻¹ + deriv h z / h z)
    fun z hz => (hball z (hsub (sphere_subset_closedBall hz))).1
      (ne_of_mem_sphere hz hr.ne'),
    circleIntegral.integral_add hci' hci, hint, circleIntegral.integral_const_mul,
    circleIntegral.integral_sub_center_inv _ hr.ne']
  ring

/-- **The argument principle.**  The orders of a meromorphic function which is nowhere locally
zero add up to zero. -/
theorem finsum_order_eq_zero (hf : RiemannSurface.MeromorphicOn f univ)
    (hne : ∀ x, RiemannSurface.order f x ≠ ⊤) :
    ∑ᶠ x, (RiemannSurface.order f x).untop₀ = 0 := by
  classical
  obtain ⟨g, hord, hgm, hgh, -⟩ := exists_holomorphic_representative hf
  set P := (finite_setOf_order_ne_zero hf hne).toFinset with hP
  have hnot : ∀ x, x ∉ P → RiemannSurface.order f x = 0 := fun x hx => by simpa [hP] using hx
  -- the representative is holomorphic and not zero off `P`
  have hana : ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, e.1.symm z ∉ P →
      AnalyticAt ℂ (g ∘ e.1.symm) z ∧ g (e.1.symm z) ≠ 0 := by
    intro e z hz hzP
    refine ⟨Complex.analyticAt_iff_eventually_differentiableAt.2 ?_, ?_⟩
    · have hfin : ∀ᶠ w in 𝓝 z, e.1.symm w ∉ P :=
        (e.1.continuousAt_symm hz).preimage_mem_nhds
          (P.finite_toSet.isClosed.isOpen_compl.mem_nhds hzP)
      filter_upwards [hfin, e.1.open_target.mem_nhds hz] with w hwP hw
      exact mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (I' := 𝓘(ℂ)) w
        (hgh _ (hnot _ hwP).ge)
        (((contMDiffOn_symm_of_mem_maximalAtlas (n := ω) (IsManifold.subset_maximalAtlas e.2)
          ).mdifferentiableOn (by simp) w hw).mdifferentiableAt (e.1.open_target.mem_nhds hw)))
    · intro h0
      set x := e.1.symm z
      have ha : AnalyticAt ℂ (g ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
        analyticAt_chart (mem_chart_source ℂ x) <| by
          filter_upwards [P.finite_toSet.isClosed.isOpen_compl.mem_nhds hzP] with y hy
          exact hgh y (hnot y hy).ge
      have h1 : meromorphicOrderAt (g ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = 0 :=
        (hord x).trans (hnot x hzP)
      rw [ha.meromorphicOrderAt_eq] at h1
      have h2 : analyticOrderAt (g ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 :=
        analyticOrderAt_ne_zero.2 ⟨ha, by simp [mem_chart_source, h0]⟩
      generalize analyticOrderAt (g ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = k at h1 h2
      cases k with
      | top => simp at h1
      | coe k =>
        simp only [ENat.map_natCast] at h1
        exact h2 (by exact_mod_cast h1)
  set θ : atlas ℂ X → ℂ → ℂ := fun e z => deriv (g ∘ e.1.symm) z / g (e.1.symm z)
  have hθ : ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, e.1.symm z ∉ P → AnalyticAt ℂ (θ e) z :=
    fun e z hz hzP => (hana e z hz hzP).1.deriv.div (hana e z hz hzP).1 (hana e z hz hzP).2
  have hθt : ∀ e e' : atlas ℂ X, ∀ z ∈ (e'.1.symm.trans e.1).source, e'.1.symm z ∉ P →
      θ e' z = θ e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z := by
    intro e e' z hz hzP
    have hz' : z ∈ e'.1.target ∧ e'.1.symm z ∈ e.1.source := by
      simpa [OpenPartialHomeomorph.trans_source] using hz
    have hw : (e'.1.symm.trans e.1) z ∈ e.1.target := e.1.map_source hz'.2
    have hev : g ∘ e'.1.symm =ᶠ[𝓝 z] (g ∘ e.1.symm) ∘ (e'.1.symm.trans e.1) := by
      filter_upwards [(e'.1.symm.trans e.1).open_source.mem_nhds hz] with y hy
      simp only [Function.comp_apply, symm_transition e e' hy]
    have hs := symm_transition e e' hz
    simp only [θ]
    rw [hev.deriv_eq, deriv_comp _ ((hana e _ hw (hs ▸ hzP)).1.differentiableAt)
      (differentiableAt_transition e e' hz), hs]
    ring
  have hlog : ∀ x ∈ P, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (∮ z in C(chartAt ℂ x x, r), θ ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ z) =
        2 * π * I * (RiemannSurface.order f x).untop₀ := fun x _ => by
    have hm : meromorphicOrderAt (g ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) =
        ((RiemannSurface.order f x).untop₀ : ℤ) := by
      rw [WithTop.coe_untop₀_of_ne_top (hne x)]
      exact hord x
    exact eventually_circleIntegral_logDeriv (hgm x) hm
  obtain ⟨r, hr⟩ := ((sum_circleIntegral_eq_zero P hθ hθt).and
    ((Finset.eventually_all P).2 hlog)).exists
  have hsum := hr.1
  rw [Finset.sum_congr rfl hr.2, ← Finset.mul_sum, mul_eq_zero] at hsum
  rw [finsum_eq_sum_of_support_subset _ (s := P) fun x hx => ?_]
  · exact_mod_cast hsum.resolve_left (by simp [Real.pi_ne_zero])
  · by_contra h
    exact hx (by simp [hnot x h])

/-- The orders add up to zero on each open and closed part. -/
theorem finsum_mem_order_eq_zero {K : Set X} (hK : IsClopen K)
    (hf : RiemannSurface.MeromorphicOn f univ)
    (hne : ∀ x ∈ K, RiemannSurface.order f x ≠ ⊤) :
    ∑ᶠ x ∈ K, (RiemannSurface.order f x).untop₀ = 0 := by
  classical
  have hev : ∀ x, ∀ᶠ w in 𝓝[≠] (chartAt ℂ x x), (K.piecewise f 1 ∘ (chartAt ℂ x).symm) w =
      (if x ∈ K then f ∘ (chartAt ℂ x).symm else 1) w := fun x => by
    have hc : Tendsto (chartAt ℂ x).symm (𝓝 (chartAt ℂ x x)) (𝓝 x) := by
      have := (chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)
      rwa [ContinuousAt, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at this
    by_cases hx : x ∈ K
    · filter_upwards [nhdsWithin_le_nhds (hc (hK.2.mem_nhds hx))] with w hw
      simp [hx, show (chartAt ℂ x).symm w ∈ K from hw]
    · filter_upwards [nhdsWithin_le_nhds (hc (hK.1.isOpen_compl.mem_nhds hx))] with w hw
      simp [hx, show (chartAt ℂ x).symm w ∉ K from hw]
  have hmer : RiemannSurface.MeromorphicOn (K.piecewise f 1) univ := fun x _ => by
    refine MeromorphicAt.congr ?_ ((hev x).mono fun w hw => hw.symm)
    by_cases hx : x ∈ K
    · rw [if_pos hx]
      exact hf x trivial
    · rw [if_neg hx]
      exact MeromorphicAt.const (1 : ℂ) _
  have hord : ∀ x, RiemannSurface.order (K.piecewise f 1) x =
      if x ∈ K then RiemannSurface.order f x else 0 := fun x => by
    rw [RiemannSurface.order, meromorphicOrderAt_congr (hev x)]
    by_cases hx : x ∈ K
    · simp [hx, RiemannSurface.order]
    · simp only [if_neg hx]
      have h1 : AnalyticAt ℂ (1 : ℂ → ℂ) (chartAt ℂ x x) := analyticAt_const
      rw [h1.meromorphicOrderAt_eq, h1.analyticOrderAt_eq_zero.2 one_ne_zero]
      rfl
  have h := finsum_order_eq_zero hmer fun x => by
    rw [hord]
    split_ifs with hx
    · exact hne x hx
    · exact WithTop.zero_ne_top
  rw [← h]
  refine finsum_congr fun x => ?_
  rw [hord]
  by_cases hx : x ∈ K <;> simp [hx]

end StableMappingClass.Moduli
