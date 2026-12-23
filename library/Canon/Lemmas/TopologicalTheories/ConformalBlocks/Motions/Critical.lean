/-
Functions with poles at given points and simple critical points.
-/
import Canon.Lemmas.ConformalBlock.Factorisation.Separation
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Motions.PolarField
import Canon.Lemmas.StableMappingClass.Moduli.Covers.SharpSeries

/-!
# Functions with simple critical points

On a compact Riemann surface with points on every component, functions with poles at the points
take prescribed values at finitely many other points, and some such function has a pole at every
point and no degenerate critical point: to a function with poles add a small multiple of one whose
differential does not vanish at its critical points.

## Main results

* `FarTopology.ConformalBlocks.exists_function_values`: interpolation.
* `FarTopology.ConformalBlocks.exists_function_simpleCritical`: simple critical points.
-/

noncomputable section

open Set Filter CFT CFT.InsertionData StableMappingClass.Moduli
open scoped Topology Manifold ContDiff

namespace FarTopology.ConformalBlocks

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- A function with poles at the points has any order at one other point and vanishes at finitely
many further ones. -/
theorem exists_function_order (P : InsertionData X ι)
    (hx : ∀ y, ∃ i, P.point i ∈ connectedComponent y) {z : X} (hz : z ∉ range P.point)
    {T : Finset X} (hzT : z ∉ T) (k : ℕ) :
    ∃ f : X → ℂ, (∀ y ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) ∧
      (∀ i, MeromorphicAt (f ∘ (P.coord i).symm) 0) ∧
      RiemannSurface.order f z = ((k : ℤ) : WithTop ℤ) ∧
      ∀ w ∈ T, w ∉ range P.point → f w = 0 := by
  classical
  obtain ⟨j, hj⟩ := hx z
  set d : ℤ := 2 * Module.finrank ℂ (RiemannSurface.holomorphicOneForms X) + 1
  set D : X →₀ ℤ := Finsupp.single (P.point j) (d + k + T.card) + Finsupp.single z (-(k : ℤ)) +
    ∑ w ∈ T, Finsupp.single w (-1)
  have hD : ∀ y, D y = (if y = P.point j then d + k + T.card else 0) +
      (if y = z then -(k : ℤ) else 0) + if y ∈ T then -1 else 0 := fun y => by
    simp only [D, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, eq_comm (b := y),
      Finset.sum_ite_eq]
  have hzj : z ≠ P.point j := fun h => hz ⟨j, h.symm⟩
  have hdeg : d ≤ componentDegree z D := by
    have hone : ∀ y, ((connectedComponent z).indicator (1 : X → ℤ) y) ≤ 1 := fun y => by
      by_cases h : y ∈ connectedComponent z <;> simp [h]
    simp only [D, componentDegree, map_add, map_sum, Finsupp.linearCombination_single,
      indicator_of_mem mem_connectedComponent, indicator_of_mem hj, Pi.one_apply, smul_eq_mul,
      mul_one]
    have hsum : -(T.card : ℤ) ≤ ∑ w ∈ T, -1 * (connectedComponent z).indicator (1 : X → ℤ) w := by
      calc -(T.card : ℤ) = ∑ _w ∈ T, (-1 : ℤ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun w _ => by linarith [hone w]
    linarith
  obtain ⟨f, hf, hfD, hfz⟩ := hasSharpSeries (X := X) z D hdeg
  obtain ⟨u, huo, hum, hud, -⟩ := exists_holomorphic_representative hf
  have hmd : ∀ y ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u y := fun y hy =>
    hud y (le_trans (WithTop.coe_le_coe.2 (show (0 : ℤ) ≤ -D y by
      rw [hD, if_neg fun (h : y = P.point j) => hy ⟨j, h.symm⟩]
      split_ifs <;> omega)) (hfD y))
  refine ⟨u, hmd, fun i => (P.exists_expansion hum i).choose_spec.meromorphicAt, ?_,
    fun w hw hwP => ?_⟩
  · rw [huo, hfz, hD, if_neg hzj, if_pos rfl, if_neg hzT, zero_add, add_zero, neg_neg]
  · refine apply_eq_zero_of_order_pos (hmd w hwP) ?_
    rw [huo]
    refine lt_of_lt_of_le ?_ (hfD w)
    rw [hD, if_neg fun (h : w = P.point j) => hwP ⟨j, h.symm⟩,
      if_neg fun (h : w = z) => hzT (h ▸ hw), if_pos hw]
    norm_num

omit [CompactSpace X] in
/-- A function of order `0` does not vanish at the point, one of order `1` has a derivative. -/
theorem apply_ne_zero_of_order_eq {f : X → ℂ} {z : X}
    (hf : ∀ᶠ y in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) {k : ℕ} (hk : k ≤ 1)
    (h : RiemannSurface.order f z = ((k : ℤ) : WithTop ℤ)) :
    (k = 0 → f z ≠ 0) ∧ (k = 1 → chartDeriv f z ≠ 0) := by
  set e := chartAt ℂ z
  have hzs : z ∈ e.source := mem_chart_source ℂ z
  have ha : AnalyticAt ℂ (f ∘ e.symm) (e z) :=
    analyticAt_comp_symm ⟨e, chart_mem_atlas ℂ z⟩ (e.map_source hzs) (by rwa [e.left_inv hzs])
  have hord : analyticOrderAt (f ∘ e.symm) (e z) = k := by
    have h' : meromorphicOrderAt (f ∘ e.symm) (e z) = ((k : ℤ) : WithTop ℤ) := h
    rw [ha.meromorphicOrderAt_eq] at h'
    cases hn : analyticOrderAt (f ∘ e.symm) (e z) with
    | top => simp [hn] at h'
    | coe n =>
      rw [hn, ENat.map_natCast] at h'
      exact_mod_cast (WithTop.coe_inj.1 h')
  obtain ⟨u, hu, hu0, hev⟩ := ha.analyticOrderAt_eq_natCast.1 hord
  refine ⟨fun hk0 => ?_, fun hk1 => ?_⟩
  · subst hk0
    have := hev.self_of_nhds
    rw [Function.comp_apply, e.left_inv hzs, pow_zero, one_smul] at this
    rwa [this]
  · subst hk1
    rw [chartDeriv, EventuallyEq.deriv_eq hev]
    have hd := ((hasDerivAt_id (e z)).sub_const (e z)).fun_mul hu.differentiableAt.hasDerivAt
    simp only [pow_one, smul_eq_mul, id_eq] at hd ⊢
    rw [hd.deriv]
    simpa using hu0

/-- **Interpolation**: functions with poles at the points take the values of a basis at finitely
many other points. -/
theorem exists_function_values (P : InsertionData X ι)
    (hx : ∀ y, ∃ i, P.point i ∈ connectedComponent y) {T : Finset X}
    (hT : ∀ w ∈ T, w ∉ range P.point) {z : X} (hz : z ∈ T) :
    ∃ f : X → ℂ, (∀ y ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) ∧
      (∀ i, MeromorphicAt (f ∘ (P.coord i).symm) 0) ∧ f z = 1 ∧
      ∀ w ∈ T, w ≠ z → f w = 0 := by
  classical
  obtain ⟨f, hf, hfm, hfz, hfT⟩ :=
    exists_function_order P hx (hT z hz) (T := T.erase z) (Finset.notMem_erase z T) 0
  have hne : f z ≠ 0 := (apply_ne_zero_of_order_eq ?_ zero_le_one hfz).1 rfl
  · refine ⟨fun y => (f z)⁻¹ * f y, fun y hy => (hf y hy).const_smul (f z)⁻¹,
      fun i => (MeromorphicAt.const _ _).mul (hfm i), inv_mul_cancel₀ hne, fun w hw hwz => ?_⟩
    simp only [hfT w (Finset.mem_erase.2 ⟨hwz, hw⟩) (hT w hw), mul_zero]
  · filter_upwards [(Set.finite_range P.point).isClosed.isOpen_compl.mem_nhds (hT z hz)] with y hy
    exact hf y hy

omit [CompactSpace X] in
/-- The derivative of a sum with a multiple. -/
theorem chartDeriv_add_smul {f g : X → ℂ} {y : X} (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y)
    (hg : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g y) (s : ℂ) :
    chartDeriv (f + s • g) y = chartDeriv f y + s * chartDeriv g y := by
  have hd : ∀ {f : X → ℂ}, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y →
      DifferentiableAt ℂ (f ∘ (chartAt ℂ y).symm) (chartAt ℂ y y) := fun hf => by
    refine mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (I' := 𝓘(ℂ)) _ ?_
      (((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (n := ω) y)
        ).contMDiffAt ((chartAt ℂ y).open_target.mem_nhds (mem_chart_target ℂ y))
        ).mdifferentiableAt (by simp)))
    rwa [(chartAt ℂ y).left_inv (mem_chart_source ℂ y)]
  exact (((hd hf).hasDerivAt.add ((hd hg).hasDerivAt.const_mul s)).congr_of_eventuallyEq
    (.of_forall fun v => by simp)).deriv

/-- A function with poles at the points whose differential vanishes at none of finitely many other
points. -/
theorem exists_function_regular (P : InsertionData X ι)
    (hx : ∀ y, ∃ i, P.point i ∈ connectedComponent y) (T : Finset X)
    (hT : ∀ w ∈ T, w ∉ range P.point) :
    ∃ f : X → ℂ, (∀ y ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) ∧
      (∀ i, MeromorphicAt (f ∘ (P.coord i).symm) 0) ∧ ∀ w ∈ T, chartDeriv f w ≠ 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ => mdifferentiableAt_const, fun i => MeromorphicAt.const (0 : ℂ) _,
      by simp⟩
  | insert z T hzT ih =>
    obtain ⟨f, hf, hfm, hfT⟩ := ih fun w hw => hT w (Finset.mem_insert_of_mem hw)
    have hzP := hT z (Finset.mem_insert_self z T)
    obtain ⟨g, hg, hgm, hgz, -⟩ := exists_function_order P hx hzP (T := ∅) (by simp) 1
    have hgd : chartDeriv g z ≠ 0 := (apply_ne_zero_of_order_eq (by
      filter_upwards [(Set.finite_range P.point).isClosed.isOpen_compl.mem_nhds hzP] with y hy
      exact hg y hy) le_rfl hgz).2 rfl
    obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset
      (insert 0 ((insert z T).image fun w => -chartDeriv f w / chartDeriv g w))
    simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and] at hs
    refine ⟨f + s • g, fun y hy => (hf y hy).add ((hg y hy).const_smul s),
      fun i => (hfm i).add ((MeromorphicAt.const s _).mul (hgm i)), fun w hw => ?_⟩
    rw [chartDeriv_add_smul (hf w (hT w hw)) (hg w (hT w hw))]
    intro h0
    by_cases hgw : chartDeriv g w = 0
    · rw [hgw, mul_zero, add_zero] at h0
      rcases Finset.mem_insert.1 hw with rfl | hwT
      · exact hgd hgw
      · exact hfT w hwT h0
    · refine hs.2 w (Finset.mem_insert.1 hw) ?_
      rw [div_eq_iff hgw]
      linear_combination (-1) * h0

/-- A bound on the order of a function is kept by the sums with the multiples of another one for
all but one scalar. -/
theorem eventually_order_add_smul_lt {F G : ℂ → ℂ} {c : ℂ} {k : WithTop ℤ}
    (hFm : MeromorphicAt F c) (hF : meromorphicOrderAt F c < k) (hG : MeromorphicAt G c) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), meromorphicOrderAt (F + s • G) c < k := by
  by_cases hex : ∃ r : ℂ, k ≤ meromorphicOrderAt (F + r • G) c
  · obtain ⟨r, hr⟩ := hex
    filter_upwards [(show ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ r from by
        by_cases hr0 : r = 0
        · subst hr0; exact self_mem_nhdsWithin
        · exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds (Ne.symm hr0)))] with s hsr
    by_contra! hs
    have hFr : MeromorphicAt (F + r • G) c := hFm.add ((MeromorphicAt.const r c).mul hG)
    have hFs : MeromorphicAt (F + s • G) c := hFm.add ((MeromorphicAt.const s c).mul hG)
    set a := (fun _ => s / (s - r) : ℂ → ℂ) * (F + r • G)
    set b := (fun _ => -r / (s - r) : ℂ → ℂ) * (F + s • G)
    have hab : F = a + b := by
      have hne : s - r ≠ 0 := sub_ne_zero.2 hsr
      funext v
      simp only [a, b, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    have hle : ∀ (q : ℂ) (H : ℂ → ℂ), MeromorphicAt H c → k ≤ meromorphicOrderAt H c →
        k ≤ meromorphicOrderAt ((fun _ => q) * H) c := fun q H hHm hH => by
      rw [meromorphicOrderAt_mul (MeromorphicAt.const q c) hHm, meromorphicOrderAt_const]
      split_ifs <;> simp [hH]
    refine hF.not_ge (hab ▸ le_trans
      (le_min (hle (s / (s - r)) _ hFr hr) (hle (-r / (s - r)) _ hFs hs)) ?_)
    exact meromorphicOrderAt_add ((MeromorphicAt.const _ c).mul hFr)
      ((MeromorphicAt.const _ c).mul hFs)
  · push Not at hex
    exact .of_forall hex

/-- Next to a point at which the first derivative is not degenerate no small multiple of a second
function makes a degenerate critical point. -/
theorem exists_nhds_not_degenerate {A B : ℂ → ℂ} {c : ℂ} (hA : MeromorphicAt A c)
    (hB : MeromorphicAt B c) (hA0 : ∀ᶠ v in 𝓝[≠] c, A v ≠ 0) :
    ∃ κ : ℂ, ∀ᶠ v in 𝓝[≠] c, ∀ s : ℂ, s ≠ κ →
      A v + s * B v = 0 → deriv A v + s * deriv B v ≠ 0 := by
  set W : ℂ → ℂ := fun v => deriv A v * B v - A v * deriv B v
  have hW : MeromorphicAt W c := (hA.deriv.mul hB).sub (hA.mul hB.deriv)
  rcases hW.eventually_eq_zero_or_eventually_ne_zero with hW0 | hW0
  · rcases hB.eventually_eq_zero_or_eventually_ne_zero with hB0 | hB0
    · refine ⟨0, ?_⟩
      filter_upwards [hA0, hB0] with v hv hBv s _ h0
      rw [hBv, mul_zero, add_zero] at h0
      exact absurd h0 hv
    have hR : MeromorphicAt (fun v => A v / B v) c := hA.div hB
    have hd : ∀ᶠ v in 𝓝[≠] c, deriv (fun v => A v / B v) v = 0 := by
      filter_upwards [hW0, hB0, hA.eventually_analyticAt, hB.eventually_analyticAt]
        with v hv hBv hAa hBa
      rw [(hAa.differentiableAt.hasDerivAt.fun_div hBa.differentiableAt.hasDerivAt hBv).deriv,
        show deriv A v * B v - A v * deriv B v = 0 from hv, zero_div]
    by_cases hneg : meromorphicOrderAt (fun v => A v / B v) c < 0
    · obtain ⟨v, hv, hv'⟩ := ((eventually_deriv_ne_zero_of_order_neg hneg).and hd).exists
      exact absurd hv' hv
    obtain ⟨k, hk⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hR (not_lt.1 hneg)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hd.and hR.eventually_analyticAt)
    refine ⟨-k, ?_⟩
    -- the quotient extends over the point and is locally constant
    set Q := Function.update (fun v => A v / B v) c k
    have hev : ∀ u, u ≠ c → Q =ᶠ[𝓝 u] fun v => A v / B v := fun u hu => by
      filter_upwards [isOpen_ne.mem_nhds hu] with v hv using Function.update_of_ne hv _ _
    have hQ : ∀ u ∈ Metric.ball c δ, AnalyticAt ℂ Q u := fun u hu => by
      rcases eq_or_ne u c with rfl | h
      · refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
          (continuousAt_update_same.2 hk)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds u hδ), self_mem_nhdsWithin]
          with v hv hne
        exact ((hball ⟨hv, hne⟩).2.congr (hev v hne).symm).differentiableAt
      · exact (hball ⟨hu, h⟩).2.congr (hev u h).symm
    have hQ0 : ∀ u ∈ Metric.ball c δ, deriv Q u = 0 := fun u hu => by
      rcases eq_or_ne u c with rfl | h
      · refine tendsto_nhds_unique
          ((hQ u hu).deriv.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {u}ᶜ)))
          (tendsto_const_nhds.congr' ?_)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds u hδ), self_mem_nhdsWithin]
          with v hv hne
        exact ((hev v hne).deriv_eq.trans (hball ⟨hv, hne⟩).1).symm
      · exact (hev u h).deriv_eq.trans (hball ⟨hu, h⟩).1
    have hconst : ∀ᶠ v in 𝓝[≠] c, A v / B v = k := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds c hδ), self_mem_nhdsWithin]
        with v hv hne
      have := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c δ).isPreconnected
        (fun u hu => (hQ u hu).differentiableAt.differentiableWithinAt) hQ0 hv
        (Metric.mem_ball_self hδ)
      simpa [Q, show v ≠ c from hne] using this
    filter_upwards [hconst, hB0] with v hv hBv s hs h0
    rw [div_eq_iff hBv] at hv
    rw [hv, ← add_mul] at h0
    exact absurd (eq_neg_of_add_eq_zero_right ((mul_eq_zero.1 h0).resolve_right hBv)) hs
  · refine ⟨0, ?_⟩
    filter_upwards [hW0] with v hv s _ h0 h1
    exact hv (by linear_combination B v * h1 - deriv B v * h0)

/-- **A function with a pole of order above `d` at every point, holomorphic elsewhere, all whose
critical points are simple.** -/
theorem exists_function_simpleCritical (P : InsertionData X ι)
    (hx : ∀ y, ∃ i, P.point i ∈ connectedComponent y) (d : ℕ) :
    ∃ f : X → ℂ, (∀ y ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) ∧
      (∀ i, meromorphicOrderAt (f ∘ (P.coord i).symm) 0 < ((-(d : ℤ) : ℤ) : WithTop ℤ)) ∧
      {y | y ∉ range P.point ∧ chartDeriv f y = 0}.Finite ∧
      ∀ y ∉ range P.point, chartDeriv f y = 0 →
        deriv (deriv (f ∘ (chartAt ℂ y).symm)) (chartAt ℂ y y) ≠ 0 := by
  classical
  have hopen : IsOpen (range P.point)ᶜ := (Set.finite_range P.point).isClosed.isOpen_compl
  have hfin : ∀ {f : X → ℂ}, (∀ y ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) →
      (∀ i, meromorphicOrderAt (f ∘ (P.coord i).symm) 0 < 0) →
      {y | y ∉ range P.point ∧ chartDeriv f y = 0}.Finite := fun {f} hf hp => by
    obtain ⟨T, hT⟩ := (isCompact_univ : IsCompact (univ : Set X)).elim_nhds_subcover
      (fun y => {y' | y' ≠ y → chartDeriv f y' ≠ 0}) fun y _ =>
        eventually_nhdsWithin_iff.1 ((eventually_chartDeriv_ne_zero hx hf hp y).mono fun _ h => h.2)
    refine T.finite_toSet.subset fun y hy => ?_
    obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 (hT.2 (mem_univ y))
    by_contra h
    exact hya (fun h' => h (h' ▸ ha)) hy.2
  obtain ⟨f₀, hf₀, hf₀p⟩ := exists_function_pole P
  set f : X → ℂ := f₀ ^ (d + 1)
  have hf : ∀ y ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y := fun y hy =>
    (differentiableAt_pow (𝕜 := ℂ) (d + 1)).mdifferentiableAt.comp (I' := 𝓘(ℂ)) y (hf₀ y hy)
  have hfm : ∀ i, MeromorphicAt (f ∘ (P.coord i).symm) 0 := fun i =>
    (meromorphicAt_of_meromorphicOrderAt_ne_zero (hf₀p i).ne).pow (d + 1)
  have hfd : ∀ i, meromorphicOrderAt (f ∘ (P.coord i).symm) 0 < ((-(d : ℤ) : ℤ) : WithTop ℤ) := by
    intro i
    have h := meromorphicAt_of_meromorphicOrderAt_ne_zero (hf₀p i).ne
    rw [show f ∘ (P.coord i).symm = (f₀ ∘ (P.coord i).symm) ^ (d + 1) from rfl,
      meromorphicOrderAt_pow h]
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt (hf₀p i))
    have hk0 : k < 0 := by exact_mod_cast hk ▸ hf₀p i
    rw [← hk, show ((d + 1 : ℕ) : WithTop ℤ) = (((d + 1 : ℕ) : ℤ) : WithTop ℤ) from rfl,
      ← WithTop.coe_mul]
    exact WithTop.coe_lt_coe.2 (by push_cast; nlinarith)
  have hneg : ((-(d : ℤ) : ℤ) : WithTop ℤ) ≤ 0 := WithTop.coe_le_coe.2
      (neg_nonpos.2 (Int.natCast_nonneg _))
  have hfp : ∀ i, meromorphicOrderAt (f ∘ (P.coord i).symm) 0 < 0 := fun i =>
    (hfd i).trans_le hneg
  set Z := (hfin hf hfp).toFinset
  obtain ⟨g, hg, hgm, hgZ⟩ := exists_function_regular P hx Z fun w hw =>
    ((hfin hf hfp).mem_toFinset.1 hw).1
  -- near every point small multiples give no degenerate critical point
  have hloc : ∀ y, ∃ U ∈ 𝓝 y, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ y' ∈ U, y' ∉ range P.point →
      chartDeriv (f + s • g) y' = 0 →
        deriv (deriv ((f + s • g) ∘ (chartAt ℂ y').symm)) (chartAt ℂ y' y') ≠ 0 := by
    intro y
    set e := chartMem y
    set c := chartAt ℂ y y
    have hys : y ∈ e.1.source := mem_chart_source ℂ y
    have hct : c ∈ e.1.target := e.1.map_source hys
    have hanal : ∀ {h : X → ℂ}, (∀ y ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h y) →
        ∀ v ∈ e.1.target, e.1.symm v ∉ range P.point → AnalyticAt ℂ (h ∘ e.1.symm) v :=
      fun hh v hv hvP => analyticAt_comp_symm e hv (by
        filter_upwards [hopen.eventually_mem hvP] with w hw using hh w hw)
    have hmer : ∀ {h : X → ℂ}, (∀ y ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h y) →
        (∀ i, MeromorphicAt (h ∘ (P.coord i).symm) 0) → MeromorphicAt (h ∘ e.1.symm) c := by
      intro h hh hhm
      by_cases hy : y ∈ range P.point
      · obtain ⟨i, rfl⟩ := hy
        obtain ⟨hφ, hsrc, hzero⟩ := P.2 i
        have h0 : (P.coord i ∘ e.1.symm) c = 0 := by
          simp only [Function.comp_apply, c, e]
          rw [(chartAt ℂ (P.point i)).left_inv (mem_chart_source ℂ _)]
          exact hzero
        refine ((show MeromorphicAt (h ∘ (P.coord i).symm) ((P.coord i ∘ e.1.symm) c) by
          rw [h0]; exact hhm i).comp_analyticAt (P.analyticAt_coord_chart_symm i)).congr ?_
        refine Filter.EventuallyEq.filter_mono ?_ nhdsWithin_le_nhds
        filter_upwards [(e.1.continuousAt_symm hct).preimage_mem_nhds
          ((P.coord i).open_source.mem_nhds (show e.1.symm c ∈ (P.coord i).source by
            simpa [c, e] using hsrc))] with w hw
        simp only [Function.comp_apply]
        rw [(P.coord i).left_inv hw]
      · exact (hanal hh c hct (by
          simpa [c, e, (chartAt ℂ y).left_inv (mem_chart_source ℂ y)] using hy)).meromorphicAt
    set A := deriv (f ∘ e.1.symm)
    set B := deriv (g ∘ e.1.symm)
    have hA : MeromorphicAt A c := (hmer hf fun i =>
      meromorphicAt_of_meromorphicOrderAt_ne_zero (hfp i).ne).deriv
    have hB : MeromorphicAt B c := (hmer hg hgm).deriv
    have ht : Tendsto e.1.symm (𝓝[≠] c) (𝓝[≠] y) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa [c, e, (chartAt ℂ y).left_inv (mem_chart_source ℂ y)] using
          (e.1.continuousAt_symm hct).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (e.1.open_target.mem_nhds hct)] with v hne hv h0
        exact hne (show v = c by rw [← e.1.right_inv hv, h0])
    have hA0 : ∀ᶠ v in 𝓝[≠] c, A v ≠ 0 := by
      filter_upwards [ht.eventually (eventually_chartDeriv_ne_zero hx hf hfp y),
        mem_nhdsWithin_of_mem_nhds (e.1.open_target.mem_nhds hct)] with v hv hvt h0
      refine hv.2 ((deriv_eq_zero_iff_chartDeriv (IsManifold.subset_maximalAtlas e.2)
        (e.1.map_target hvt) (hf _ hv.1)).1 ?_)
      rwa [e.1.right_inv hvt]
    obtain ⟨κ, hκ⟩ := exists_nhds_not_degenerate hA hB hA0
    obtain ⟨δ, hδ, hδκ⟩ := Metric.mem_nhdsWithin_iff.1
      (hκ.and (mem_nhdsWithin_of_mem_nhds (e.1.open_target.mem_nhds hct)))
    -- the centre
    have hcentre : y ∉ range P.point → ∀ᶠ s in 𝓝[≠] (0 : ℂ), A c + s * B c ≠ 0 := by
      intro hy
      by_cases hA' : A c = 0
      · have hyZ : y ∈ Z := (hfin hf hfp).mem_toFinset.2 ⟨hy, hA'⟩
        filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
        rw [hA', zero_add]
        exact mul_ne_zero hs (hgZ y hyZ)
      · have ht : Tendsto (fun s : ℂ => A c + s * B c) (𝓝 0) (𝓝 (A c)) := by
          simpa using ((continuous_id.mul continuous_const).const_add (A c)).tendsto (0 : ℂ)
        exact mem_nhdsWithin_of_mem_nhds (ht.eventually_ne hA')
    have hsk : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ κ ∧ (y ∉ range P.point → A c + s * B c ≠ 0) := by
      refine Eventually.and ?_ ?_
      · by_cases h : κ = 0
        · subst h; exact self_mem_nhdsWithin
        · exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds (Ne.symm h))
      · by_cases hy : y ∈ range P.point
        · exact .of_forall fun s h => absurd hy h
        · exact (hcentre hy).mono fun s h _ => h
    refine ⟨e.1.source ∩ e.1 ⁻¹' Metric.ball c δ,
      inter_mem (e.1.open_source.mem_nhds hys)
        ((e.1.continuousAt hys).preimage_mem_nhds (Metric.ball_mem_nhds _ hδ)), ?_⟩
    filter_upwards [hsk] with s hs y' hy' hy'P h0
    set v := e.1 y'
    have hvt : v ∈ e.1.target := e.1.map_source hy'.1
    have hev : e.1.symm v = y' := e.1.left_inv hy'.1
    have hh : ∀ y ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f + s • g) y :=
      fun y hy => (hf y hy).add ((hg y hy).const_smul s)
    have hlin : ∀ u ∈ e.1.target, e.1.symm u ∉ range P.point →
        deriv ((f + s • g) ∘ e.1.symm) u = A u + s * B u := fun u hu huP =>
      ((hanal hf u hu huP).differentiableAt.hasDerivAt.add
        ((hanal hg u hu huP).differentiableAt.hasDerivAt.const_mul s)).congr_of_eventuallyEq
          (.of_forall fun w => by simp) |>.deriv
    have hv0 : A v + s * B v = 0 := by
      rw [← hlin v hvt (by rwa [hev])]
      exact (deriv_eq_zero_iff_chartDeriv (IsManifold.subset_maximalAtlas e.2) hy'.1
        (hh y' hy'P)).2 h0
    have hvc : v ≠ c := fun h => by
      have hy : y' = y := e.1.injOn hy'.1 hys h
      exact hs.2 (hy ▸ hy'P) (h ▸ hv0)
    have h2 := (hδκ ⟨hy'.2, hvc⟩).1 s hs.1 hv0
    -- second derivatives in two charts at a critical point
    intro h''
    refine h2 ?_
    set e' := chartMem y'
    set τ := e.1.symm ≫ₕ e'.1
    have hvτ : v ∈ τ.source :=
      ⟨hvt, show e.1.symm v ∈ e'.1.source by rw [hev]; exact mem_chart_source ℂ y'⟩
    have hτv : τ v = chartAt ℂ y' y' := congrArg e'.1 hev
    set G := deriv ((f + s • g) ∘ e'.1.symm)
    have hGd : DifferentiableAt ℂ G (τ v) := by
      rw [hτv]
      exact (analyticAt_comp_symm e' (mem_chart_target ℂ y') (by
        rw [show e'.1.symm (chartAt ℂ y' y') = y' from
          (chartAt ℂ y').left_inv (mem_chart_source ℂ y')]
        filter_upwards [hopen.eventually_mem hy'P] with w hw using hh w hw)).deriv.differentiableAt
    have hτd : DifferentiableOn ℂ τ τ.source := differentiableOn_transition e' e
    have hevA : (fun u => A u + s * B u) =ᶠ[𝓝 v] fun u => G (τ u) * deriv τ u := by
      filter_upwards [τ.open_source.mem_nhds hvτ, (e.1.continuousAt_symm hvt).preimage_mem_nhds
        (hopen.mem_nhds (by rwa [hev]))] with u hu huP
      rw [← hlin u hu.1 huP]
      have hd := deriv_comp_symm_eq (IsManifold.subset_maximalAtlas e'.2)
        (IsManifold.subset_maximalAtlas e.2) (y := e.1.symm u) hu.2 (e.1.map_target hu.1)
        (hh _ huP)
      rw [e.1.right_inv hu.1] at hd
      exact hd
    have hAB : deriv (fun u => A u + s * B u) v = deriv A v + s * deriv B v :=
      ((hanal hf v hvt (by rwa [hev])).deriv.differentiableAt.hasDerivAt.add
        ((hanal hg v hvt (by rwa [hev])).deriv.differentiableAt.hasDerivAt.const_mul s)).deriv
    have hτa := hτd.differentiableAt (τ.open_source.mem_nhds hvτ)
    have hd : HasDerivAt (fun u => G (τ u) * deriv τ u)
        (deriv G (τ v) * deriv τ v * deriv τ v + G (τ v) * deriv (deriv τ) v) v :=
      (hGd.hasDerivAt.comp v hτa.hasDerivAt).fun_mul
        (((hτd.deriv τ.open_source).differentiableAt (τ.open_source.mem_nhds hvτ)).hasDerivAt)
    rw [← hAB, hevA.deriv_eq, hd.deriv, show deriv G (τ v) = 0 by rw [hτv]; exact h'',
      show G (τ v) = 0 by rw [hτv]; exact h0]
    ring
  choose U hU hUs using hloc
  obtain ⟨T, hT⟩ := (isCompact_univ : IsCompact (univ : Set X)).elim_nhds_subcover U
    fun y _ => hU y
  obtain ⟨s, hs, hsp⟩ := (((eventually_all_finset T).2 fun y _ => hUs y).and
    (eventually_all.2 fun i => eventually_order_add_smul_lt (hfm i) (hfd i) (hgm i))).exists
  have hp : ∀ i, meromorphicOrderAt ((f + s • g) ∘ (P.coord i).symm) 0 < 0 := fun i =>
    (hsp i).trans_le hneg
  have hh : ∀ y ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f + s • g) y :=
    fun y hy => (hf y hy).add ((hg y hy).const_smul s)
  refine ⟨f + s • g, hh, fun i => hsp i, hfin hh hp, fun y hy h0 => ?_⟩
  obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 (hT.2 (mem_univ y))
  exact hs a ha y hya hy h0

end FarTopology.ConformalBlocks

end
