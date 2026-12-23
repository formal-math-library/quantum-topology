/-
Meromorphic vector fields with poles only at given points.
-/
import Canon.Lemmas.ConformalBlock.Finiteness.GlobalTails
import Canon.Lemmas.ConformalBlock.Propagation.Functions
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Covector

/-!
# Vector fields with poles at the points

On a compact Riemann surface with points on every component there is a function with a pole at
each point and no other.  Its inverse differential, times a polynomial in the function which
vanishes at the critical values, is a meromorphic vector field with poles only at the points and
finitely many zeros.

## Main results

* `FarTopology.ConformalBlocks.exists_function_pole`: the function.
* `FarTopology.ConformalBlocks.exists_polarField`: the vector field.
-/

noncomputable section

open Set Filter CFT CFT.InsertionData LaurentSeries StableMappingClass.Moduli
open scoped Topology Manifold ContDiff

namespace FarTopology.ConformalBlocks

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {ι : Type*} [Fintype ι]

/-- **A function with a pole at every point** and holomorphic elsewhere. -/
theorem exists_function_pole (P : InsertionData X ι) :
    ∃ f : X → ℂ, (∀ y ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) ∧
      ∀ i, meromorphicOrderAt (f ∘ (P.coord i).symm) 0 < 0 := by
  classical
  have := P.finite_quotient_expansions_sup_powerTuples
  set W := P.expansions ⊔ powerTuples ι
  have hone : ∀ j, ∃ c ∈ P.expansions, (∃ n < 0, (c j).coeff n ≠ 0) ∧
      ∀ i ≠ j, ∀ n < 0, (c i).coeff n = 0 := by
    intro j
    let M : (ℕ →₀ ℂ) →ₗ[ℂ] (ι → LaurentSeries ℂ) :=
      Finsupp.linearCombination ℂ fun n : ℕ => polarMonomial (ι := ι) (j, n)
    have hni : ¬ Function.Injective (W.mkQ.comp M) := fun h => by
      have := Module.Finite.of_injective _ h
      exact not_finite_iff_infinite.2 inferInstance
        (Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℂ) (ι := ℕ)))
    obtain ⟨q, hq, hq0⟩ : ∃ q, q ∈ LinearMap.ker (W.mkQ.comp M) ∧ q ≠ 0 := by
      rw [← LinearMap.ker_eq_bot] at hni
      exact Submodule.exists_mem_ne_zero_of_ne_bot hni
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨c, hc, p, hp, hcp⟩ := Submodule.mem_sup.1 hq
    have hcoeff : ∀ i, ∀ n : ℤ, n < 0 → (c i).coeff n = (M q i).coeff n := fun i n hn => by
      rw [← hcp, Pi.add_apply, HahnSeries.coeff_add, hp i n hn, add_zero]
    have hM : ∀ i (n : ℤ), (M q i).coeff n =
        q.sum fun k a => a * (polarMonomial (ι := ι) (j, k) i).coeff n := fun i n => by
      simp only [M, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
        HahnSeries.coeff_sum, Pi.smul_apply, HahnSeries.coeff_smul, smul_eq_mul]
    refine ⟨c, hc, ?_, fun i hi n hn => ?_⟩
    · obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.2 hq0
      refine ⟨-(k + 1 : ℤ), by omega, ?_⟩
      rw [hcoeff j _ (by omega), hM, Finsupp.sum,
        Finset.sum_eq_single k (fun b _ hb => by
          simp [polarMonomial, Ne.symm hb]) (fun h => absurd hk h)]
      simpa [polarMonomial] using hk
    · rw [hcoeff i n hn, hM]
      simp [polarMonomial, Pi.single_eq_of_ne hi]
  choose c hc hpole hoff using hone
  obtain ⟨f, hf, hexp⟩ := sum_mem (t := Finset.univ) fun j _ => hc j
  refine ⟨f, hf, fun i => ?_⟩
  obtain ⟨n, hn, hne⟩ := hpole i
  have hcn : ((∑ j, c j) i).coeff n ≠ 0 := by
    rwa [Finset.sum_apply, HahnSeries.coeff_sum,
      Finset.sum_eq_single i (fun j _ hj => hoff j i (Ne.symm hj) n hn)
        (fun h => absurd (Finset.mem_univ i) h)]
  rw [(hexp i).meromorphicOrderAt_eq fun h => hcn (by rw [h, HahnSeries.coeff_zero])]
  exact_mod_cast (HahnSeries.order_le_of_coeff_ne_zero hcn).trans_lt hn

/-- Next to a pole the derivative does not vanish. -/
theorem eventually_deriv_ne_zero_of_order_neg {F : ℂ → ℂ} {c : ℂ}
    (h : meromorphicOrderAt F c < 0) : ∀ᶠ z in 𝓝[≠] c, deriv F z ≠ 0 := by
  have hF : MeromorphicAt F c := meromorphicAt_of_meromorphicOrderAt_ne_zero h.ne
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (h.trans_le le_top).ne
  have hn0 : n < 0 := by rw [← hn] at h; exact_mod_cast h
  obtain ⟨u, hu, hu0, hev⟩ := (meromorphicOrderAt_eq_int_iff hF).1 hn.symm
  have hk : ContinuousAt (fun z => (n : ℂ) * u z + (z - c) * deriv u z) c :=
    (continuousAt_const.mul hu.continuousAt).add
      ((continuousAt_id.sub continuousAt_const).mul hu.deriv.continuousAt)
  have hk0 : (fun z => (n : ℂ) * u z + (z - c) * deriv u z) c ≠ 0 := by simp [hu0, hn0.ne]
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hk.eventually_ne hk0),
    mem_nhdsWithin_of_mem_nhds hu.eventually_analyticAt, eventually_eventually_nhdsWithin.2 hev,
    self_mem_nhdsWithin] with z hz hza hev' (hzc : z ≠ c)
  have hne : z - c ≠ 0 := sub_ne_zero.2 hzc
  have hev'' : F =ᶠ[𝓝 z] fun v => (v - c) ^ n • u v := by
    rwa [isOpen_compl_singleton.nhdsWithin_eq hzc] at hev'
  have hd : HasDerivAt (fun v => (v - c) ^ n • u v)
      (((n : ℂ) * (z - c) ^ (n - 1) * 1) * u z + (z - c) ^ n * deriv u z) z := by
    simpa [Function.comp_def, Pi.mul_def, smul_eq_mul] using
      ((hasDerivAt_zpow n (z - c) (Or.inl hne)).comp z ((hasDerivAt_id z).sub_const c)).mul
        hza.differentiableAt.hasDerivAt
  rw [hev''.deriv_eq, hd.deriv, show ((n : ℂ) * (z - c) ^ (n - 1) * 1) * u z +
    (z - c) ^ n * deriv u z = (z - c) ^ (n - 1) * ((n : ℂ) * u z + (z - c) * deriv u z) by
      rw [show (z - c) ^ n = (z - c) ^ (n - 1) * (z - c) by
        rw [← zpow_add_one₀ hne, sub_add_cancel]]
      ring]
  exact mul_ne_zero (zpow_ne_zero _ hne) hz

omit [RiemannSurface X] [CompactSpace X] in
/-- The derivatives of a function in two holomorphic charts. -/
theorem deriv_comp_symm_eq {f : X → ℂ} {e e' : OpenPartialHomeomorph X ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    {y : X} (hy : y ∈ e.source) (hy' : y ∈ e'.source)
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) :
    deriv (f ∘ e'.symm) (e' y) =
      deriv (f ∘ e.symm) (e y) * deriv (e'.symm ≫ₕ e) (e' y) := by
  set v := e'.symm ≫ₕ e
  have hz : e' y ∈ v.source :=
    ⟨e'.map_source hy', by simpa [e'.left_inv hy'] using hy⟩
  have hvz : v (e' y) = e y := by simp [v, e'.left_inv hy']
  have hev : f ∘ e'.symm =ᶠ[𝓝 (e' y)] (f ∘ e.symm) ∘ v := by
    filter_upwards [v.open_source.mem_nhds hz] with w hw
    simp [v, e.left_inv (show e'.symm w ∈ e.source from hw.2)]
  rw [hev.deriv_eq, deriv_comp _ ?_ ((differentiableOn_maximalAtlas_change he' he).differentiableAt
    (v.open_source.mem_nhds hz)), hvz]
  rw [hvz]
  refine mdifferentiableAt_iff_differentiableAt.1 ?_
  refine MDifferentiableAt.comp (I' := 𝓘(ℂ)) _ ?_
    (((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hy))).mdifferentiableAt (by simp))
  rwa [e.left_inv hy]

/-- The derivative of a function in the chart at a point, at that point. -/
def chartDeriv (f : X → ℂ) (y : X) : ℂ :=
  deriv (f ∘ (chartAt ℂ y).symm) (chartAt ℂ y y)

omit [CompactSpace X] in
/-- Where the derivative vanishes in one chart, it does in every other. -/
theorem deriv_eq_zero_iff_chartDeriv {f : X → ℂ} {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) {y : X} (hy : y ∈ e.source)
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) :
    deriv (f ∘ e.symm) (e y) = 0 ↔ chartDeriv f y = 0 := by
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) y
  have hyc := mem_chart_source ℂ y
  exact ⟨fun h => by rw [chartDeriv, deriv_comp_symm_eq he hc hy hyc hf, h, zero_mul],
    fun h => by rw [deriv_comp_symm_eq hc he hyc hy hf, ← chartDeriv, h, zero_mul]⟩

omit [CompactSpace X] in
/-- The derivative of a function with poles at all the points vanishes only at isolated points. -/
theorem eventually_chartDeriv_ne_zero {f : X → ℂ} {P : InsertionData X ι}
    (hx : ∀ y, ∃ i, P.point i ∈ connectedComponent y)
    (hf : ∀ y ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y)
    (hpole : ∀ i, meromorphicOrderAt (f ∘ (P.coord i).symm) 0 < 0) (y : X) :
    ∀ᶠ y' in 𝓝[≠] y, y' ∉ range P.point ∧ chartDeriv f y' ≠ 0 := by
  have := ChartedSpace.locallyConnectedSpace ℂ X
  have hopen : IsOpen (range P.point)ᶜ := (Set.finite_range P.point).isClosed.isOpen_compl
  have hoff : ∀ y : X, ∀ᶠ y' in 𝓝[≠] y, y' ∉ range P.point := fun y => by
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (((Set.finite_range P.point).sdiff (t := {y})).isClosed.isOpen_compl.mem_nhds (by simp)),
      self_mem_nhdsWithin] with y' h hne h'
    exact h ⟨h', hne⟩
  have hpt : ∀ i, ∀ᶠ y' in 𝓝[≠] (P.point i), chartDeriv f y' ≠ 0 := fun i => by
    obtain ⟨hφ, hsrc, hzero⟩ := P.2 i
    have ht : Tendsto (P.coord i) (𝓝[≠] (P.point i)) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa [hzero] using ((P.coord i).continuousAt hsrc).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds ((P.coord i).open_source.mem_nhds hsrc)] with y' hne hs h0
        exact hne ((P.coord i).injOn hs hsrc (h0.trans hzero.symm))
    filter_upwards [ht.eventually (eventually_deriv_ne_zero_of_order_neg (hpole i)), hoff _,
      mem_nhdsWithin_of_mem_nhds ((P.coord i).open_source.mem_nhds hsrc)] with y' h hy hs
    exact fun h0 => h ((deriv_eq_zero_iff_chartDeriv hφ hs (hf _ hy)).2 h0)
  -- away from the points the derivative vanishes near a point or next to it nowhere
  have hdich : ∀ y ∉ range P.point, (∀ᶠ y' in 𝓝 y, chartDeriv f y' = 0) ∨
      ∀ᶠ y' in 𝓝[≠] y, chartDeriv f y' ≠ 0 := fun y hy => by
    set e := chartAt ℂ y
    have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) y
    have hys := mem_chart_source ℂ y
    have hev : ∀ᶠ y' in 𝓝 y, y' ∈ e.source ∧ y' ∉ range P.point :=
      (e.open_source.eventually_mem hys).and (hopen.eventually_mem hy)
    have ha : AnalyticAt ℂ (f ∘ e.symm) (e y) :=
      analyticAt_comp_symm ⟨e, chart_mem_atlas ℂ y⟩ (e.map_source hys) (by
        rw [e.left_inv hys]
        filter_upwards [hopen.eventually_mem hy] with y' h using hf y' h)
    rcases ha.deriv.eventually_eq_zero_or_eventually_ne_zero with h | h
    · left
      filter_upwards [hev, (e.continuousAt hys).eventually h] with y' hy' h'
      exact (deriv_eq_zero_iff_chartDeriv he hy'.1 (hf _ hy'.2)).1 h'
    · right
      have ht : Tendsto e (𝓝[≠] y) (𝓝[≠] (e y)) := by
        refine tendsto_nhdsWithin_iff.2
          ⟨(e.continuousAt hys).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (e.open_source.mem_nhds hys)] with y' hne hs h0
        exact hne (e.injOn hs hys h0)
      filter_upwards [mem_nhdsWithin_of_mem_nhds hev, ht.eventually h] with y' hy' h'
      exact fun h0 => h' ((deriv_eq_zero_iff_chartDeriv he hy'.1 (hf _ hy'.2)).2 h0)
  set G : Set X := {y | y ∉ range P.point ∧ ∀ᶠ y' in 𝓝 y, chartDeriv f y' = 0}
  have hGo : IsOpen G := isOpen_iff_mem_nhds.2 fun y hy =>
    (hopen.eventually_mem hy.1).and (eventually_eventually_nhds.2 hy.2)
  have hGc : IsClosed G := ⟨isOpen_iff_mem_nhds.2 fun y hy => by
    have hne : ∀ᶠ y' in 𝓝[≠] y, chartDeriv f y' ≠ 0 := by
      by_cases h : y ∈ range P.point
      · obtain ⟨i, rfl⟩ := h
        exact hpt i
      · exact (hdich y h).resolve_left fun h' => hy ⟨h, h'⟩
    filter_upwards [eventually_nhdsWithin_iff.1 hne] with z hz hzG
    rcases eq_or_ne z y with rfl | hzy
    · exact hy hzG
    · exact hz hzy hzG.2.self_of_nhds⟩
  refine (hoff y).and ?_
  by_cases h : y ∈ range P.point
  · obtain ⟨i, rfl⟩ := h
    exact hpt i
  refine (hdich y h).resolve_left fun h' => ?_
  obtain ⟨i, hi⟩ := hx y
  exact (IsClopen.connectedComponent_subset ⟨hGc, hGo⟩ (show y ∈ G from ⟨h, h'⟩) hi).1 ⟨i, rfl⟩

/-- **A meromorphic vector field with poles only at the points** and finitely many zeros, given
by its coefficients in the charts. -/
theorem exists_polarField (P : InsertionData X ι)
    (hx : ∀ y, ∃ i, P.point i ∈ connectedComponent y) :
    ∃ θ : atlas ℂ X → ℂ → ℂ,
      (∀ e : atlas ℂ X, ∀ z ∈ e.1.target, e.1.symm z ∉ range P.point →
        AnalyticAt ℂ (θ e) z) ∧
      (∀ e e' : atlas ℂ X, ∀ z ∈ (e'.1.symm.trans e.1).source, e'.1.symm z ∉ range P.point →
        θ e ((e'.1.symm.trans e.1) z) = deriv (e'.1.symm.trans e.1) z * θ e' z) ∧
      (∀ i, MeromorphicAt (θ (chartMem (P.point i))) (chartAt ℂ (P.point i) (P.point i))) ∧
      {y | y ∉ range P.point ∧ θ (chartMem y) (chartAt ℂ y y) = 0}.Finite := by
  classical
  obtain ⟨f, hf, hpole⟩ := exists_function_pole P
  have hev := eventually_chartDeriv_ne_zero hx hf hpole
  have hopen : IsOpen (range P.point)ᶜ := (Set.finite_range P.point).isClosed.isOpen_compl
  have hfin : ∀ {B : Set X}, (∀ y, ∀ᶠ y' in 𝓝[≠] y, y' ∉ B) → B.Finite := fun {B} hB => by
    obtain ⟨T, hT⟩ := (isCompact_univ : IsCompact (univ : Set X)).elim_nhds_subcover
      (fun y => {y' | y' ≠ y → y' ∉ B}) fun y _ => eventually_nhdsWithin_iff.1 (hB y)
    refine T.finite_toSet.subset fun y hy => ?_
    obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 (hT.2 (mem_univ y))
    by_contra h
    exact hya (fun h' => h (h' ▸ ha)) hy
  set crit := {y | y ∉ range P.point ∧ chartDeriv f y = 0}
  have hcrit : crit.Finite := hfin fun y => (hev y).mono fun y' h h' => h.2 h'.2
  let g : X → ℂ := fun y => ∏ a ∈ hcrit.toFinset, (f y - f a)
  have han : ∀ (e : atlas ℂ X), ∀ z ∈ e.1.target, e.1.symm z ∉ range P.point →
      AnalyticAt ℂ (f ∘ e.1.symm) z := fun e z hz hzP => analyticAt_comp_symm e hz (by
    filter_upwards [hopen.eventually_mem hzP] with y h using hf y h)
  let R : atlas ℂ X → ℂ → ℂ := fun e v => g (e.1.symm v) / deriv (f ∘ e.1.symm) v
  let θ : atlas ℂ X → ℂ → ℂ := fun e w => limUnder (𝓝[≠] w) (R e)
  have hderiv : ∀ (e : atlas ℂ X), ∀ z ∈ e.1.target, ∀ᶠ v in 𝓝[≠] z,
      e.1.symm v ∉ range P.point ∧ deriv (f ∘ e.1.symm) v ≠ 0 := by
    intro e z hz
    have ht : Tendsto e.1.symm (𝓝[≠] z) (𝓝[≠] (e.1.symm z)) := by
      refine tendsto_nhdsWithin_iff.2
        ⟨(e.1.continuousAt_symm hz).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (e.1.open_target.mem_nhds hz)] with v hne hv h0
      exact hne (e.1.symm.injOn hv hz h0)
    filter_upwards [ht.eventually (hev _), mem_nhdsWithin_of_mem_nhds
      (e.1.open_target.mem_nhds hz)] with v hv hvt
    refine ⟨hv.1, fun h0 => hv.2 ?_⟩
    refine (deriv_eq_zero_iff_chartDeriv (IsManifold.subset_maximalAtlas e.2)
      (e.1.map_target hvt) (hf _ hv.1)).1 ?_
    rwa [e.1.right_inv hvt]
  -- off the points the quotient extends analytically
  have hK : ∀ (e : atlas ℂ X), ∀ z ∈ e.1.target, e.1.symm z ∉ range P.point →
      ∃ K : ℂ → ℂ, AnalyticAt ℂ K z ∧ R e =ᶠ[𝓝[≠] z] K ∧
        (deriv (f ∘ e.1.symm) z ≠ 0 → K = R e) := by
    intro e z hz hzP
    set F := f ∘ e.1.symm
    have hF := han e z hz hzP
    have hfac : ∀ a, AnalyticAt ℂ (fun v => F v - f a) z := fun a => hF.sub analyticAt_const
    by_cases h0 : deriv F z = 0
    swap
    · exact ⟨R e, (Finset.analyticAt_fun_prod _ fun a _ => hfac a).div hF.deriv h0,
        EventuallyEq.rfl, fun _ => rfl⟩
    set y₀ := e.1.symm z
    have hy₀ : y₀ ∈ hcrit.toFinset := hcrit.mem_toFinset.2 ⟨hzP,
      (deriv_eq_zero_iff_chartDeriv (IsManifold.subset_maximalAtlas e.2) (e.1.map_target hz)
        (hf _ hzP)).1 (by rwa [e.1.right_inv hz])⟩
    obtain ⟨n, hn⟩ : ∃ n : ℕ, analyticOrderAt (fun v => F v - f y₀) z = n := by
      refine ⟨_, (ENat.natCast_toNat ?_).symm⟩
      intro htop
      rw [analyticOrderAt_eq_top] at htop
      obtain ⟨v, hv, hv'⟩ := ((hderiv e z hz).and
        (mem_nhdsWithin_of_mem_nhds (eventually_eventually_nhds.2 htop))).exists
      refine hv.2 ?_
      have he : F =ᶠ[𝓝 v] fun _ => f y₀ := hv'.mono fun w hw => sub_eq_zero.1 hw
      exact he.deriv_eq.trans (deriv_const v _)
    obtain ⟨u, hu, hu0, hFu⟩ := (hfac y₀).analyticOrderAt_eq_natCast.1 hn
    have hn0 : n ≠ 0 := by
      rintro rfl
      refine hu0 ?_
      simpa [F, y₀] using hFu.self_of_nhds.symm
    set k : ℂ → ℂ := fun v => (n : ℂ) * u v + (v - z) * deriv u v
    have hka : AnalyticAt ℂ k z :=
      (analyticAt_const.mul hu).add ((analyticAt_id.sub analyticAt_const).mul hu.deriv)
    have hk0 : k z ≠ 0 := by simp [k, hu0, hn0]
    refine ⟨fun v => (v - z) * u v * (∏ a ∈ hcrit.toFinset.erase y₀, (F v - f a)) / k v,
      ((((analyticAt_id.sub analyticAt_const).mul hu).mul
        (Finset.analyticAt_fun_prod _ fun a _ => hfac a)).div hka hk0), ?_, fun h => absurd h0 h⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hFu,
      mem_nhdsWithin_of_mem_nhds (eventually_eventually_nhds.2 hFu),
      mem_nhdsWithin_of_mem_nhds hu.eventually_analyticAt,
      mem_nhdsWithin_of_mem_nhds (hka.continuousAt.eventually_ne hk0)]
      with v (hvz : v ≠ z) hv hev' hua hkv
    have hd : deriv F v = (v - z) ^ (n - 1) * k v := by
      have hFv : F =ᶠ[𝓝 v] fun w => f y₀ + (w - z) ^ n * u w := by
        filter_upwards [hev'] with w hw
        linear_combination hw
      have hd := ((((hasDerivAt_id v).sub_const z).fun_pow n).fun_mul
        hua.differentiableAt.hasDerivAt).const_add (f y₀)
      simp only [id_eq] at hd
      rw [hFv.deriv_eq, hd.deriv]
      obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      simp only [k, Nat.succ_sub_one, Nat.cast_succ, mul_one, pow_succ]
      ring
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hg : g (e.1.symm v) =
        (v - z) ^ (p + 1) * u v * ∏ a ∈ hcrit.toFinset.erase y₀, (F v - f a) := by
      rw [show g (e.1.symm v) = ∏ a ∈ hcrit.toFinset, (F v - f a) from rfl,
        ← Finset.mul_prod_erase _ _ hy₀, show F v - f y₀ = (v - z) ^ (p + 1) * u v from hv]
    show g (e.1.symm v) / deriv F v = _
    rw [hg, hd, Nat.succ_sub_one, pow_succ]
    field_simp [pow_ne_zero p (sub_ne_zero.2 hvz), hkv]
  have hθK : ∀ (e : atlas ℂ X) z (K : ℂ → ℂ), ContinuousAt K z → R e =ᶠ[𝓝[≠] z] K →
      θ e z = K z := fun e z K hK h =>
    ((hK.mono_left nhdsWithin_le_nhds).congr' h.symm).limUnder_eq
  have hθR : ∀ (e : atlas ℂ X), ∀ z ∈ e.1.target, e.1.symm z ∉ range P.point →
      deriv (f ∘ e.1.symm) z ≠ 0 → θ e z = R e z := fun e z hz hzP h => by
    obtain ⟨K, hKa, hKe, hKR⟩ := hK e z hz hzP
    rw [hθK e z K hKa.continuousAt hKe, hKR h]
  refine ⟨θ, fun e z hz hzP => ?_, fun e e' z hz hzP => ?_, fun i => ?_, ?_⟩
  · obtain ⟨K, hKa, hKe, -⟩ := hK e z hz hzP
    refine hKa.congr ?_
    refine eventually_nhdsWithin_iff.1 (?_ : ∀ᶠ v in 𝓝[≠] z, K v = θ e v) |>.mono fun v hv => ?_
    · filter_upwards [hderiv e z hz, mem_nhdsWithin_of_mem_nhds (e.1.open_target.eventually_mem hz),
        hKe] with v hv hvt hv'
      exact hv'.symm.trans (hθR e v hvt hv.1 hv.2).symm
    · rcases eq_or_ne v z with rfl | hne
      · exact (hθK e v K hKa.continuousAt hKe).symm
      · exact hv hne
  · set v := e'.1.symm.trans e.1
    have hz' : z ∈ e'.1.target ∧ e'.1.symm z ∈ e.1.source := hz
    have hvz : v z ∈ e.1.target := e.1.map_source hz'.2
    have hvP : e.1.symm (v z) ∉ range P.point := by rwa [symm_transition e e' hz]
    obtain ⟨K, hKa, hKe, -⟩ := hK e (v z) hvz hvP
    obtain ⟨K', hKa', hKe', -⟩ := hK e' z hz'.1 hzP
    rw [hθK e _ K hKa.continuousAt hKe, hθK e' _ K' hKa'.continuousAt hKe']
    have hd : DifferentiableOn ℂ v v.source := differentiableOn_transition e e'
    have hc : ContinuousAt (deriv v) z :=
      ((hd.deriv v.open_source).continuousOn).continuousAt (v.open_source.mem_nhds hz)
    have hvc : ContinuousAt v z := v.continuousAt hz
    have ht : Tendsto v (𝓝[≠] z) (𝓝[≠] (v z)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hvc.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (v.open_source.mem_nhds hz)] with w hne hw h0
      exact hne (v.injOn hw hz h0)
    have heq : (fun w => K (v w)) =ᶠ[𝓝[≠] z] fun w => deriv v w * K' w := by
      filter_upwards [ht.eventually hKe, hKe', mem_nhdsWithin_of_mem_nhds (v.open_source.mem_nhds hz),
        hderiv e' z hz'.1] with w hw hw' hws hwd
      rw [← hw, ← hw']
      have hsymm := symm_transition e e' hws
      have hd' := deriv_comp_symm_eq (IsManifold.subset_maximalAtlas e.2)
        (IsManifold.subset_maximalAtlas e'.2) (y := e'.1.symm w) hws.2 (e'.1.map_target hws.1)
        (hf _ hwd.1)
      rw [e'.1.right_inv hws.1, show e.1 (e'.1.symm w) = v w from rfl] at hd'
      have : deriv v w ≠ 0 := deriv_transition_ne_zero e e' hws
      simp only [R]
      rw [hd', show e.1.symm (v w) = e'.1.symm w from hsymm,
        show (e'.1.symm ≫ₕ e.1) = v from rfl]
      field_simp
    exact tendsto_nhds_unique (((hKa.continuousAt.comp hvc).tendsto.mono_left
      nhdsWithin_le_nhds).congr' heq)
      ((hc.mul hKa'.continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
  · set e := chartMem (P.point i)
    set c := chartAt ℂ (P.point i) (P.point i)
    have hct : c ∈ e.1.target := mem_chart_target ℂ (P.point i)
    obtain ⟨hφ, hsrc, hzero⟩ := P.2 i
    have hmer : MeromorphicAt (f ∘ e.1.symm) c := by
      have hψ := P.analyticAt_coord_chart_symm i
      have h0 : (P.coord i ∘ e.1.symm) c = 0 := by
        simp only [Function.comp_apply, c, e]
        rw [(chartAt ℂ (P.point i)).left_inv (mem_chart_source ℂ _)]
        exact hzero
      refine ((show MeromorphicAt (f ∘ (P.coord i).symm) ((P.coord i ∘ e.1.symm) c) by
        rw [h0]
        exact meromorphicAt_of_meromorphicOrderAt_ne_zero (hpole i).ne).comp_analyticAt hψ).congr ?_
      refine Filter.EventuallyEq.filter_mono ?_ nhdsWithin_le_nhds
      filter_upwards [(e.1.continuousAt_symm hct).preimage_mem_nhds
        ((P.coord i).open_source.mem_nhds (show e.1.symm c ∈ (P.coord i).source by
          simpa [c, e, chartMem] using hsrc))] with w hw
      simp only [Function.comp_apply]
      rw [(P.coord i).left_inv hw]
    have hg : MeromorphicAt (fun w => g (e.1.symm w)) c :=
      MeromorphicAt.fun_prod fun a _ => hmer.sub (MeromorphicAt.const _ _)
    refine (hg.div hmer.deriv).congr ?_
    filter_upwards [hderiv e c hct, mem_nhdsWithin_of_mem_nhds (e.1.open_target.mem_nhds hct)]
      with w hw hwt
    exact (hθR e w hwt hw.1 hw.2).symm
  · refine (hfin fun y => ?_ : {y | y ∉ range P.point ∧
      (chartDeriv f y = 0 ∨ g y = 0)}.Finite).subset fun y hy => ⟨hy.1, ?_⟩
    · have hne : ∀ a ∈ hcrit.toFinset, ∀ᶠ y' in 𝓝[≠] y, f y' ≠ f a := by
        intro a _
        set e := chartMem y
        have hys : y ∈ e.1.source := mem_chart_source ℂ y
        have ht : Tendsto e.1 (𝓝[≠] y) (𝓝[≠] (e.1 y)) := by
          refine tendsto_nhdsWithin_iff.2
            ⟨(e.1.continuousAt hys).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
            (e.1.open_source.mem_nhds hys)] with y' hne hs h0
          exact hne (e.1.injOn hs hys h0)
        have hF : MeromorphicAt (fun v => f (e.1.symm v) - f a) (e.1 y) := by
          by_cases h : y ∈ range P.point
          · obtain ⟨i, rfl⟩ := h
            have hψ := P.analyticAt_coord_chart_symm i
            obtain ⟨hφ, hsrc, hzero⟩ := P.2 i
            refine (MeromorphicAt.congr ((show MeromorphicAt (f ∘ (P.coord i).symm)
              ((P.coord i ∘ e.1.symm) (e.1 (P.point i))) by
                rw [Function.comp_apply, e.1.left_inv hys, hzero]
                exact meromorphicAt_of_meromorphicOrderAt_ne_zero (hpole i).ne).comp_analyticAt hψ)
              (Filter.EventuallyEq.filter_mono ?_ nhdsWithin_le_nhds)).sub
              (MeromorphicAt.const _ _)
            filter_upwards [(e.1.continuousAt_symm (e.1.map_source hys)).preimage_mem_nhds
              ((P.coord i).open_source.mem_nhds (by rwa [e.1.left_inv hys]))] with w hw
            simp only [Function.comp_apply]
            rw [(P.coord i).left_inv hw]
          · exact ((han e _ (e.1.map_source hys) (by rwa [e.1.left_inv hys])).sub
              analyticAt_const).meromorphicAt
        rcases hF.eventually_eq_zero_or_eventually_ne_zero with h | h
        · obtain ⟨v, hv, hd⟩ := ((eventually_eventually_nhdsWithin.2 h).and
            ((hderiv e _ (e.1.map_source hys)).and self_mem_nhdsWithin)).exists
          obtain ⟨⟨-, hd⟩, hvne⟩ := hd
          refine absurd ?_ hd
          rw [isOpen_compl_singleton.nhdsWithin_eq hvne] at hv
          have he : f ∘ e.1.symm =ᶠ[𝓝 v] fun _ => f a := hv.mono fun w hw => sub_eq_zero.1 hw
          exact he.deriv_eq.trans (deriv_const v _)
        · filter_upwards [ht.eventually h, mem_nhdsWithin_of_mem_nhds
            (e.1.open_source.mem_nhds hys)] with y' hy' hs h0
          rw [e.1.left_inv hs, h0, sub_self] at hy'
          exact hy' rfl
      filter_upwards [hev y, (eventually_all_finset _).2 hne] with y' h1 h2 h3
      rcases h3.2 with h | h
      · exact h1.2 h
      · obtain ⟨a, ha, ha0⟩ := Finset.prod_eq_zero_iff.1 h
        exact h2 a ha (sub_eq_zero.1 ha0)
    · by_contra! h
      have hys : y ∈ (chartAt ℂ y).source := mem_chart_source ℂ y
      have h0 := hθR (chartMem y) _ (mem_chart_target ℂ y)
        (by simpa [chartMem] using hy.1) h.1
      rw [hy.2] at h0
      rcases div_eq_zero_iff.1 h0.symm with h' | h'
      · exact h.2 (by simpa [chartMem] using h')
      · exact h.1 h'

end FarTopology.ConformalBlocks

end
