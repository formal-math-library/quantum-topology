/-
Self-intersection numbers and pushoffs in tubes.
-/
import Canon.Lemmas.Manifold.TubeIntersection.Cores
import Canon.Manifold.SelfIntersection

/-!
# Self-intersection numbers of maps with tubes

A small non-zero pushoff of a map `g` with a tube meets `g` once near every ordered double point
and nowhere else, so their intersection number is the signed count of the ordered double points.
For two cores of tubes joined by a homotopy these counts agree: the homotopy is used against a
pushoff of the first core and against a pushoff of the second.

## Main results

* `Manifold.eventually_intersectionNumber_pushoff_self`: the pushoff counts double points.
* `Manifold.selfIntersectionNumber_eq_of_homotopic_cores`: homotopy invariance.
-/

open Set Filter Module Metric Function MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  {oA : Orientation IA A} {oN : Orientation IN N} {g g₀ g₁ : A → N} {G G₀ G₁ : A × EA → N}

omit [FiniteDimensional ℝ EA] [IsManifold IA ∞ A] [IsManifold IN ∞ N] [FiniteDimensional ℝ EN] in
/-- Near a point of the core a tube is injective. -/
theorem exists_injOn_nhds_prod (hG : IsLocalDiffeomorph (IA.prod 𝓘(ℝ, EA)) IN ∞ G) (a : A) :
    ∃ U ∈ 𝓝 a, ∃ r > (0 : ℝ), InjOn G (U ×ˢ ball (0 : EA) r) := by
  obtain ⟨Φ, hΦ, heq⟩ := hG (a, 0)
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 (Φ.open_source.mem_nhds hΦ)
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
  exact ⟨U, hU, r, hr, (Φ.toPartialEquiv.injOn.congr heq.symm).mono
    fun p hp => hUV ⟨hp.1, hrV hp.2⟩⟩

/-- **A small pushoff counts the double points**: for every small non-zero `v` the pushoff is
transverse to the core, and their intersection number is the sum of the signs of the ordered
double points, if these are transverse and all pairs stay in a compact set. -/
theorem eventually_intersectionNumber_pushoff_self [IA.Boundaryless] [T2Space A] [T2Space N]
    (hG : IsLocalDiffeomorph (IA.prod 𝓘(ℝ, EA)) IN ∞ G) (hg : ∀ a, G (a, 0) = g a)
    {LA : Set A} (hLA : IsCompact LA)
    (hdp : ∀ a b, a ≠ b → g a = g b → a ∈ interior LA ∧ b ∈ interior LA)
    (hsign : ∀ a b, a ≠ b → g a = g b → intersectionSign oA oA oN g g a b ≠ 0)
    (hL : ∀ᶠ v in 𝓝[≠] (0 : EA), ∀ a b, g a = G (b, v) → a ∈ LA ∧ b ∈ LA) :
    ∀ᶠ v in 𝓝[≠] (0 : EA), Transverse IA IA IN g (fun b => G (b, v)) ∧
      intersectionNumber oA oA oN g (fun b => G (b, v)) =
        ∑ᶠ p ∈ {p : A × A | p.1 ≠ p.2 ∧ g p.1 = g p.2},
          intersectionSign oA oA oN g g p.1 p.2 := by
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · exact Eventually.of_forall fun v => ⟨fun a => hA.elim a,
      finsum_congr fun p => hA.elim p.1⟩
  have hdim := finrank_add_finrank_of_tube hG a₀
  have hgs : ContMDiff IA IN ∞ g := (funext hg : (fun a => G (a, 0)) = g) ▸ contMDiff_pushoff hG 0
  have hg0 : (fun b => G (b, (0 : EA))) = g := funext hg
  have := Manifold.locallyCompact_of_finiteDimensional (M := A) IA
  -- a neighbourhood of the diagonal without pairs
  choose U hU r hr hinj using fun a => exists_injOn_nhds_prod hG a
  choose Q hQa hQU hQ using fun a => local_compact_nhds (hU a)
  obtain ⟨t, -, ht⟩ := hLA.elim_nhds_subcover (fun a => interior (Q a))
    fun a _ => interior_mem_nhds.2 (hQa a)
  let W : Set (A × A) := ⋃ a ∈ t, interior (Q a) ×ˢ interior (Q a)
  let C : Set (A × A) := (LA ×ˢ LA) \ W
  have hWo : IsOpen W := isOpen_biUnion fun a _ => isOpen_interior.prod isOpen_interior
  have hW : ∀ p ∈ C, g p.1 = G (p.2, 0) → p.1 ≠ p.2 := fun p hp _ he => by
    obtain ⟨a, ha, hpa⟩ := mem_iUnion₂.1 (ht hp.1.1)
    exact hp.2 (mem_biUnion ha ⟨hpa, he ▸ hpa⟩)
  have hsmall : ∀ᶠ v in 𝓝 (0 : EA), ∀ a ∈ t, ‖v‖ < r a :=
    (eventually_all_finset t).2 fun a _ =>
      (isOpen_lt continuous_norm continuous_const).eventually_mem (by simpa using hr a)
  have hdiag : ∀ v, (∀ a ∈ t, ‖v‖ < r a) → ∀ a ∈ t, ∀ b ∈ Q a, ∀ c ∈ Q a,
      g b = G (c, v) → b = c ∧ v = 0 := fun v hv a ha b hb c hc h => by
    have h' := hinj a (show (b, (0 : EA)) ∈ _ from ⟨hQU a hb, mem_ball_self (hr a)⟩)
      (show (c, v) ∈ _ from ⟨hQU a hc, mem_ball_zero_iff.2 (hv a ha)⟩) (by rw [hg]; exact h)
    exact ⟨congrArg Prod.fst h', (congrArg Prod.snd h').symm⟩
  have hcount := eventually_finsum_pushoff_eq (oA := oA) (oB := oA) (oN := oN) (v₀ := (0 : EA))
    hG hgs ((hLA.prod hLA).diff hWo) (fun p hp h => by
      have hne := hW p hp h
      have hint := hdp p.1 p.2 hne (h.trans (hg p.2))
      have hout : p ∉ ⋃ a ∈ t, Q a ×ˢ Q a := fun hpQ => by
        obtain ⟨a, ha, hpa⟩ := mem_iUnion₂.1 hpQ
        exact hne (hdiag 0 (fun a _ => by simpa using hr a) a ha _ hpa.1 _ hpa.2 h).1
      rw [mem_interior_iff_mem_nhds]
      filter_upwards [(isOpen_interior.prod isOpen_interior).mem_nhds
          (show p ∈ interior LA ×ˢ interior LA from hint),
        ((t.isCompact_biUnion fun a _ => (hQ a).prod (hQ a)).isClosed.compl_mem_nhds hout)]
        with q hq hq'
      exact ⟨⟨interior_subset hq.1, interior_subset hq.2⟩, fun hqW => hq'
        (iUnion₂_mono (fun a _ => Set.prod_mono interior_subset interior_subset) hqW)⟩)
    fun p hp h => by
      rw [hg0]
      exact hsign _ _ (hW p hp h) (h.trans (hg p.2))
  filter_upwards [hL, nhdsWithin_le_nhds hsmall, nhdsWithin_le_nhds hcount,
    self_mem_nhdsWithin] with v hvL hvr hvc hv0
  have hset : {p : A × A | g p.1 = G (p.2, v)} = C ∩ {p | g p.1 = G (p.2, v)} := by
    refine Subset.antisymm (fun p hp => ⟨⟨hvL _ _ hp, fun hpW => ?_⟩, hp⟩) inter_subset_right
    obtain ⟨a, ha, hpa⟩ := mem_iUnion₂.1 hpW
    exact hv0 (hdiag v hvr a ha _ (interior_subset hpa.1) _ (interior_subset hpa.2) hp).2
  refine ⟨fun a b hab => (surjective_sumDeriv_iff_intersectionSign_ne_zero oA oA oN
    (g := fun b => G (b, v)) hdim hab).2 (hvc.1 (a, b) (hset.subset hab).1 hab), ?_⟩
  rw [intersectionNumber_eq_finsum_mem, hset, hvc.2]
  refine finsum_mem_congr (ext fun p => ?_) fun p _ => by rw [hg0]
  refine ⟨fun hp => ⟨hW p hp.1 hp.2, hp.2.trans (hg p.2)⟩, fun hp => ⟨⟨?_, fun hpW => ?_⟩,
    hp.2.trans (hg p.2).symm⟩⟩
  · exact (hdp _ _ hp.1 hp.2).imp (fun h => interior_subset h) fun h => interior_subset h
  · obtain ⟨a, ha, hpa⟩ := mem_iUnion₂.1 hpW
    exact hp.1 (hdiag 0 (fun a _ => by simpa using hr a) a ha _ (interior_subset hpa.1) _
      (interior_subset hpa.2) (hp.2.trans (hg p.2).symm)).1

omit [FiniteDimensional ℝ EN] in
/-- The self-intersection number is half the count of the ordered double points. -/
theorem selfIntersectionNumber_eq_finsum_mem (g : A → N) :
    selfIntersectionNumber oA oN g =
      (∑ᶠ p ∈ {p : A × A | p.1 ≠ p.2 ∧ g p.1 = g p.2},
        intersectionSign oA oA oN g g p.1 p.2) / 2 := by
  classical
  unfold selfIntersectionNumber
  congr 1
  rw [finsum_mem_def]
  refine finsum_congr fun p => ?_
  simp only [Set.indicator_apply, mem_ofPred_eq]
  by_cases h : p.1 = p.2
  · simp [h]
  · by_cases h' : g p.1 = g p.2
    · simp [h, h']
    · simp [h, h', intersectionSign_of_ne h']

/-- **Homotopy invariance of self-intersection numbers**: two cores of tubes joined by a homotopy
which is constant off a compact set, all of whose pairs with small non-zero pushoffs stay in a
compact set, have the same self-intersection number. -/
theorem selfIntersectionNumber_eq_of_homotopic_cores [IA.Boundaryless] [T2Space A] [T2Space N]
    (hdimA : 2 ≤ finrank ℝ EA) (heven : Even (finrank ℝ EA))
    (hG₀ : IsLocalDiffeomorph (IA.prod 𝓘(ℝ, EA)) IN ∞ G₀)
    (hG₁ : IsLocalDiffeomorph (IA.prod 𝓘(ℝ, EA)) IN ∞ G₁)
    {H : ℝ × A → N} (hH : ContMDiff (𝓘(ℝ, ℝ).prod IA) IN ∞ H) {K : Set A} (hK : IsCompact K)
    (hHK : ∀ t, ∀ a ∉ K, H (t, a) = H (0, a))
    (hH₀ : ∀ a, H (0, a) = G₀ (a, 0)) (hH₁ : ∀ a, H (1, a) = G₁ (a, 0))
    {LA : Set A} (hLA : IsCompact LA)
    (hdp₀ : ∀ a b, a ≠ b → G₀ (a, 0) = G₀ (b, 0) → a ∈ interior LA ∧ b ∈ interior LA)
    (hdp₁ : ∀ a b, a ≠ b → G₁ (a, 0) = G₁ (b, 0) → a ∈ interior LA ∧ b ∈ interior LA)
    (hs₀ : ∀ a b, a ≠ b → G₀ (a, 0) = G₀ (b, 0) →
      intersectionSign oA oA oN (fun a => G₀ (a, 0)) (fun a => G₀ (a, 0)) a b ≠ 0)
    (hs₁ : ∀ a b, a ≠ b → G₁ (a, 0) = G₁ (b, 0) →
      intersectionSign oA oA oN (fun a => G₁ (a, 0)) (fun a => G₁ (a, 0)) a b ≠ 0)
    (hL₀ : ∀ᶠ v in 𝓝[≠] (0 : EA), ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b, H (t, a) = G₀ (b, v) →
      a ∈ interior LA ∧ b ∈ interior LA)
    (hL₁ : ∀ᶠ v in 𝓝[≠] (0 : EA), ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b, H (t, a) = G₁ (b, v) →
      a ∈ interior LA ∧ b ∈ interior LA)
    {σ : EA → EA} (hσc : ContinuousAt σ 0) (hσ₀ : σ 0 = 0)
    (hσ : ∀ u, ∃ c : ℝ, 0 < c ∧ σ u = c • u)
    (hL₀₁ : ∀ᶠ p in 𝓝 (0 : EA × EA), p.1 ≠ σ p.2 → ∀ a b, G₀ (b, p.1) = G₁ (a, p.2) →
      b ∈ interior LA ∧ a ∈ interior LA) :
    selfIntersectionNumber oA oN (fun a => G₀ (a, 0)) =
      selfIntersectionNumber oA oN fun a => G₁ (a, 0) := by
  have : Nontrivial EA := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let : MeasurableSpace EA := borel EA
  have : BorelSpace EA := ⟨rfl⟩
  have hone : (-1 : ℤ) ^ (finrank ℝ EA * finrank ℝ EA) = 1 := (heven.mul_right _).neg_one_pow
  have hswap : ∀ f g : A → N,
      intersectionNumber oA oA oN g f = intersectionNumber oA oA oN f g := fun f g => by
    rw [intersectionNumber_swap oA oA oN f g, hone, one_mul]
  have hg : ∀ t, ContMDiff IA IN ∞ fun a => H (t, a) := fun t =>
    hH.comp (contMDiff_const.prodMk contMDiff_id)
  have hint : ∀ {a}, a ∈ interior LA → a ∈ LA := fun h => interior_subset h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hself₀ := eventually_intersectionNumber_pushoff_self (oA := oA) (oN := oN)
    (g := fun a => G₀ (a, 0)) hG₀ (fun a => rfl) hLA hdp₀ hs₀
    (hL₀.mono fun v hv a b h => (hv 0 h0 a b ((hH₀ a).trans h)).imp hint hint)
  have hself₁ := eventually_intersectionNumber_pushoff_self (oA := oA) (oN := oN)
    (g := fun a => G₁ (a, 0)) hG₁ (fun a => rfl) hLA hdp₁ hs₁
    (hL₁.mono fun v hv a b h => (hv 1 h1 a b ((hH₁ a).trans h)).imp hint hint)
  -- the pushoff of the first core
  obtain ⟨Z, hZ, hZtr⟩ := exists_null_forall_transverse (Measure.addHaar (G := EA)) oA oN hG₀
    (hg 1) hLA hLA 1
  obtain ⟨ε₀, hε₀, hL01'⟩ := Metric.eventually_nhds_iff_ball.1 hL₀₁
  obtain ⟨ε, hε, hvε⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_nhdsWithin_iff.1 (hself₀.and (eventually_eventually_nhdsWithin.2 hL₀)))
  have hpick : ∀ (S : Set EA), (Measure.addHaar (G := EA)) S = 0 → ∀ ρ > (0 : ℝ),
      ∃ v ∈ ball (0 : EA) ρ, v ∉ S ∧ v ≠ 0 := fun S hS ρ hρ => by
    by_contra hall
    push Not at hall
    refine (measure_ball_pos (Measure.addHaar (G := EA)) (0 : EA) hρ).ne'
      (measure_mono_null (fun v hv => ?_) (measure_union_null hS (measure_singleton (0 : EA))))
    exact (em (v ∈ S)).imp id fun h => hall v hv h
  obtain ⟨v, hvb, hvZ, hv0⟩ := hpick Z hZ (min (min ε ε₀) 1) (lt_min (lt_min hε hε₀) one_pos)
  rw [mem_ball_zero_iff, lt_min_iff, lt_min_iff] at hvb
  obtain ⟨⟨htr₀, hn₀⟩, hvev⟩ := hvε v (mem_ball_zero_iff.2 hvb.1.1) hv0
  rw [nhdsWithin_eq_nhds.2 (isOpen_compl_singleton.mem_nhds hv0)] at hvev
  have hv₁ : Transverse IA IA IN (fun a => H (1, a)) fun b => G₀ (b, v) := hZtr v hvb.2.le hvZ
    fun a b h => (hvev.self_of_nhds 1 h1 a b h).imp hint hint
  have e0 : (fun a => H (0, a)) = fun a => G₀ (a, 0) := funext hH₀
  have e1 : (fun a => H (1, a)) = fun a => G₁ (a, 0) := funext hH₁
  have hstep₁ := intersectionNumber_pushoff_eq_of_homotopy (oA := oA) (oB := oA) (oN := oN) hG₀
    hH hK hHK hLA hLA hvev (e0 ▸ htr₀) hv₁
  -- the pushoff of the second core
  have hlim : ∀ᶠ u in 𝓝 (0 : EA), ‖σ u‖ < ‖v‖ ∧ ‖u‖ < ε₀ :=
    (hσc.norm.eventually (gt_mem_nhds (by simpa [hσ₀] using norm_pos_iff.2 hv0))).and
      ((continuous_norm (E := EA)).continuousAt.eventually (gt_mem_nhds (by simpa using hε₀)))
  have hfar : ∀ u, ‖σ u‖ < ‖v‖ ∧ ‖u‖ < ε₀ → ∀ a b, G₀ (b, v) = G₁ (a, u) →
      b ∈ interior LA ∧ a ∈ interior LA := fun u hu =>
    hL01' (v, u) (by rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
                     exact ⟨hvb.1.2, hu.2⟩) fun he => hu.1.ne (congrArg norm he).symm
  have hv₁' := hv₁.symm
  simp only [hH₁] at hv₁'
  have hstab := eventually_intersectionNumber_pushoff_eq (oA := oA) (oB := oA) (oN := oN)
    (v₀ := (0 : EA)) hG₁ (contMDiff_pushoff hG₀ v) hLA hLA
    (by
      filter_upwards [hlim] with u hu b a h
      exact (hfar u hu a b h).imp hint hint)
    (fun b a h => hfar 0 hlim.self_of_nhds a b h) hv₁'
  obtain ⟨Z', hZ', hZtr'⟩ := exists_null_forall_transverse (Measure.addHaar (G := EA)) oA oN hG₁
    (hg 0) hLA hLA 1
  obtain ⟨ε', hε', huε⟩ := Metric.eventually_nhds_iff_ball.1 ((hstab.and hlim).and
    (eventually_nhdsWithin_iff.1 (hself₁.and (eventually_eventually_nhdsWithin.2 hL₁))))
  have hline : (Measure.addHaar (G := EA)) (Submodule.span ℝ {v} : Set EA) = 0 :=
    Measure.addHaar_submodule _ _ fun htop => by
      have h := finrank_span_singleton (K := ℝ) hv0
      rw [htop, finrank_top] at h
      omega
  obtain ⟨u, hub, huS, hu0⟩ := hpick _ (measure_union_null hZ' hline) (min ε' 1)
    (lt_min hε' one_pos)
  rw [mem_union, not_or] at huS
  rw [mem_ball_zero_iff, lt_min_iff] at hub
  obtain ⟨⟨⟨-, hu_stab⟩, huv⟩, hu_self⟩ := huε u (mem_ball_zero_iff.2 hub.1)
  obtain ⟨⟨htr₁, hn₁⟩, huev⟩ := hu_self hu0
  rw [nhdsWithin_eq_nhds.2 (isOpen_compl_singleton.mem_nhds hu0)] at huev
  have hu₀ : Transverse IA IA IN (fun a => H (0, a)) fun b => G₁ (b, u) := hZtr' u hub.2.le huS.1
    fun a b h => (huev.self_of_nhds 0 h0 a b h).imp hint hint
  have hstep₂ := intersectionNumber_pushoff_eq_of_homotopy (oA := oA) (oB := oA) (oN := oN) hG₁
    hH hK hHK hLA hLA huev hu₀ (e1 ▸ htr₁)
  -- from the first core to its pushoff
  obtain ⟨φ, hφ, hφ01, ⟨K', hK', hφK'⟩, hφ1⟩ := exists_contMDiff_eventually_eq_one (IA := IA) hLA
  let Hw : ℝ × A → N := fun p => G₀ (p.2, (p.1 * φ p.2) • v)
  have hHw : ContMDiff (𝓘(ℝ, ℝ).prod IA) IN ∞ Hw :=
    hG₀.contMDiff.comp (contMDiff_snd.prodMk
      ((contMDiff_fst.mul (hφ.comp contMDiff_snd)).smul contMDiff_const))
  set U := interior {b | φ b = 1}
  have hLU : LA ⊆ U := fun b hb => mem_interior_iff_mem_nhds.2 (hφ1 b hb)
  have hHwU : EqOn (fun b => Hw (1, b)) (fun b => G₀ (b, v)) U := fun b hb => by
    simp [Hw, show φ b = 1 from interior_subset (s := {b | φ b = 1}) hb]
  have hne : ∀ᶠ u' in 𝓝 u, ∀ t ∈ Icc (0 : ℝ) 1, ∀ b a, Hw (t, b) = G₁ (a, u') →
      b ∈ interior LA ∧ a ∈ interior LA := by
    filter_upwards [(Submodule.span ℝ {v}).closed_of_finiteDimensional.isOpen_compl.mem_nhds huS.2,
      (isOpen_lt continuous_norm continuous_const).eventually_mem
        (show u ∈ {w : EA | ‖w‖ < ε₀} from huv.2)] with u' hu' hu'v t ht b a h
    refine hL01' ((t * φ b) • v, u') ?_ ?_ a b h
    · rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, norm_smul,
        Real.norm_of_nonneg (mul_nonneg ht.1 (hφ01 b).1)]
      exact ⟨(mul_le_of_le_one_left (norm_nonneg v)
        (mul_le_one₀ ht.2 (hφ01 b).1 (hφ01 b).2)).trans_lt hvb.1.2, hu'v⟩
    · intro he
      obtain ⟨c, hc, hcu⟩ := hσ u'
      have h' : u' = c⁻¹ • ((t * φ b) • v) := by
        rw [show (t * φ b) • v = σ u' from he, hcu, inv_smul_smul₀ hc.ne']
      exact hu' (h' ▸ Submodule.smul_mem _ _
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)))
  have hw0 : (fun b => Hw (0, b)) = fun b => H (0, b) := funext fun b => by simp [Hw, hH₀]
  have hw1U : ∀ b a, Hw (1, b) = G₁ (a, u) → b ∈ U := fun b a h =>
    hLU (hint (hne.self_of_nhds 1 h1 b a h).1)
  have hw1 : Transverse IA IA IN (fun b => Hw (1, b)) fun a => G₁ (a, u) := fun b a h => by
    have hb := hw1U b a h
    have e : (fun b => Hw (1, b)) =ᶠ[𝓝 b] fun b => G₀ (b, v) :=
      Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds hb) hHwU
    have hd := (huε u (mem_ball_zero_iff.2 hub.1)).1.1.1 b a (e.eq_of_nhds.symm.trans h)
    unfold sumDeriv at hd ⊢
    rw [e.mfderiv_eq]
    exact hd
  have hstep₃ := intersectionNumber_pushoff_eq_of_homotopy (oA := oA) (oB := oA) (oN := oN) hG₁
    hHw hK' (fun t b hb => by simp [Hw, hφK' b hb]) hLA hLA hne (hw0 ▸ hu₀) hw1
  rw [hw0, intersectionNumber_congr isOpen_interior hHwU hw1U
    fun b a h => hLU (hint (hfar u huv a b h).1)] at hstep₃
  rw [selfIntersectionNumber_eq_finsum_mem, selfIntersectionNumber_eq_finsum_mem, ← hn₀, ← hn₁]
  congr 1
  rw [← e0, hstep₁, e1, hswap, ← hu_stab, ← hstep₃, hstep₂, e1]

end Manifold
