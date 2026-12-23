/-
A homeomorphism from a bounded open set of space made smooth without moving the frontier.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.InteriorSmoothing
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Smoothing a homeomorphism on a bounded open set relative to its frontier

A homeomorphism from a bounded open set of space to a smooth three-manifold becomes a local
diffeomorphism on all of the set after composition with a homeomorphism of space which is the
identity outside the set.  The set is exhausted by the compact sets of points at distance at least
`1 / (n + 1)` from the outside; at the `n`-th step handles are straightened near one of them by a
motion of size `2⁻ⁿ` which fixes the points deep inside, so that the motions converge uniformly
and are stationary near every point of the set.

## Main results

* `ShortProofs.TuraevViroExtended.exists_homeomorph_regular_source`
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended

open Canon.Smoothing (regularSet)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]

/-- The level of the `n`-th step. -/
private def level (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem level_pos (n : ℕ) : 0 < level n := Nat.one_div_pos_of_nat

private theorem level_antitone {m n : ℕ} (h : m ≤ n) : level n ≤ level m :=
  Nat.one_div_le_one_div h

/-- The points at distance at least `a` from the outside of a bounded open set form a compact
subset of it. -/
private theorem isCompact_setOf_le_infDist {V : Set E3} (hb : Bornology.IsBounded V) {a : ℝ}
    (ha : 0 < a) : IsCompact {y | a ≤ infDist y Vᶜ} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le continuous_const
    (continuous_infDist_pt _)) (hb.subset fun y hy => by_contra fun h => ?_)
  have : infDist y Vᶜ = 0 := infDist_zero_of_mem h
  exact absurd (show a ≤ infDist y Vᶜ from hy) (by rw [this]; exact not_le.2 ha)

private theorem mem_of_infDist_pos {V : Set E3} {y : E3} (hy : 0 < infDist y Vᶜ) : y ∈ V :=
  by_contra fun h => hy.ne' (infDist_zero_of_mem h)

/-- A continuous injective map of space which is the identity outside a bounded set and covers
that set is a homeomorphism. -/
private theorem exists_homeomorph_of_eqOn_compl {V : Set E3} (hb : Bornology.IsBounded V)
    {f : E3 → E3} (hf : Continuous f) (hinj : Function.Injective f) (hid : EqOn f id Vᶜ)
    (hsurj : V ⊆ range f) : ∃ τ : E3 ≃ₜ E3, (τ : E3 → E3) = f := by
  have hc : IsClosedMap f := fun A hA => by
    have hsplit : f '' A = f '' (A ∩ closure V) ∪ (A ∩ (interior V)ᶜ) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨y, hy, rfl⟩
        by_cases hy' : y ∈ closure V
        · exact .inl ⟨y, ⟨hy, hy'⟩, rfl⟩
        · have hyV : y ∉ V := fun h => hy' (subset_closure h)
          exact .inr ⟨by rw [hid hyV]; exact hy, by
            rw [hid hyV]
            exact fun h => hyV (interior_subset h)⟩
      · rintro z (⟨y, ⟨hy, -⟩, rfl⟩ | ⟨hz, hz'⟩)
        · exact mem_image_of_mem f hy
        · refine ⟨z, hz, ?_⟩
          by_cases hzV : z ∈ V
          · exact hid.closure hf continuous_id (by rwa [closure_compl])
          · exact hid hzV
    rw [hsplit]
    exact ((hb.isCompact_closure.inter_left hA).image hf).isClosed.union
      (hA.inter isOpen_interior.isClosed_compl)
  have hbij : Function.Bijective f := ⟨hinj, fun z => by
    by_cases hz : z ∈ V
    · exact hsurj hz
    · exact ⟨z, hid hz⟩⟩
  exact ⟨(Equiv.ofBijective f hbij).toHomeomorphOfContinuousClosed hf hc, rfl⟩

/-- The source of an open partial homeomorphism, as an open submanifold of space. -/
private abbrev sourceOpens (e : OpenPartialHomeomorph E3 N) : TopologicalSpace.Opens E3 :=
  ⟨e.source, e.open_source⟩

/-- The homeomorphism of a source onto the target, for the open submanifolds. -/
private def sourceHomeomorph (e : OpenPartialHomeomorph E3 N) :
    sourceOpens e ≃ₜ
      (⟨e.target, e.open_target⟩ : TopologicalSpace.Opens N) :=
  e.toHomeomorphSourceTarget

/-- One step: a homeomorphism of the source with compact support, regular at the points at level
`n`, is replaced by one regular at the next level, with the same values deep inside and uniformly
as near as wished. -/
private theorem exists_step (e : OpenPartialHomeomorph E3 N) (hb : Bornology.IsBounded e.source)
    (n : ℕ) (T : sourceOpens e ≃ₜ sourceOpens e)
    (hT : ∃ K, IsCompact K ∧ ∀ p ∉ K, T p = p)
    (hreg : {p : sourceOpens e | level n ≤ infDist (p : E3) e.sourceᶜ} ⊆
      regularSet (T.trans (sourceHomeomorph e))) :
    ∃ T' : sourceOpens e ≃ₜ sourceOpens e,
      (∃ K, IsCompact K ∧ ∀ p ∉ K, T' p = p) ∧
      {p : sourceOpens e | level (n + 1) ≤ infDist (p : E3) e.sourceᶜ} ⊆
        regularSet (T'.trans (sourceHomeomorph e)) ∧
      (∀ p : sourceOpens e, dist (T' p : E3) (T p) ≤ (1 / 2) ^ n) ∧
      ∀ p : sourceOpens e, 2 * level n ≤ infDist (p : E3) e.sourceᶜ → T' p = T p := by
  set d : E3 → ℝ := fun y => infDist y e.sourceᶜ
  have hd : Continuous fun p : sourceOpens e => d p :=
    (continuous_infDist_pt _).comp continuous_subtype_val
  obtain ⟨K₀, hK₀, hTK₀⟩ := hT
  obtain ⟨σ, K, hK, -, hσK, hσP, hdist, hC⟩ := BorderedFloer.exists_regular_compact_small
    (T.trans (sourceHomeomorph e)) (P := {p : sourceOpens e | 2 * level n ≤ d p})
    (isClosed_le continuous_const hd)
    (fun p hp => hreg (show level n ≤ d p by
      linarith [level_pos n, show 2 * level n ≤ d p from hp]))
    (C := {p : sourceOpens e | level (n + 1) ≤ d p})
    (Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
      (isCompact_setOf_le_infDist hb (level_pos _)) fun y hy =>
      ⟨⟨y, mem_of_infDist_pos ((level_pos _).trans_le hy)⟩, rfl⟩)
    (U := univ) isOpen_univ (subset_univ _) (j := fun p => (T p : E3))
    (continuous_subtype_val.comp T.continuous) (show (0 : ℝ) < (1 / 2) ^ n by positivity)
  refine ⟨σ.trans T, ⟨K ∪ K₀, hK.union hK₀, fun p hp => ?_⟩, fun p hp => hC (.inr hp), hdist,
    fun p hp => congrArg T (hσP hp)⟩
  rw [mem_union, not_or] at hp
  exact (congrArg T (hσK p hp.1)).trans (hTK₀ p hp.2)

/-- A homeomorphism from a bounded open set of space to a smooth three-manifold becomes a local
diffeomorphism on all of it after composition with a homeomorphism of space which is the identity
outside the set. -/
theorem exists_homeomorph_regular_source (e : OpenPartialHomeomorph E3 N)
    (hb : Bornology.IsBounded e.source) :
    ∃ τ : E3 ≃ₜ E3, EqOn τ id e.sourceᶜ ∧
      ∀ y ∈ e.source, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (e ∘ τ) y := by
  classical
  set d : E3 → ℝ := fun y => infDist y e.sourceᶜ
  -- the first level
  obtain ⟨T₀, hT₀, hreg₀⟩ : ∃ T₀ : sourceOpens e ≃ₜ sourceOpens e,
      (∃ K, IsCompact K ∧ ∀ p ∉ K, T₀ p = p) ∧
      {p : sourceOpens e | level 0 ≤ d p} ⊆ regularSet (T₀.trans (sourceHomeomorph e)) := by
    obtain ⟨σ, K, hK, -, hσK, -, -, hC⟩ := BorderedFloer.exists_regular_compact_small
      (sourceHomeomorph e) (P := ∅) isClosed_empty (empty_subset _)
      (C := {p : sourceOpens e | level 0 ≤ d p})
      (Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
        (isCompact_setOf_le_infDist hb (level_pos _)) fun y hy =>
        ⟨⟨y, mem_of_infDist_pos ((level_pos _).trans_le hy)⟩, rfl⟩)
      (U := univ) isOpen_univ (subset_univ _) continuous_subtype_val one_pos
    exact ⟨σ, ⟨K, hK, hσK⟩, fun p hp => hC (.inr hp)⟩
  choose next hnext₁ hnext₂ hnext₃ hnext₄ using exists_step e hb
  let seq : ∀ n, {T : sourceOpens e ≃ₜ sourceOpens e //
        (∃ K, IsCompact K ∧ ∀ p ∉ K, T p = p) ∧
        {p : sourceOpens e | level n ≤ d p} ⊆ regularSet (T.trans (sourceHomeomorph e))} :=
    fun n => Nat.rec ⟨T₀, hT₀, hreg₀⟩
      (fun n p => ⟨next n p.1 p.2.1 p.2.2, hnext₁ n p.1 p.2.1 p.2.2, hnext₂ n p.1 p.2.1 p.2.2⟩) n
  -- the members as maps of space
  let g : ℕ → E3 → E3 := fun n y => if hy : y ∈ e.source then ((seq n).1 ⟨y, hy⟩ : E3) else y
  have hgV : ∀ n {y} (hy : y ∈ e.source), g n y = (seq n).1 ⟨y, hy⟩ := fun n y hy => dif_pos hy
  have hid : ∀ n, EqOn (g n) id e.sourceᶜ := fun n y hy => dif_neg hy
  have hgc : ∀ n, Continuous (g n) := fun n => by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : y ∈ e.source
    · refine (e.open_source.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨y, hy⟩)).1 ?_
      refine ((continuous_subtype_val.comp (seq n).1.continuous).continuousAt).congr
        (Eventually.of_forall fun p => (hgV n p.2).symm)
    · obtain ⟨K, hK, hKid⟩ := (seq n).2.1
      refine continuousAt_id.congr (eventually_of_mem
        ((hK.image continuous_subtype_val).isClosed.isOpen_compl.mem_nhds
          fun ⟨p, _, hp⟩ => hy (hp ▸ p.2)) fun z hz => ?_)
      by_cases hzV : z ∈ e.source
      · rw [hgV n hzV, hKid ⟨z, hzV⟩ fun h => hz ⟨_, h, rfl⟩]
        rfl
      · exact (hid n hzV).symm
  have hdist : ∀ y n, dist (g n y) (g (n + 1) y) ≤ 1 * (1 / 2) ^ n := fun y n => by
    rw [one_mul, dist_comm]
    by_cases hy : y ∈ e.source
    · rw [hgV _ hy, hgV _ hy]
      exact hnext₃ n _ (seq n).2.1 (seq n).2.2 _
    · rw [hid _ hy, hid _ hy, dist_self]
      positivity
  have hstable : ∀ {m n : ℕ} {y : E3}, m ≤ n → 2 * level m ≤ d y → g n y = g m y := by
    intro m n y hmn hy
    have hy' : y ∈ e.source := mem_of_infDist_pos (lt_of_lt_of_le
      (mul_pos two_pos (level_pos m)) hy)
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hmn ih =>
      rw [hgV _ hy'] at *
      refine Eq.trans (congrArg Subtype.val (hnext₄ n _ (seq n).2.1 (seq n).2.2 ⟨y, hy'⟩ ?_))
        (by simpa [hgV _ hy'] using ih)
      exact le_trans (mul_le_mul_of_nonneg_left (level_antitone hmn) (by norm_num)) hy
  -- the limit
  choose f hf using fun y => cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) (hdist y))
  have hbound : ∀ y n, dist (g n y) (f y) ≤ 1 * (1 / 2) ^ n / (1 - 1 / 2) := fun y n =>
    dist_le_of_le_geometric_of_tendsto (1 / 2) 1 (by norm_num) (hdist y) (hf y) n
  have hlim : Tendsto (fun n : ℕ => 1 * (1 / 2 : ℝ) ^ n / (1 - 1 / 2)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul 1).div_const (1 - 1 / 2)
  have hunif : TendstoUniformly (fun n => g n) f atTop := by
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [hlim.eventually (eventually_lt_nhds hε)] with n hn y
    rw [dist_comm]
    exact lt_of_le_of_lt (hbound y n) hn
  have hfc : Continuous f :=
    hunif.continuous (Frequently.of_forall hgc)
  have hfid : EqOn f id e.sourceᶜ := fun y hy =>
    tendsto_nhds_unique (hf y) (tendsto_const_nhds.congr fun n => (hid n hy).symm)
  -- stationary near the points of the source
  have hpos : ∀ y ∈ e.source, ∃ m, 2 * level m < d y := fun y hy => by
    have hne : e.sourceᶜ.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
      exact NormedSpace.unbounded_univ ℝ E3 (h ▸ hb)
    have hdy : 0 < d y :=
      (e.open_source.isClosed_compl.notMem_iff_infDist_pos hne).1 fun h => h hy
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hdy)
    exact ⟨m, by
      have : level m < d y / 2 := hm
      linarith⟩
  have hfeq : ∀ {m : ℕ} {y : E3}, 2 * level m ≤ d y → ∀ {n}, m ≤ n → f y = g n y :=
    fun {m y} hy {n} hn => (tendsto_nhds_unique (hf y) (tendsto_atTop_of_eventually_const
      (i₀ := m) fun k hk => hstable hk hy)).trans (hstable hn hy).symm
  have hmaps : ∀ y ∈ e.source, f y ∈ e.source := fun y hy => by
    obtain ⟨m, hm⟩ := hpos y hy
    rw [hfeq hm.le le_rfl, hgV m hy]
    exact ((seq m).1 ⟨y, hy⟩).2
  have hinj : Function.Injective f := by
    intro y y' h
    by_cases hy : y ∈ e.source <;> by_cases hy' : y' ∈ e.source
    · obtain ⟨m, hm⟩ := hpos y hy
      obtain ⟨m', hm'⟩ := hpos y' hy'
      rw [hfeq hm.le (le_max_left m m'), hfeq hm'.le (le_max_right m m')] at h
      rw [hgV _ hy, hgV _ hy'] at h
      exact congrArg Subtype.val ((seq _).1.injective (Subtype.ext h))
    · exact absurd (hmaps y hy) (by rw [h, hfid hy']; exact hy')
    · exact absurd (hmaps y' hy') (by rw [← h, hfid hy]; exact hy)
    · rwa [hfid hy, hfid hy'] at h
  have hsurj : e.source ⊆ range f := fun z hz => by
    refine image_subset_range f (closure e.source)
      ((hb.isCompact_closure.image hfc).isClosed.mem_of_tendsto
        (b := atTop) (f := fun n => f ((seq n).1.symm ⟨z, hz⟩ : E3)) ?_
        (Eventually.of_forall fun n =>
          mem_image_of_mem f (subset_closure ((seq n).1.symm ⟨z, hz⟩).2)))
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hlim)
    rw [dist_comm]
    refine le_trans (le_of_eq ?_) (hbound ((seq n).1.symm ⟨z, hz⟩ : E3) n)
    rw [hgV n ((seq n).1.symm ⟨z, hz⟩).2]
    simp
  obtain ⟨τ, hτ⟩ := exists_homeomorph_of_eqOn_compl hb hfc hinj hfid hsurj
  refine ⟨τ, fun y hy => by rw [hτ]; exact hfid hy, fun y hy => ?_⟩
  obtain ⟨m, hm⟩ := hpos y hy
  rw [hτ]
  refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
    (FactorizationHomology.isLocalDiffeomorph_opens_val
      (sourceOpens e) ⟨y, hy⟩)
    (IsLocalDiffeomorphAt.comp (𝓡 3) N
      ((seq m).2.2 (show level m ≤ d y by linarith [level_pos m]) :
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ((seq m).1.trans (sourceHomeomorph e)) ⟨y, hy⟩)
      (FactorizationHomology.isLocalDiffeomorph_opens_val _ _)) ?_
  filter_upwards [(isOpen_lt continuous_const ((continuous_infDist_pt e.sourceᶜ).comp
    continuous_subtype_val)).mem_nhds (show 2 * level m < d (⟨y, hy⟩ : e.source).1 from hm)]
    with x hx
  show e (f x.1) = _
  rw [hfeq (m := m) (le_of_lt hx) le_rfl, hgV m x.2]
  rfl

end ShortProofs.TuraevViroExtended
