/-
The design in a handle with a straight collar.
-/
import Canon.Lemmas.TopologicalFour.Skyscraper.DesignTree.Frontier
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The design in a handle

Let a space have a straight collar, the model times the whole interval, over a compact core.
Placing the tori of a tree in the model by maps that agree with the patterns on boundaries gives a
design: the region of a node is its torus times its interval.  The gap of a torus is then the
open torus times the open gap, and with its part of the closed set of the design it is the torus
times the closed gap; the central gap with its part is the core.

* `TopologicalFour.Skyscraper.DesignTree.HandleModel`: the straight collar and the placed tori.
* `TopologicalFour.Skyscraper.DesignTree.HandleModel.design`: the design.
* `TopologicalFour.Skyscraper.DesignTree.HandleModel.gap_union_frontierSet`: the closed gaps.
* `TopologicalFour.Skyscraper.DesignTree.HandleModel.central_union_frontierSet`: the central one.
-/

open Set Function Metric Filter Topology

namespace TopologicalFour.Skyscraper.DesignTree

universe u v w

variable {V : Type v} [MetricSpace V]

/-- A straight collar over a core, and placements of the tori of a tree in the model which make
them small. -/
structure HandleModel (T : DesignTree.{u} V) (H : Type w) [MetricSpace H] where
  /-- The collar. -/
  chart : V × ℝ → H
  /-- The core. -/
  center : Set H
  /-- The placement of the torus of a node. -/
  place : ∀ n, T.Node n → V → V
  continuousOn_chart : ContinuousOn chart (univ ×ˢ Icc T.a T.b)
  injOn_chart : InjOn chart (univ ×ˢ Icc T.a T.b)
  isOpen_chart : ∀ W : Set V, IsOpen W → W ⊆ T.boundaryᶜ → ∀ s t, T.a ≤ s → t ≤ T.b →
    IsOpen (chart '' (W ×ˢ Ioo s t))
  isCompact_center : IsCompact center
  cover : center ∪ chart '' (univ ×ˢ Icc T.a T.b) = univ
  center_inter : center ∩ chart '' (univ ×ˢ Icc T.a T.b) ⊆ chart '' (univ ×ˢ {T.a})
  bottom_subset : chart '' (univ ×ˢ {T.a}) ⊆ center
  place_zero : ∀ v q, place 0 v q = q
  continuous_place : ∀ n v, Continuous (place n v)
  injective_place : ∀ n v, Injective (place n v)
  place_child : ∀ n k s, ∀ q ∈ T.boundary,
    place (n + 1) (T.child k s) q = place n (T.par n k) (T.pat n k q)
  range_place_child : ∀ n k s,
    range (place (n + 1) (T.child k s)) = place n (T.par n k) '' range (T.pat n k)
  small_place : ∀ δ > 0, ∀ᶠ n in atTop, ∀ v, diam (range (place n v)) < δ
  small_iv : ∀ δ > 0, ∀ᶠ n in atTop, ∀ v, (T.iv n v).2 - (T.iv n v).1 < δ

/-- The interval of a node lies in the whole interval. -/
theorem Icc_iv_subset (T : DesignTree.{u} V) :
    ∀ n v, Icc (T.iv n v).1 (T.iv n v).2 ⊆ Icc T.a T.b
  | 0, _ => subset_rfl
  | n + 1, (k, s) => (T.Icc_child_subset k s).trans (Icc_iv_subset T n _)

/-- Along the side `b` of a gap the outer ends of the intervals are the end of the gap. -/
theorem edge_of_head (T : DesignTree.{u} V) {b : Bool} {m : ℕ} {k : T.S m} :
    ∀ {n : ℕ} {v : T.Node n}, T.head b n v = some ⟨m, k⟩ →
      T.edge b n v = bif b then T.l m k else T.r m k
  | 0, _, h => (Option.some_ne_none _ h.symm).elim
  | n + 1, (j, c), h => by
    rw [DesignTree.head] at h
    split_ifs at h with hc
    · have e := edge_of_head T h
      subst hc
      cases c <;> exact e
    · cases h
      cases b <;> cases c <;> first | exact absurd rfl hc | rfl

/-- Along the lower side of the central gap the lower ends are the lower end of all. -/
theorem fst_iv_of_head (T : DesignTree.{u} V) :
    ∀ {n : ℕ} {v : T.Node n}, T.head false n v = none → (T.iv n v).1 = T.a
  | 0, _, _ => rfl
  | n + 1, (j, c), h => by
    rw [DesignTree.head] at h
    split_ifs at h with hc
    subst hc
    have e := fst_iv_of_head T (n := n) h
    exact e

namespace HandleModel

variable {T : DesignTree.{u} V} {H : Type w} [MetricSpace H] (M : T.HandleModel H)

/-- The collar of a node. -/
def nodeCollar (n : ℕ) (v : T.Node n) (p : V × ℝ) : H :=
  M.chart (M.place n v p.1, p.2)

theorem image_nodeCollar (n : ℕ) (v : T.Node n) (A : Set V) (I : Set ℝ) :
    M.nodeCollar n v '' (A ×ˢ I) = M.chart '' ((M.place n v '' A) ×ˢ I) := by
  rw [show M.nodeCollar n v = M.chart ∘ Prod.map (M.place n v) id from rfl, image_comp,
    prodMap_image_prod, image_id]

/-- The core of a node. -/
def nodeCore : ∀ n, T.Node n → Set H
  | 0, _ => M.center
  | n + 1, v => M.chart '' (range (M.place (n + 1) v) ×ˢ {(T.iv (n + 1) v).1})

/-- The region of a node. -/
def nodeRegion : ∀ n, T.Node n → Set H
  | 0, _ => univ
  | n + 1, v =>
    M.chart '' (range (M.place (n + 1) v) ×ˢ Icc (T.iv (n + 1) v).1 (T.iv (n + 1) v).2)

theorem image_band (n : ℕ) (v : T.Node n) :
    M.nodeCollar n v '' (univ ×ˢ Icc (T.iv n v).1 (T.iv n v).2) =
      M.chart '' (range (M.place n v) ×ˢ Icc (T.iv n v).1 (T.iv n v).2) := by
  rw [M.image_nodeCollar, image_univ]

theorem mem_box {n : ℕ} {v : T.Node n} {y : V} {t : ℝ}
    (ht : t ∈ Icc (T.iv n v).1 (T.iv n v).2) : (y, t) ∈ univ ×ˢ Icc T.a T.b :=
  ⟨mem_univ _, T.Icc_iv_subset n v ht⟩

/-- The part of the collar of a node over a set and an interval of a child is in the region. -/
theorem nodeRegion_child (n : ℕ) (k : T.S n) (s : Bool) :
    M.nodeRegion (n + 1) (T.child k s) = M.nodeCollar n (T.par n k) '' (range (T.pat n k) ×ˢ
      Icc (T.iv (n + 1) (T.child k s)).1 (T.iv (n + 1) (T.child k s)).2) := by
  rw [M.image_nodeCollar, ← M.range_place_child n k s]
  rfl

theorem nodeRegion_child_subset_band (n : ℕ) (k : T.S n) (s : Bool) :
    M.nodeRegion (n + 1) (T.child k s) ⊆ M.nodeCollar n (T.par n k) ''
      (univ ×ˢ Icc (T.iv n (T.par n k)).1 (T.iv n (T.par n k)).2) := by
  rw [M.nodeRegion_child]
  exact image_mono (prod_mono (subset_univ _) (T.Icc_child_subset k s))

theorem band_subset_nodeRegion : ∀ n v,
    M.nodeCollar n v '' (univ ×ˢ Icc (T.iv n v).1 (T.iv n v).2) ⊆ M.nodeRegion n v
  | 0, _ => subset_univ _
  | n + 1, v => (M.image_band (n + 1) v).le

theorem nodeCore_subset_nodeRegion : ∀ n v, M.nodeCore n v ⊆ M.nodeRegion n v
  | 0, _ => subset_univ _
  | _ + 1, v => image_mono (prod_mono subset_rfl
      (singleton_subset_iff.2 (left_mem_Icc.2 (T.fst_lt_snd _ v).le)))

theorem nodeCore_inter_band : ∀ n v,
    M.nodeCore n v ∩ M.nodeCollar n v '' (univ ×ˢ Icc (T.iv n v).1 (T.iv n v).2) ⊆
      M.nodeCollar n v '' (univ ×ˢ {(T.iv n v).1})
  | 0, v => by
    rw [M.image_band, M.image_nodeCollar, image_univ,
      show range (M.place 0 v) = univ from eq_univ_of_forall fun q => ⟨q, M.place_zero v q⟩]
    exact M.center_inter
  | n + 1, v => by
    rw [M.image_band, M.image_nodeCollar, image_univ]
    exact inter_subset_left

theorem injOn_nodeCollar (n : ℕ) (v : T.Node n) :
    InjOn (M.nodeCollar n v) (univ ×ˢ Icc (T.iv n v).1 (T.iv n v).2) := by
  rintro ⟨x, s⟩ hs ⟨y, t⟩ ht he
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (M.injOn_chart (mem_box hs.2) (mem_box ht.2) he)
  exact Prod.ext (M.injective_place n v h₁) h₂

/-- Two points of bands of nodes with equal images have equal coordinates. -/
theorem eq_of_nodeCollar_eq {n : ℕ} {v : T.Node n} {p q : V × ℝ}
    (hp : p.2 ∈ Icc (T.iv n v).1 (T.iv n v).2) (hq : q.2 ∈ Icc (T.iv n v).1 (T.iv n v).2)
    (he : M.nodeCollar n v p = M.nodeCollar n v q) : p = q :=
  M.injOn_nodeCollar n v ⟨mem_univ _, hp⟩ ⟨mem_univ _, hq⟩ he

theorem nodeRegion_child_inter_core (n : ℕ) (k : T.S n) (s : Bool) :
    M.nodeRegion (n + 1) (T.child k s) ∩ M.nodeCore n (T.par n k) ⊆
      M.nodeCollar n (T.par n k) '' (range (T.pat n k) ×ˢ {(T.iv n (T.par n k)).1}) ∩
        M.nodeCollar n (T.par n k) '' (range (T.pat n k) ×ˢ
          Icc (T.iv (n + 1) (T.child k s)).1 (T.iv (n + 1) (T.child k s)).2) := by
  rintro x ⟨hx, hc⟩
  rw [M.nodeRegion_child] at hx
  refine ⟨?_, hx⟩
  obtain ⟨p, ⟨hp, hpt⟩, rfl⟩ := hx
  have hI := T.Icc_child_subset k s hpt
  obtain ⟨p', hp', he⟩ := M.nodeCore_inter_band n (T.par n k)
    ⟨hc, mem_image_of_mem _ ⟨mem_univ _, hI⟩⟩
  obtain rfl := M.eq_of_nodeCollar_eq
    (by rw [(hp'.2 : p'.2 = _)]; exact T.edge_mem false n (T.par n k)) hI he
  exact mem_image_of_mem _ ⟨hp, hp'.2⟩

/-- The interior of a placed torus. -/
theorem place_image_compl (n : ℕ) (k : T.S n) (s : Bool) :
    M.place (n + 1) (T.child k s) '' T.boundaryᶜ =
      M.place n (T.par n k) '' (T.pat n k '' T.boundaryᶜ) := by
  rw [compl_eq_univ_sdiff, image_sdiff (M.injective_place _ _), image_univ,
    M.range_place_child, image_sdiff (T.injective_pat n k),
    image_sdiff (M.injective_place _ _), image_univ, image_image _ _ T.boundary,
    image_congr (M.place_child n k s)]

/-- The placements keep the interior of the model off its boundary. -/
theorem image_place_subset : ∀ n v {W : Set V}, W ⊆ T.boundaryᶜ →
    M.place n v '' W ⊆ T.boundaryᶜ
  | 0, v, W, hW => by
    rwa [show M.place 0 v = id from funext (M.place_zero v), image_id]
  | n + 1, (k, s), W, hW => by
    refine (image_mono hW).trans ?_
    rw [show M.place (n + 1) (k, s) '' T.boundaryᶜ = _ from M.place_image_compl n k s]
    exact image_place_subset n _ (image_subset_iff.2 fun q _ => T.pat_notMem n k q)

variable [CompactSpace V]

/-- The open set of a placed torus. -/
theorem isOpen_place_image : ∀ n v, ∀ W : Set V, IsOpen W → W ⊆ T.boundaryᶜ →
    IsOpen (M.place n v '' W)
  | 0, v, W, hW, _ => by
    rwa [show M.place 0 v = id from funext (M.place_zero v), image_id]
  | n + 1, (k, s), W, hW, hWB => by
    have hcl : IsClosedEmbedding (M.place (n + 1) (T.child k s)) :=
      (M.continuous_place _ _).isClosedEmbedding (M.injective_place _ _)
    obtain ⟨O, hO, rfl⟩ := hcl.isInducing.isOpen_iff.1 hW
    have hint := M.place_image_compl n k s
    have hopen : IsOpen (M.place (n + 1) (T.child k s) '' T.boundaryᶜ) := hint ▸
      isOpen_place_image n _ _ (T.isOpen_pat n k)
        (image_subset_iff.2 fun q _ => T.pat_notMem n k q)
    have : M.place (n + 1) (T.child k s) '' (M.place (n + 1) (T.child k s) ⁻¹' O) =
        O ∩ M.place (n + 1) (T.child k s) '' T.boundaryᶜ := by
      refine subset_antisymm ?_ fun y ⟨hy, q, hq, he⟩ => ⟨q, (he ▸ hy : _ ∈ O), he⟩
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨hq, mem_image_of_mem _ (hWB hq)⟩
    exact this ▸ hO.inter hopen

/-- A handle with placed tori carries a design. -/
def design : T.Design H where
  collar := M.nodeCollar
  core := M.nodeCore
  region := M.nodeRegion
  continuousOn_collar n v := by
    refine M.continuousOn_chart.comp
      ((M.continuous_place n v).prodMap continuous_id).continuousOn fun p hp => mem_box hp.2
  injOn_collar := M.injOn_nodeCollar
  isCompact_core
    | 0, _ => M.isCompact_center
    | n + 1, v => ((isCompact_range (M.continuous_place _ v)).prod
        isCompact_singleton).image_of_continuousOn (M.continuousOn_chart.mono fun p hp =>
          mem_box (v := v) (by rw [(hp.2 : p.2 = _)]; exact left_mem_Icc.2 (T.fst_lt_snd _ v).le))
  isCompact_region
    | 0, _ => by
      show IsCompact (univ : Set H)
      rw [← M.cover]
      exact M.isCompact_center.union
        ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn M.continuousOn_chart)
    | n + 1, v => ((isCompact_range (M.continuous_place _ v)).prod
        isCompact_Icc).image_of_continuousOn (M.continuousOn_chart.mono fun p hp =>
          mem_box hp.2)
  region_zero _ := rfl
  region_eq n v := by
    refine subset_antisymm ?_ (union_subset (union_subset (M.nodeCore_subset_nodeRegion n v)
      (M.band_subset_nodeRegion n v)) (iUnion₂_subset fun k hk => ?_))
    · cases n with
      | zero =>
        refine fun x _ => Or.inl ?_
        rcases (M.cover ▸ mem_univ x : x ∈ M.center ∪ _) with h | h
        · exact Or.inl h
        · refine Or.inr ?_
          rwa [M.image_band, show range (M.place 0 v) = univ from
            eq_univ_of_forall fun q => ⟨q, M.place_zero v q⟩]
      | succ n => exact fun x hx => Or.inl (Or.inr ((M.image_band (n + 1) v).ge hx))
    · subst hk
      exact (M.nodeRegion_child_subset_band n k true).trans (M.band_subset_nodeRegion n _)
  region_child_subset n k b :=
    (M.nodeRegion_child_subset_band n k b).trans (M.band_subset_nodeRegion n _)
  attach n k b := (M.nodeRegion_child n k b).ge
  attach_core n k b := by
    rw [M.image_nodeCollar, ← M.range_place_child n k b]
    exact subset_rfl
  collar_child n k b q hq t _ := by
    simp only [nodeCollar, M.place_child n k b q hq]
  core_inter_collar := M.nodeCore_inter_band
  top_inter_collar n k := inter_subset_left.trans (M.nodeRegion_child n k true).le
  bottom_inter_collar n k := by
    refine inter_subset_left.trans ((M.nodeRegion_child n k false).le.trans (image_mono ?_))
    rintro ⟨_, t⟩ ⟨⟨q, rfl⟩, ht⟩
    by_cases hq : q ∈ T.boundary
    · exact Or.inr ⟨mem_image_of_mem _ hq, ht⟩
    · exact Or.inl ⟨mem_image_of_mem _ hq, T.Icc_child_subset k false ht⟩
  top_inter_core n k := disjoint_left.2 fun x hx hc => by
    obtain ⟨⟨p, hp, rfl⟩, ⟨p', hp', he⟩⟩ := M.nodeRegion_child_inter_core n k true ⟨hx, hc⟩
    obtain rfl := M.eq_of_nodeCollar_eq (T.Icc_child_subset k true hp'.2)
      (by rw [(hp.2 : p.2 = _)]; exact T.edge_mem false n (T.par n k)) he
    exact (((T.fst_lt_l n k).trans (T.l_lt_r n k)).trans_le hp'.2.1).ne' hp.2
  bottom_inter_core n k :=
    (M.nodeRegion_child_inter_core n k false).trans inter_subset_left
  disjoint_region n k k' b b' hpar hne := disjoint_left.2 fun x hx hx' => by
    rw [M.nodeRegion_child] at hx hx'
    rw [← hpar] at hx'
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨p', hp', he⟩ := hx'
    obtain rfl := M.eq_of_nodeCollar_eq
      (hpar ▸ T.Icc_child_subset k' b' hp'.2) (T.Icc_child_subset k b hp.2) he
    exact (T.disjoint_pat n k k' hne hpar).notMem_of_mem_left hp.1 hp'.1
  bottom_inter_top n k := fun x ⟨hx, hx'⟩ => by
    rw [M.nodeRegion_child] at hx hx'
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨p', hp', he⟩ := hx'
    obtain rfl := M.eq_of_nodeCollar_eq (T.Icc_child_subset k true hp'.2)
      (T.Icc_child_subset k false hp.2) he
    exact absurd (hp'.2.1.trans hp.2.2) (T.l_lt_r n k).not_ge
  frontier_region n k b := by
    intro x hx
    have hcl : IsClosed (M.nodeRegion (n + 1) (T.child k b)) :=
      (((isCompact_range (M.continuous_place _ (T.child k b))).prod
        isCompact_Icc).image_of_continuousOn (M.continuousOn_chart.mono fun p hp =>
          mem_box hp.2)).isClosed
    obtain ⟨p, ⟨⟨q, hq⟩, ht⟩, rfl⟩ := (M.nodeRegion_child n k b).le (hcl.frontier_subset hx)
    rcases ht.1.eq_or_lt with h | hlo
    · exact Or.inl (mem_image_of_mem _ (Or.inl ⟨⟨q, hq⟩, h.symm⟩))
    by_cases hqB : q ∈ T.boundary
    · exact Or.inl (mem_image_of_mem _ (Or.inr ⟨⟨q, hqB, hq⟩, ht⟩))
    rcases ht.2.eq_or_lt with h | hhi
    · refine Or.inr (Or.inl ?_)
      rw [M.image_nodeCollar, image_univ, M.range_place_child]
      exact ⟨(M.place n (T.par n k) p.1, p.2), ⟨mem_image_of_mem _ ⟨q, hq⟩, h⟩, rfl⟩
    refine absurd (mem_interior.2 ⟨?_, ?_, ?_, ?_⟩) hx.2
    · exact M.nodeCollar n (T.par n k) '' ((T.pat n k '' T.boundaryᶜ) ×ˢ
        Ioo (T.iv (n + 1) (T.child k b)).1 (T.iv (n + 1) (T.child k b)).2)
    · rw [M.nodeRegion_child]
      exact image_mono (prod_mono (image_subset_range _ _) Ioo_subset_Icc_self)
    · rw [M.image_nodeCollar]
      exact M.isOpen_chart _ (M.isOpen_place_image n _ _ (T.isOpen_pat n k)
        (image_subset_iff.2 fun q _ => T.pat_notMem n k q))
        (M.image_place_subset n _ (image_subset_iff.2 fun q _ => T.pat_notMem n k q)) _ _
        (T.Icc_iv_subset _ _ (left_mem_Icc.2 (T.fst_lt_snd _ _).le)).1
        (T.Icc_iv_subset _ _ (right_mem_Icc.2 (T.fst_lt_snd _ _).le)).2
    · exact mem_image_of_mem _ ⟨⟨q, hqB, hq⟩, hlo, hhi⟩
  small δ hδ := by
    obtain ⟨η, hη, hmod⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_univ.prod isCompact_Icc).uniformContinuousOn_of_continuous M.continuousOn_chart)
      δ hδ
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((M.small_place η hη).and (M.small_iv η hη))
    refine ⟨N + 1, fun n hn v => ?_⟩
    cases n with
    | zero => exact absurd hn (Nat.not_succ_le_zero N)
    | succ n =>
      obtain ⟨h₁, h₂⟩ := hN (n + 1) ((Nat.le_succ N).trans hn)
      refine diam_le_of_forall_dist_le hδ.le ?_
      rintro _ ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩ _ ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
      refine (hmod _ (mem_box hs) _ (mem_box ht) ?_).le
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt]
      have := h₂ v
      exact ⟨(dist_le_diam_of_mem (Bornology.IsBounded.all _) hy hz).trans_lt (h₁ v),
        by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩

/-- Only the core of the root leaves the collar of its node. -/
theorem coreOnly_design : ∀ n v, 0 < n → M.design.coreOnly n v = ∅
  | n + 1, v, _ => by
    refine sdiff_eq_empty.2 ?_
    show M.chart '' _ ⊆ M.nodeCollar (n + 1) v '' _
    rw [M.image_band]
    exact M.nodeCore_subset_nodeRegion (n + 1) v

/-- The gap of a torus is the open torus times the open gap. -/
theorem gap_some (n : ℕ) (k : T.S n) : M.design.gap (some ⟨n, k⟩) =
    M.nodeCollar n (T.par n k) '' ((T.pat n k '' T.boundaryᶜ) ×ˢ Ioo (T.l n k) (T.r n k)) := by
  refine subset_antisymm ?_ fun x hx => ⟨Or.inl hx, ?_⟩
  · rintro x ⟨hx | ⟨m, v, hv, hx⟩, -⟩
    · exact hx
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · cases hv
      · rw [M.coreOnly_design m v hm] at hx
        exact hx.elim
  · show x ∉ M.nodeRegion (n + 1) (T.child k false)
    obtain ⟨p, hp, rfl⟩ := hx
    intro hb
    rw [M.nodeRegion_child] at hb
    obtain ⟨p', hp', he⟩ := hb
    obtain rfl := M.eq_of_nodeCollar_eq (T.Icc_child_subset k false hp'.2)
      ⟨(T.fst_lt_l n k).le.trans hp.2.1.le, hp.2.2.le.trans (T.r_lt_snd n k).le⟩ he
    exact hp.2.1.not_ge hp'.2.2

/-- The central gap is the core off the collar. -/
theorem gap_none : M.design.gap none = M.center \ M.chart '' (univ ×ˢ Icc T.a T.b) := by
  have h0 : ∀ v, M.design.coreOnly 0 v = M.center \ M.chart '' (univ ×ˢ Icc T.a T.b) := fun v => by
    show M.center \ M.nodeCollar 0 v '' _ = _
    rw [M.image_band, show range (M.place 0 v) = univ from
      eq_univ_of_forall fun q => ⟨q, M.place_zero v q⟩]
    rfl
  refine subset_antisymm ?_ fun x hx => ⟨0, PUnit.unit, rfl, (h0 PUnit.unit).ge hx⟩
  rintro x ⟨m, v, -, hx⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rwa [h0] at hx
  · rw [M.coreOnly_design m v hm] at hx
    exact hx.elim

/-- The slice on a side of the gap of a torus lies over the torus at that end of the gap. -/
theorem slice_some_subset (b : Bool) (n : ℕ) (k : T.S n) :
    M.design.slice b (some ⟨n, k⟩) ⊆ M.nodeCollar n (T.par n k) ''
      (range (T.pat n k) ×ˢ {bif b then T.l n k else T.r n k}) := by
  intro x hx
  have key : ∀ m v, T.head b m v = some ⟨n, k⟩ → x ∈ M.design.region m v →
      ∃ p ∈ range (T.pat n k) ×ˢ univ, M.nodeCollar n (T.par n k) p = x ∧
        p.2 ∈ Icc (T.iv n (T.par n k)).1 (T.iv n (T.par n k)).2 ∧
        p.2 ∈ Icc (T.iv m v).1 (T.iv m v).2 := by
    intro m v hv hxv
    have hxk : x ∈ M.nodeRegion (n + 1) (T.child k (!b)) :=
      M.design.region_subset_of_head b hv hxv
    rw [M.nodeRegion_child] at hxk
    obtain ⟨p, hp, rfl⟩ := hxk
    refine ⟨p, ⟨hp.1, mem_univ _⟩, rfl, T.Icc_child_subset k (!b) hp.2, ?_⟩
    cases m with
    | zero => exact absurd (T.lt_of_head_eq_some b hv) (Nat.not_lt_zero n)
    | succ m =>
      obtain ⟨⟨y, t⟩, hy, he⟩ := hxv
      obtain ⟨-, ht⟩ := Prod.mk.inj (M.injOn_chart (mem_box hy.2)
        (mem_box (T.Icc_child_subset k (!b) hp.2)) he)
      exact ht ▸ hy.2
  rcases hx with ⟨m, v, hv, q, hq, rfl⟩ | hx
  · have hmem : q ∈ univ ×ˢ Icc (T.iv m v).1 (T.iv m v).2 :=
      ⟨mem_univ _, by rw [(hq.2 : q.2 = _)]; exact T.edge_mem b m v⟩
    obtain ⟨p, hp, he, hpb, -⟩ :=
      key m v hv (M.design.band_subset_region m v (mem_image_of_mem _ hmem))
    obtain ⟨-, ht⟩ := Prod.mk.inj (M.injOn_chart (mem_box hpb) (mem_box hmem.2) he)
    exact ⟨p, ⟨hp.1, ht.trans ((hq.2 : q.2 = _).trans (T.edge_of_head hv))⟩, he⟩
  · obtain ⟨N, v, -, hv, hb⟩ := hx 0
    obtain ⟨p, hp, he, hpb, -⟩ := key N v hv (M.design.body_subset_region N v hb)
    refine ⟨p, ⟨hp.1, eq_of_forall_dist_le fun δ hδ => ?_⟩, he⟩
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (M.small_iv δ hδ)
    obtain ⟨m, w, hm, hw, hb'⟩ := hx N₀
    obtain ⟨p', -, he', hpb', ht⟩ := key m w hw (M.design.body_subset_region m w hb')
    obtain rfl := M.eq_of_nodeCollar_eq hpb' hpb (he'.trans he.symm)
    have hd := hN₀ m hm w
    rw [Real.dist_eq, abs_le, ← T.edge_of_head hw]
    cases b <;> simp only [DesignTree.edge, cond_false, cond_true] <;>
      constructor <;> linarith [ht.1, ht.2]

/-- The open gap of a torus, with its part of the closed set of the design, is the torus times
the closed gap. -/
theorem gap_union_frontierSet (n : ℕ) (k : T.S n) :
    M.design.gap (some ⟨n, k⟩) ∪ M.design.frontierSet (some ⟨n, k⟩) =
      M.nodeCollar n (T.par n k) '' (range (T.pat n k) ×ˢ Icc (T.l n k) (T.r n k)) := by
  have h₂ := (T.l_lt_r n k).le
  have hsub : range (T.pat n k) ×ˢ Icc (T.l n k) (T.r n k) ⊆
      univ ×ˢ Icc (T.iv n (T.par n k)).1 (T.iv n (T.par n k)).2 :=
    prod_mono (subset_univ _) (Icc_subset_Icc (T.fst_lt_l n k).le (T.r_lt_snd n k).le)
  refine subset_antisymm (union_subset ?_ (union_subset (union_subset ?_ ?_) ?_)) ?_
  · rw [M.gap_some]
    exact image_mono (prod_mono (image_subset_range _ _) Ioo_subset_Icc_self)
  · exact image_mono (prod_mono (image_subset_range _ _) subset_rfl)
  · exact (M.slice_some_subset true n k).trans
      (image_mono (prod_mono subset_rfl (singleton_subset_iff.2 (left_mem_Icc.2 h₂))))
  · exact (M.slice_some_subset false n k).trans
      (image_mono (prod_mono subset_rfl (singleton_subset_iff.2 (right_mem_Icc.2 h₂))))
  · refine Subset.trans ?_ (M.design.closure_gap_subset _)
    rw [M.gap_some]
    have hcl : closure ((T.pat n k '' T.boundaryᶜ) ×ˢ Ioo (T.l n k) (T.r n k)) =
        range (T.pat n k) ×ˢ Icc (T.l n k) (T.r n k) := by
      rw [closure_prod_eq, closure_Ioo (T.l_lt_r n k).ne,
        ((T.continuous_pat n k).isClosedEmbedding (T.injective_pat n k)).closure_image_eq,
        T.dense_compl.closure_eq, image_univ]
    rw [← hcl] at hsub ⊢
    exact ((M.design.continuousOn_collar n _).mono hsub).image_closure

/-- The central gap, with its part of the closed set of the design, is the core. -/
theorem central_union_frontierSet :
    M.design.gap none ∪ M.design.frontierSet none = M.center := by
  refine subset_antisymm (union_subset ?_ fun x hx => ?_) fun x hx =>
    M.design.mem_gapCores_or_slice_of_mem_core (i := none) (n := 0) (v := PUnit.unit) rfl hx
  · rw [M.gap_none]
    exact sdiff_subset
  refine M.bottom_subset ?_
  have key : ∀ m v, 1 ≤ m → x ∈ M.design.region m v →
      ∃ y, ∃ t ∈ Icc (T.iv m v).1 (T.iv m v).2, M.chart (y, t) = x := by
    intro m v hm hxv
    cases m with
    | zero => exact absurd hm (Nat.not_succ_le_zero 0)
    | succ m =>
      obtain ⟨⟨y, t⟩, ht, he⟩ := hxv
      exact ⟨y, t, ht.2, he⟩
  rcases hx with ⟨m, v, hv, q, hq, rfl⟩ | hx
  · refine ⟨(M.place m v q.1, q.2), ⟨mem_univ _, ?_⟩, rfl⟩
    exact (hq.2 : q.2 = _).trans (T.fst_iv_of_head hv)
  · obtain ⟨m, w, hm, hw, hb⟩ := hx 1
    obtain ⟨y, t, ht, rfl⟩ := key m w hm (M.design.body_subset_region m w hb)
    refine ⟨(y, t), ⟨mem_univ _, eq_of_forall_dist_le fun δ hδ => ?_⟩, rfl⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (M.small_iv δ hδ)
    obtain ⟨m', w', hm', hw', hb'⟩ := hx (max N 1)
    obtain ⟨y', t', ht', he⟩ :=
      key m' w' ((le_max_right N 1).trans hm') (M.design.body_subset_region m' w' hb')
    obtain ⟨-, rfl⟩ := Prod.mk.inj (M.injOn_chart (mem_box ht') (mem_box ht) he)
    have hd := hN m' ((le_max_left N 1).trans hm') w'
    rw [Real.dist_eq, abs_le, ← T.fst_iv_of_head hw']
    constructor <;> linarith [ht'.1, ht'.2]

end HandleModel

end TopologicalFour.Skyscraper.DesignTree
