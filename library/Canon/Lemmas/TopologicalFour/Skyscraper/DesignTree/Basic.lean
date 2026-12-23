/-
A design over a tree in a space, and the partition which it gives.
-/
import Canon.Lemmas.TopologicalFour.Skyscraper.DesignTree.Tree
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Designs over a tree

In a design over a tree each node carries a collar, the model times the interval of the node, a
compact core at the lower end of the collar and a compact region made of the core, the collar and
the regions of the children above the gaps.  The region of a child below a gap lies over its torus in
the collar of its node and in the core of the child above it, and nowhere further.  The patterns of the collars, with the points that
lie in regions of every stage, form a closed set; the rest falls apart into the gaps.

* `TopologicalFour.Skyscraper.DesignTree.Design`: designs.
* `TopologicalFour.Skyscraper.DesignTree.Design.mem_designSet_or_gap`: the covering.
* `TopologicalFour.Skyscraper.DesignTree.Design.gap_inj`: the gaps are disjoint.
-/

open Set Function Metric

namespace TopologicalFour.Skyscraper.DesignTree

universe u v w

variable {V : Type v} [TopologicalSpace V]

/-- A design over the tree `T` in the space `X`. -/
structure Design (T : DesignTree.{u} V) (X : Type w) [MetricSpace X] where
  /-- The collar of a node. -/
  collar : ∀ n, T.Node n → V × ℝ → X
  /-- The core of a node. -/
  core : ∀ n, T.Node n → Set X
  /-- The region of a node. -/
  region : ∀ n, T.Node n → Set X
  /-- A collar is continuous on the model times the interval of its node. -/
  continuousOn_collar : ∀ n v, ContinuousOn (collar n v) (univ ×ˢ Icc (T.iv n v).1 (T.iv n v).2)
  /-- A collar is injective on the model times the interval of its node. -/
  injOn_collar : ∀ n v, InjOn (collar n v) (univ ×ˢ Icc (T.iv n v).1 (T.iv n v).2)
  /-- Cores are compact. -/
  isCompact_core : ∀ n v, IsCompact (core n v)
  /-- Regions are compact. -/
  isCompact_region : ∀ n v, IsCompact (region n v)
  /-- The region of the root is everything. -/
  region_zero : ∀ v, region 0 v = univ
  /-- A region consists of core, collar and the regions of the children above the gaps. -/
  region_eq : ∀ n v, region n v = core n v ∪
    collar n v '' (univ ×ˢ Icc (T.iv n v).1 (T.iv n v).2) ∪
      ⋃ k ∈ {k | T.par n k = v}, region (n + 1) (T.child k true)
  /-- Regions decrease along the tree. -/
  region_child_subset : ∀ n k b, region (n + 1) (T.child k b) ⊆ region n (T.par n k)
  /-- The region of a child contains its part of the collar of its node. -/
  attach : ∀ n k b, collar n (T.par n k) ''
    (range (T.pat n k) ×ˢ Icc (T.iv (n + 1) (T.child k b)).1 (T.iv (n + 1) (T.child k b)).2) ⊆
      region (n + 1) (T.child k b)
  /-- The lower end of that part lies in the core of the child. -/
  attach_core : ∀ n k b, collar n (T.par n k) ''
    (range (T.pat n k) ×ˢ {(T.iv (n + 1) (T.child k b)).1}) ⊆ core (n + 1) (T.child k b)
  /-- On the boundary the collar of a child is that of its node. -/
  collar_child : ∀ n k b, ∀ q ∈ T.boundary,
    ∀ t ∈ Icc (T.iv (n + 1) (T.child k b)).1 (T.iv (n + 1) (T.child k b)).2,
      collar (n + 1) (T.child k b) (q, t) = collar n (T.par n k) (T.pat n k q, t)
  /-- Core and collar meet at the lower end of the collar only. -/
  core_inter_collar : ∀ n v, core n v ∩ collar n v '' (univ ×ˢ Icc (T.iv n v).1 (T.iv n v).2) ⊆
    collar n v '' (univ ×ˢ {(T.iv n v).1})
  /-- The region of a child above a gap meets the collar of its node over its torus above it. -/
  top_inter_collar : ∀ n k, region (n + 1) (T.child k true) ∩
      collar n (T.par n k) '' (univ ×ˢ Icc (T.iv n (T.par n k)).1 (T.iv n (T.par n k)).2) ⊆
    collar n (T.par n k) '' (range (T.pat n k) ×ˢ Icc (T.r n k) (T.iv n (T.par n k)).2)
  /-- The region of a child below a gap meets the collar of its node over its torus, and over the
  boundary of the torus below the lower end of the gap only. -/
  bottom_inter_collar : ∀ n k, region (n + 1) (T.child k false) ∩
      collar n (T.par n k) '' (univ ×ˢ Icc (T.iv n (T.par n k)).1 (T.iv n (T.par n k)).2) ⊆
    collar n (T.par n k) ''
      ((T.pat n k '' T.boundaryᶜ) ×ˢ Icc (T.iv n (T.par n k)).1 (T.iv n (T.par n k)).2 ∪
        (T.pat n k '' T.boundary) ×ˢ Icc (T.iv n (T.par n k)).1 (T.l n k))
  /-- The region of a child above a gap misses the core of its node. -/
  top_inter_core : ∀ n k, Disjoint (region (n + 1) (T.child k true)) (core n (T.par n k))
  /-- The region of a child below a gap meets the core of its node at the end of the collar. -/
  bottom_inter_core : ∀ n k, region (n + 1) (T.child k false) ∩ core n (T.par n k) ⊆
    collar n (T.par n k) '' (range (T.pat n k) ×ˢ {(T.iv n (T.par n k)).1})
  /-- Different tori of one node give disjoint regions. -/
  disjoint_region : ∀ n k k' b b', T.par n k = T.par n k' → k ≠ k' →
    Disjoint (region (n + 1) (T.child k b)) (region (n + 1) (T.child k' b'))
  /-- The two children at a gap meet only in the core of the upper one, off its collar. -/
  bottom_inter_top : ∀ n k,
    region (n + 1) (T.child k false) ∩ region (n + 1) (T.child k true) ⊆
      core (n + 1) (T.child k true) \ collar (n + 1) (T.child k true) ''
        (univ ×ˢ Icc (T.iv (n + 1) (T.child k true)).1 (T.iv (n + 1) (T.child k true)).2)
  /-- The frontier of the region of a child consists of the lower end and the side of its part of
  the collar of its node, the upper end of its collar, and what lies beyond that end. -/
  frontier_region : ∀ n k b, frontier (region (n + 1) (T.child k b)) ⊆
    collar n (T.par n k) '' (range (T.pat n k) ×ˢ {(T.iv (n + 1) (T.child k b)).1} ∪
        (T.pat n k '' T.boundary) ×ˢ
          Icc (T.iv (n + 1) (T.child k b)).1 (T.iv (n + 1) (T.child k b)).2) ∪
      (collar (n + 1) (T.child k b) '' (univ ×ˢ {(T.iv (n + 1) (T.child k b)).2}) ∪
        ⋃ j ∈ {j | T.par (n + 1) j = T.child k b}, region (n + 2) (T.child j true) \
          collar (n + 1) (T.child k b) ''
            (univ ×ˢ Icc (T.iv (n + 1) (T.child k b)).1 (T.iv (n + 1) (T.child k b)).2))
  /-- Deep regions are small. -/
  small : ∀ δ > 0, ∃ N, ∀ n, N ≤ n → ∀ v, diam (region n v) ≤ δ

namespace Design

variable {T : DesignTree.{u} V} {X : Type w} [MetricSpace X] (D : T.Design X)

/-- The collar of a node as a set. -/
def band (n : ℕ) (v : T.Node n) : Set X :=
  D.collar n v '' (univ ×ˢ Icc (T.iv n v).1 (T.iv n v).2)

/-- The core of a node off its collar. -/
def coreOnly (n : ℕ) (v : T.Node n) : Set X :=
  D.core n v \ D.band n v

/-- The collar and the regions of the children of a node. -/
def body (n : ℕ) (v : T.Node n) : Set X :=
  D.band n v ∪ ⋃ k ∈ {k | T.par n k = v}, ⋃ b, D.region (n + 1) (T.child k b)

theorem band_subset_region (n : ℕ) (v : T.Node n) : D.band n v ⊆ D.region n v := by
  intro x hx
  rw [D.region_eq]
  exact Or.inl (Or.inr hx)

theorem core_subset_region (n : ℕ) (v : T.Node n) : D.core n v ⊆ D.region n v := by
  intro x hx
  rw [D.region_eq]
  exact Or.inl (Or.inl hx)

theorem body_subset_region (n : ℕ) (v : T.Node n) : D.body n v ⊆ D.region n v :=
  union_subset (D.band_subset_region n v)
    (iUnion₂_subset fun k hk => iUnion_subset fun b => hk ▸ D.region_child_subset n k b)

theorem exists_mem_region_le : ∀ {n : ℕ} {v : T.Node n} {x : X}, x ∈ D.region n v →
    ∀ {m : ℕ}, m ≤ n → ∃ w, x ∈ D.region m w
  | 0, v, x, hx, m, hm => by
    obtain rfl : m = 0 := Nat.le_zero.1 hm
    exact ⟨v, hx⟩
  | n + 1, (k, b), x, hx, m, hm => by
    rcases Nat.lt_or_eq_of_le hm with h | rfl
    · exact exists_mem_region_le (D.region_child_subset n k b hx) (Nat.lt_succ_iff.1 h)
    · exact ⟨_, hx⟩

/-- The core off the collar misses the regions of the children. -/
theorem notMem_region_child {n : ℕ} {v : T.Node n} {x : X} (hx : x ∈ D.coreOnly n v) {k : T.S n}
    (hk : T.par n k = v) (b : Bool) : x ∉ D.region (n + 1) (T.child k b) := by
  subst hk
  intro hxw
  cases b
  · obtain ⟨p, hp, rfl⟩ := D.bottom_inter_core n k ⟨hxw, hx.1⟩
    refine hx.2 (mem_image_of_mem _ ⟨mem_univ _, ?_⟩)
    rw [(hp.2 : p.2 = _)]
    exact left_mem_Icc.2 (T.fst_lt_snd _ _).le
  · exact (D.top_inter_core n k).notMem_of_mem_left hxw hx.1

/-- The node of stage `n` to which a point descends, keeping below a gap when it can. -/
def Reach (x : X) : ∀ n, T.Node n → Prop
  | 0, _ => True
  | n + 1, (k, b) => Reach x n (T.par n k) ∧ x ∈ D.region (n + 1) (T.child k b) ∧
      (b = true → x ∉ D.region (n + 1) (T.child k false))

theorem mem_region_of_reach {x : X} : ∀ {n : ℕ} {v : T.Node n}, D.Reach x n v → x ∈ D.region n v
  | 0, v, _ => by rw [D.region_zero]; exact mem_univ x
  | n + 1, (k, b), h => h.2.1

theorem reach_of_notMem_coreOnly {x : X} : ∀ {n : ℕ} {v : T.Node n}, x ∈ D.region n v →
    x ∉ D.coreOnly n v → D.Reach x n v
  | 0, _, _, _ => trivial
  | n + 1, (k, b), hx, hc => by
    refine ⟨reach_of_notMem_coreOnly (D.region_child_subset n k b hx) fun h =>
      D.notMem_region_child h rfl b hx, hx, fun hb h => ?_⟩
    subst hb
    exact hc (D.bottom_inter_top n k ⟨h, hx⟩)

/-- The parent of a node whose region has a point is reached by the point. -/
theorem reach_par {x : X} {n : ℕ} {k : T.S n} {b : Bool}
    (hx : x ∈ D.region (n + 1) (T.child k b)) : D.Reach x n (T.par n k) :=
  D.reach_of_notMem_coreOnly (D.region_child_subset n k b hx) fun h =>
    D.notMem_region_child h rfl b hx

theorem reach_of_mem_body {x : X} {n : ℕ} {v : T.Node n} (hx : x ∈ D.body n v) :
    D.Reach x n v := by
  refine D.reach_of_notMem_coreOnly (D.body_subset_region n v hx) fun hc => ?_
  rcases hx with hb | hk
  · exact hc.2 hb
  · obtain ⟨k, hk, hx⟩ := mem_iUnion₂.1 hk
    obtain ⟨b, hb⟩ := mem_iUnion.1 hx
    exact D.notMem_region_child hc hk b hb

theorem reach_unique {x : X} :
    ∀ {n : ℕ} {v v' : T.Node n}, D.Reach x n v → D.Reach x n v' → v = v'
  | 0, v, v', _, _ => rfl
  | n + 1, (k, b), (k', b'), h, h' => by
    have hp := reach_unique h.1 h'.1
    obtain rfl : k = k' := by
      by_contra hne
      exact (D.disjoint_region n k k' b b' hp hne).notMem_of_mem_left h.2.1 h'.2.1
    cases b <;> cases b'
    · rfl
    · exact absurd h.2.1 (h'.2.2 rfl)
    · exact absurd h'.2.1 (h.2.2 rfl)
    · rfl

/-- A node at which the descent of a point stops. -/
def Stops (x : X) (n : ℕ) (v : T.Node n) : Prop :=
  D.Reach x n v ∧ ∀ k b, T.par n k = v → x ∉ D.region (n + 1) (T.child k b)

/-- A point lies in no region of a later stage than its stop. -/
theorem Stops.notMem {D : T.Design X} {x : X} {n : ℕ} {v : T.Node n} (h : D.Stops x n v) {m : ℕ}
    (hm : n < m) (w : T.Node m) : x ∉ D.region m w := by
  intro hx
  obtain ⟨⟨k, b⟩, hw⟩ := D.exists_mem_region_le hx (Nat.succ_le_of_lt hm)
  exact h.2 k b (D.reach_unique (D.reach_par hw) h.1) hw

theorem Stops.unique {D : T.Design X} {x : X} {n m : ℕ} {v : T.Node n} {w : T.Node m}
    (h : D.Stops x n v) (h' : D.Stops x m w) :
    (⟨n, v⟩ : Σ i, T.Node i) = ⟨m, w⟩ := by
  rcases lt_trichotomy n m with hlt | rfl | hgt
  · exact absurd (D.mem_region_of_reach h'.1) (h.notMem hlt w)
  · rw [D.reach_unique h.1 h'.1]
  · exact absurd (D.mem_region_of_reach h.1) (h'.notMem hgt v)

/-- The points in regions of every stage. -/
def ends : Set X :=
  {x | ∀ n, ∃ v, x ∈ D.region n v}

theorem mem_ends_or_stops (x : X) : x ∈ D.ends ∨ ∃ n v, D.Stops x n v := by
  by_cases hx : x ∈ D.ends
  · exact Or.inl hx
  refine Or.inr ?_
  have hex : ∃ n, ∀ v, x ∉ D.region n v := by simpa [ends] using hx
  classical
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h => by
      have h0 := Nat.find_spec hex
      rw [h] at h0
      have v : T.Node 0 := PUnit.unit
      exact h0 v (D.region_zero v ▸ mem_univ x)
  have hno : ∀ v, x ∉ D.region (n + 1) v := hn ▸ Nat.find_spec hex
  obtain ⟨v, hv⟩ : ∃ v, x ∈ D.region n v := by
    simpa using Nat.find_min hex (show n < Nat.find hex by omega)
  suffices ∃ w, D.Reach x n w by
    obtain ⟨w, hw⟩ := this
    exact ⟨n, w, hw, fun k b _ => hno _⟩
  cases n with
  | zero => exact ⟨v, trivial⟩
  | succ j =>
    obtain ⟨k, b⟩ := v
    by_cases hb : x ∈ D.region (j + 1) (T.child k false)
    · exact ⟨T.child k false, D.reach_par hv, hb, fun h => absurd h (by simp)⟩
    · cases b
      · exact absurd hv hb
      · exact ⟨T.child k true, D.reach_par hv, hv, fun _ => hb⟩

/-- The patterns of the collars. -/
def patternSet : Set X :=
  ⋃ n, ⋃ v, D.collar n v '' (T.nodePattern n v ×ˢ Icc (T.iv n v).1 (T.iv n v).2)

/-- The closed set of a design. -/
def designSet : Set X :=
  D.patternSet ∪ D.ends

/-- The cores off the collars along the lower side of the gap `i`. -/
def gapCores (i : Option (Σ n, T.S n)) : Set X :=
  {x | ∃ n v, T.head false n v = i ∧ x ∈ D.coreOnly n v}

/-- The gaps: the central one, and one for each torus. -/
def gap : Option (Σ n, T.S n) → Set X
  | none => D.gapCores none
  | some ⟨n, k⟩ => (D.collar n (T.par n k) '' ((T.pat n k '' T.boundaryᶜ) ×ˢ
      Ioo (T.l n k) (T.r n k)) ∪ D.gapCores (some ⟨n, k⟩)) \ D.region (n + 1) (T.child k false)

theorem region_subset_of_head (b : Bool) : ∀ {n : ℕ} {v : T.Node n} {m : ℕ} {k : T.S m},
    T.head b n v = some ⟨m, k⟩ → D.region n v ⊆ D.region (m + 1) (T.child k (!b))
  | 0, _, _, _, h => (Option.some_ne_none _ h.symm).elim
  | n + 1, (k', c), m, k, h => by
    rw [DesignTree.head] at h
    split_ifs at h with hc
    · exact (D.region_child_subset n k' c).trans (region_subset_of_head b h)
    · cases h
      rw [Bool.eq_not.2 hc]

/-- A point of a collar in the region of a child lies over the torus, and over the boundary of
the torus only in the interval of the child. -/
theorem mem_range_of_mem_region_child {n : ℕ} {k : T.S n} {b : Bool} {p : V × ℝ}
    (hp : p.2 ∈ Icc (T.iv n (T.par n k)).1 (T.iv n (T.par n k)).2)
    (hx : D.collar n (T.par n k) p ∈ D.region (n + 1) (T.child k b)) :
    p.1 ∈ range (T.pat n k) ∧ (p.1 ∈ T.pat n k '' T.boundary →
      p.2 ∈ Icc (T.iv (n + 1) (T.child k b)).1 (T.iv (n + 1) (T.child k b)).2) := by
  have hbox : p ∈ univ ×ˢ Icc (T.iv n (T.par n k)).1 (T.iv n (T.par n k)).2 := ⟨mem_univ _, hp⟩
  have h₁ := (T.fst_lt_l n k).le
  have h₂ := (T.l_lt_r n k).le
  have h₃ := (T.r_lt_snd n k).le
  cases b
  · obtain ⟨p', hp', he⟩ := D.bottom_inter_collar n k ⟨hx, mem_image_of_mem _ hbox⟩
    have := D.injOn_collar n _ (show p' ∈ univ ×ˢ _ from ⟨mem_univ _, by
      rcases hp' with h | h
      · exact h.2
      · exact ⟨h.2.1, h.2.2.trans (h₂.trans h₃)⟩⟩) hbox he
    subst this
    rcases hp' with h | h
    · refine ⟨image_subset_range _ _ h.1, fun ⟨q, hq, hqe⟩ => ?_⟩
      obtain ⟨q', hq', hqe'⟩ := h.1
      exact absurd (T.injective_pat n k (hqe'.trans hqe.symm) ▸ hq) hq'
    · exact ⟨image_subset_range _ _ h.1, fun _ => h.2⟩
  · obtain ⟨p', hp', he⟩ := D.top_inter_collar n k ⟨hx, mem_image_of_mem _ hbox⟩
    have := D.injOn_collar n _ (show p' ∈ univ ×ˢ _ from
      ⟨mem_univ _, Icc_subset_Icc (h₁.trans h₂) le_rfl hp'.2⟩) hbox he
    subst this
    exact ⟨hp'.1, fun _ => hp'.2⟩

/-- A point of a pattern is a point of a pattern at the node at which it stops. -/
theorem exists_stops_pattern {n : ℕ} {v : T.Node n} {p : V × ℝ}
    (hp : p ∈ T.nodePattern n v ×ˢ Icc (T.iv n v).1 (T.iv n v).2) :
    D.Stops (D.collar n v p) n v ∨ ∃ k b q, T.par n k = v ∧ q ∈ T.boundary ∧
      T.pat n k q = p.1 ∧
      p.2 ∈ Icc (T.iv (n + 1) (T.child k b)).1 (T.iv (n + 1) (T.child k b)).2 ∧
      D.collar (n + 1) (T.child k b) (q, p.2) = D.collar n v p ∧
      D.Stops (D.collar n v p) (n + 1) (T.child k b) := by
  by_cases h : ∀ k b, T.par n k = v → D.collar n v p ∉ D.region (n + 1) (T.child k b)
  · exact Or.inl ⟨D.reach_of_mem_body (Or.inl (mem_image_of_mem _ ⟨mem_univ _, hp.2⟩)), h⟩
  push Not at h
  obtain ⟨k, b, rfl, hx⟩ := h
  obtain ⟨⟨q, hq⟩, hJ⟩ := D.mem_range_of_mem_region_child hp.2 hx
  have hqB : q ∈ T.boundary := T.mem_boundary_of_pat_mem_nodePattern (hq ▸ hp.1)
  have ht := hJ ⟨q, hqB, hq⟩
  have heq : D.collar (n + 1) (T.child k b) (q, p.2) = D.collar n (T.par n k) p := by
    rw [D.collar_child n k b q hqB _ ht, hq]
  refine Or.inr ⟨k, b, q, rfl, hqB, hq, ht, heq, ?_, fun j c hj hmem => ?_⟩
  · exact D.reach_of_mem_body (Or.inl (heq ▸ mem_image_of_mem _ ⟨mem_univ _, ht⟩))
  · obtain ⟨⟨q', hq'⟩, -⟩ := D.mem_range_of_mem_region_child (k := j) (b := c) (p := (q, p.2))
      (by rw [hj]; exact ht) (by rw [hj, heq]; exact hmem)
    exact T.pat_notMem _ j q' (hq' ▸ hqB)

/-- The band points over a torus between the ends of its gap, outside the lower child, stop at
the node of the torus. -/
theorem stops_of_mem_mid {n : ℕ} {k : T.S n} {p : V × ℝ}
    (hp : p ∈ (T.pat n k '' T.boundaryᶜ) ×ˢ Ioo (T.l n k) (T.r n k))
    (hx : D.collar n (T.par n k) p ∉ D.region (n + 1) (T.child k false)) :
    D.Stops (D.collar n (T.par n k) p) n (T.par n k) ∧
      D.collar n (T.par n k) p ∈ D.band n (T.par n k) := by
  obtain ⟨⟨q, hq, hqp⟩, ht⟩ := hp
  have hbox : p ∈ univ ×ˢ Icc (T.iv n (T.par n k)).1 (T.iv n (T.par n k)).2 :=
    ⟨mem_univ _, ((T.fst_lt_l n k).trans ht.1).le, (ht.2.trans (T.r_lt_snd n k)).le⟩
  have hband : D.collar n (T.par n k) p ∈ D.band n (T.par n k) := mem_image_of_mem _ hbox
  refine ⟨⟨D.reach_of_mem_body (Or.inl hband), fun j b hj hmem => ?_⟩, hband⟩
  by_cases hjk : j = k
  · subst hjk
    cases b
    · exact hx hmem
    · obtain ⟨p', hp', he⟩ := D.top_inter_collar n j ⟨hmem, hband⟩
      have := D.injOn_collar n (T.par n j)
        ⟨mem_univ _, Icc_subset_Icc ((T.fst_lt_l n j).trans (T.l_lt_r n j)).le le_rfl hp'.2⟩
        hbox he
      subst this
      exact absurd hp'.2.1 ht.2.not_ge
  · obtain ⟨hr, -⟩ := D.mem_range_of_mem_region_child (k := j) (b := b) (p := p)
      (by rw [hj]; exact hbox.2) (by rw [hj]; exact hmem)
    exact (T.disjoint_pat n j k hjk hj).notMem_of_mem_left hr ⟨q, hqp⟩

/-- The cores along the lower side of a gap, outside the lower child, stop at their node. -/
theorem stops_of_mem_coreOnly {n : ℕ} {v : T.Node n} {x : X} (hx : x ∈ D.coreOnly n v)
    (hout : ∀ m k, T.head false n v = some ⟨m, k⟩ → x ∉ D.region (m + 1) (T.child k false)) :
    D.Stops x n v := by
  refine ⟨?_, fun k b hk => D.notMem_region_child hx hk b⟩
  cases n with
  | zero => trivial
  | succ n =>
    obtain ⟨k, b⟩ := v
    have hmem := D.core_subset_region _ _ hx.1
    refine ⟨D.reach_par hmem, hmem, fun hb => ?_⟩
    subst hb
    exact hout n k (T.head_child_not false k)

/-- A point of a gap stops either in a collar or in a core. -/
theorem stops_of_mem_gap {x : X} : ∀ {i : Option (Σ n, T.S n)}, x ∈ D.gap i →
    (∃ n k, i = some ⟨n, k⟩ ∧ D.Stops x n (T.par n k) ∧ x ∈ D.band n (T.par n k) ∧
      x ∈ D.collar n (T.par n k) '' ((T.pat n k '' T.boundaryᶜ) ×ˢ Ioo (T.l n k) (T.r n k))) ∨
    ∃ n v, T.head false n v = i ∧ x ∈ D.coreOnly n v ∧ D.Stops x n v
  | none, ⟨n, v, hv, hx⟩ => Or.inr ⟨n, v, hv, hx,
      D.stops_of_mem_coreOnly hx fun m k h => by rw [hv] at h; cases h⟩
  | some ⟨m, k⟩, hxi => by
    obtain ⟨hx | ⟨n, v, hv, hx⟩, hout⟩ := hxi
    · obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨hs, hb⟩ := D.stops_of_mem_mid hp hout
      exact Or.inl ⟨m, k, rfl, hs, hb, mem_image_of_mem _ hp⟩
    · refine Or.inr ⟨n, v, hv, hx, D.stops_of_mem_coreOnly hx fun m' k' h => ?_⟩
      rw [hv] at h
      cases h
      exact hout

theorem gap_inj {x : X} {i j : Option (Σ n, T.S n)} (hi : x ∈ D.gap i) (hj : x ∈ D.gap j) :
    i = j := by
  rcases D.stops_of_mem_gap hi with ⟨n, k, rfl, hs, hb, hm⟩ | ⟨n, v, hv, hc, hs⟩ <;>
    rcases D.stops_of_mem_gap hj with ⟨n', k', rfl, hs', hb', hm'⟩ | ⟨n', v', hv', hc', hs'⟩
  · obtain ⟨hn, he⟩ := Sigma.mk.inj_iff.1 (hs.unique hs')
    subst hn
    have hpar : T.par n k = T.par n k' := eq_of_heq he
    obtain ⟨p, hp, hpx⟩ := hm
    obtain ⟨p', hp', hpx'⟩ := hm'
    rw [← hpar] at hpx'
    have hbox : ∀ {j : T.S n} {p : V × ℝ}, T.par n j = T.par n k →
        p.2 ∈ Ioo (T.l n j) (T.r n j) →
        p ∈ univ ×ˢ Icc (T.iv n (T.par n k)).1 (T.iv n (T.par n k)).2 := fun hjk hp =>
      ⟨mem_univ _, hjk ▸ ((T.fst_lt_l n _).trans hp.1).le,
        hjk ▸ (hp.2.trans (T.r_lt_snd n _)).le⟩
    have := D.injOn_collar n _ (hbox rfl hp.2) (hbox hpar.symm hp'.2) (hpx.trans hpx'.symm)
    subst this
    by_contra hne
    have hne' : k ≠ k' := fun h => hne (by rw [h])
    exact (T.disjoint_pat n k k' hne' hpar).notMem_of_mem_left
      (image_subset_range _ _ hp.1) (image_subset_range _ _ hp'.1)
  · obtain ⟨hn, he⟩ := Sigma.mk.inj_iff.1 (hs.unique hs')
    subst hn
    obtain rfl := eq_of_heq he
    exact absurd hb hc'.2
  · obtain ⟨hn, he⟩ := Sigma.mk.inj_iff.1 (hs'.unique hs)
    subst hn
    obtain rfl := eq_of_heq he
    exact absurd hb' hc.2
  · obtain ⟨hn, he⟩ := Sigma.mk.inj_iff.1 (hs.unique hs')
    subst hn
    obtain rfl := eq_of_heq he
    exact hv.symm.trans hv'

/-- A reached node lies outside the lower child of the gap on its lower side. -/
theorem notMem_of_reach {x : X} : ∀ {n : ℕ} {v : T.Node n}, D.Reach x n v → ∀ {m : ℕ} {k : T.S m},
    T.head false n v = some ⟨m, k⟩ → x ∉ D.region (m + 1) (T.child k false)
  | 0, _, _, _, _, h => (Option.some_ne_none _ h.symm).elim
  | n + 1, (k', c), hr, m, k, h => by
    rw [DesignTree.head] at h
    split_ifs at h with hc
    · exact notMem_of_reach hr.1 h
    · cases h
      exact hr.2.2 (Bool.eq_true_of_not_eq_false hc)

/-- A point of a pattern lies in no gap. -/
theorem notMem_gap_of_mem_designSet {x : X} (hx : x ∈ D.designSet) (i : Option (Σ n, T.S n)) :
    x ∉ D.gap i := by
  intro hi
  have hstop : ∃ n v, D.Stops x n v := by
    rcases D.stops_of_mem_gap hi with ⟨n, k, -, hs, -⟩ | ⟨n, v, -, -, hs⟩ <;> exact ⟨_, _, hs⟩
  obtain ⟨n, v, hs⟩ := hstop
  rcases hx with hpat | hend
  · simp only [patternSet, mem_iUnion] at hpat
    obtain ⟨m, w, p, hp, rfl⟩ := hpat
    obtain ⟨m', w', p', hp', he, hs'⟩ : ∃ m' w' p',
        p' ∈ T.nodePattern m' w' ×ˢ Icc (T.iv m' w').1 (T.iv m' w').2 ∧
          D.collar m' w' p' = D.collar m w p ∧ D.Stops (D.collar m w p) m' w' := by
      rcases D.exists_stops_pattern hp with h | ⟨k, b, q, -, hq, -, ht, he, h⟩
      · exact ⟨m, w, p, hp, rfl, h⟩
      · exact ⟨m + 1, T.child k b, (q, p.2),
          ⟨T.boundary_subset_nodePattern _ _ hq, ht⟩, he, h⟩
    have hband : D.collar m w p ∈ D.band m' w' := ⟨p', ⟨mem_univ _, hp'.2⟩, he⟩
    rcases D.stops_of_mem_gap hi with ⟨n', k, -, hs'', hb', hm⟩ | ⟨n', v', -, hc', hs''⟩
    · obtain ⟨hn, hw⟩ := Sigma.mk.inj_iff.1 (hs''.unique hs')
      subst hn
      obtain rfl := eq_of_heq hw
      obtain ⟨p'', hp'', he''⟩ := hm
      have := D.injOn_collar n' _ ⟨mem_univ _, ((T.fst_lt_l n' k).trans hp''.2.1).le,
        (hp''.2.2.trans (T.r_lt_snd n' k)).le⟩ ⟨mem_univ _, hp'.2⟩ (he''.trans he.symm)
      subst this
      obtain ⟨q, hq, hqp⟩ := hp''.1
      exact hq (T.mem_boundary_of_pat_mem_nodePattern (hqp ▸ hp'.1))
    · obtain ⟨hn, hw⟩ := Sigma.mk.inj_iff.1 (hs''.unique hs')
      subst hn
      obtain rfl := eq_of_heq hw
      exact hc'.2 hband
  · obtain ⟨w, hw⟩ := hend (n + 1)
    exact hs.notMem (Nat.lt_succ_self n) w hw

/-- Every point lies in the closed set of the design or in a gap. -/
theorem mem_designSet_or_gap (x : X) : x ∈ D.designSet ∨ ∃ i, x ∈ D.gap i := by
  rcases D.mem_ends_or_stops x with h | ⟨n, v, hr, hno⟩
  · exact Or.inl (Or.inr h)
  have hx := D.mem_region_of_reach hr
  rw [D.region_eq] at hx
  by_cases hb : x ∈ D.band n v
  · obtain ⟨p, hp, rfl⟩ := hb
    by_cases hP : p.1 ∈ T.nodePattern n v
    · exact Or.inl (Or.inl (mem_iUnion₂.2 ⟨n, v, mem_image_of_mem _ ⟨hP, hp.2⟩⟩))
    simp only [nodePattern, mem_compl_iff, not_not, mem_iUnion₂, mem_ofPred_eq] at hP
    obtain ⟨k, rfl, hk⟩ := hP
    refine Or.inr ⟨some ⟨n, k⟩, Or.inl (mem_image_of_mem _ ⟨hk, ?_, ?_⟩), hno k false rfl⟩
    · by_contra! hl
      exact hno k false rfl (D.attach n k false
        (mem_image_of_mem _ ⟨image_subset_range _ _ hk, hp.2.1, hl⟩))
    · by_contra! hl
      exact hno k true rfl (D.attach n k true
        (mem_image_of_mem _ ⟨image_subset_range _ _ hk, hl, hp.2.2⟩))
  · rcases hx with (hc | hb') | htop
    · refine Or.inr ⟨T.head false n v, ?_⟩
      rcases hh : T.head false n v with _ | ⟨m, k⟩
      · exact ⟨n, v, hh, hc, hb⟩
      · exact ⟨Or.inr ⟨n, v, hh, hc, hb⟩, D.notMem_of_reach hr hh⟩
    · exact absurd hb' hb
    · obtain ⟨k, hk, hk'⟩ := mem_iUnion₂.1 htop
      exact absurd hk' (hno k true hk)

end Design

end TopologicalFour.Skyscraper.DesignTree
