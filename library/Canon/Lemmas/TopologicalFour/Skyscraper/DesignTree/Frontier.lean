/-
The gaps of a design are open, null, and have their frontiers in its closed set.
-/
import Canon.Lemmas.TopologicalFour.Skyscraper.Design
import Canon.Lemmas.TopologicalFour.Skyscraper.DesignTree.Basic

/-!
# The frontiers of the gaps

The frontier of the gap of a torus lies over the boundary of the torus between the ends of the
gap, and in the two slices next to it: the upper ends of the collars above the lower child and the
lower ends of those below the upper child, with their limit points.

* `TopologicalFour.Skyscraper.DesignTree.Design.closure_gap_subset`: the frontier.
* `TopologicalFour.Skyscraper.DesignTree.Design.hasGaps`: a design has gaps in the sense of
  `TopologicalFour.Skyscraper.HasGaps`.
-/

open Set Function Metric

namespace TopologicalFour.Skyscraper.DesignTree

universe u v w

variable {V : Type v} [TopologicalSpace V]

/-- The first stage at which a node can lie next to the gap `i`. -/
def start (T : DesignTree.{u} V) : Option (Σ n, T.S n) → ℕ
  | none => 0
  | some ⟨n, _⟩ => n + 1

variable {T : DesignTree.{u} V}

theorem start_le_of_head (b : Bool) {n : ℕ} {v : T.Node n} {i : Option (Σ n, T.S n)}
    (h : T.head b n v = i) : T.start i ≤ n := by
  rcases i with _ | ⟨m, k⟩
  · exact Nat.zero_le n
  · exact T.lt_of_head_eq_some b h

/-- Above the first stage the nodes along a gap have their parents along it, on the same side. -/
theorem head_par {b c : Bool} {n : ℕ} {k : T.S n} {i : Option (Σ n, T.S n)}
    (h : T.head b (n + 1) (T.child k c) = i) (hi : T.start i ≤ n) :
    c = b ∧ T.head b n (T.par n k) = i := by
  rw [DesignTree.head] at h
  split_ifs at h with hc
  · exact ⟨hc, h⟩
  · subst h
    exact absurd hi (Nat.not_succ_le_self n)

theorem finite_start_le (N : ℕ) : {i : Option (Σ n, T.S n) | T.start i ≤ N}.Finite := by
  refine ((finite_range fun p : Σ m : Fin N, T.S m => some (⟨p.1, p.2⟩ : Σ n, T.S n)).insert
    none).subset ?_
  rintro (_ | ⟨m, k⟩) hi
  · exact mem_insert none _
  · exact mem_insert_of_mem _ ⟨⟨⟨m, hi⟩, k⟩, rfl⟩

namespace Design

variable {X : Type w} [MetricSpace X] (D : T.Design X)

/-- The slice on the side `b` of the nodes along the gap `i`, with its limit points: upper ends
for `true`, lower for `false`. -/
def slice (b : Bool) (i : Option (Σ n, T.S n)) : Set X :=
  {x | (∃ n v, T.head b n v = i ∧
      x ∈ D.collar n v '' (T.nodePattern n v ×ˢ {T.edge b n v})) ∨
    ∀ N, ∃ n v, N ≤ n ∧ T.head b n v = i ∧ x ∈ D.body n v}

/-- The part of the closed set of a design on which the gap `i` abuts. -/
def frontierSet : Option (Σ n, T.S n) → Set X
  | none => D.slice false none
  | some ⟨n, k⟩ => D.collar n (T.par n k) '' ((T.pat n k '' T.boundary) ×ˢ
      Icc (T.l n k) (T.r n k)) ∪ D.slice true (some ⟨n, k⟩) ∪ D.slice false (some ⟨n, k⟩)

theorem slice_subset_designSet (b : Bool) (i : Option (Σ n, T.S n)) :
    D.slice b i ⊆ D.designSet := by
  rintro x (⟨n, v, -, p, hp, rfl⟩ | h)
  · exact Or.inl (mem_iUnion₂.2 ⟨n, v,
      mem_image_of_mem _ ⟨hp.1, (hp.2 : p.2 = _) ▸ T.edge_mem b n v⟩⟩)
  · refine Or.inr fun N => ?_
    obtain ⟨n, v, hN, -, hx⟩ := h N
    exact D.exists_mem_region_le (D.body_subset_region n v hx) hN

theorem frontierSet_subset_designSet : ∀ i, D.frontierSet i ⊆ D.designSet
  | none => D.slice_subset_designSet _ _
  | some ⟨n, k⟩ => by
    refine union_subset (union_subset ?_ (D.slice_subset_designSet _ _))
      (D.slice_subset_designSet _ _)
    rintro x ⟨p, ⟨⟨q, hq, hqp⟩, ht⟩, rfl⟩
    exact Or.inl (mem_iUnion₂.2 ⟨n, T.par n k, mem_image_of_mem _
      ⟨hqp ▸ T.pat_mem_nodePattern hq,
        ((T.fst_lt_l n k).le.trans ht.1), ht.2.trans (T.r_lt_snd n k).le⟩⟩)

/-- A point in regions along a gap of all late stages is in its slice. -/
theorem mem_slice_of_forall {b : Bool} {i : Option (Σ n, T.S n)} {x : X} {n₀ : ℕ}
    (hn₀ : T.start i ≤ n₀)
    (h : ∀ n, n₀ ≤ n → ∃ v, T.head b n v = i ∧ x ∈ D.region n v) : x ∈ D.slice b i := by
  refine Or.inr fun N => ?_
  obtain ⟨⟨k, c⟩, hh, hx⟩ := h (max N n₀ + 1) ((le_max_right N n₀).trans (Nat.le_succ _))
  exact ⟨_, T.par _ k, le_max_left N n₀, (head_par hh (hn₀.trans (le_max_right N n₀))).2,
    Or.inr (mem_iUnion₂.2 ⟨k, rfl, mem_iUnion.2 ⟨c, hx⟩⟩)⟩

/-- A point of a core along the lower side of a gap, off the cores proper, is in the slice. -/
theorem mem_gapCores_or_slice_of_mem_core {i : Option (Σ n, T.S n)} {x : X} {n : ℕ}
    {v : T.Node n} (hv : T.head false n v = i) (hx : x ∈ D.core n v) :
    x ∈ D.gapCores i ∨ x ∈ D.slice false i := by
  by_contra! hno
  suffices h : ∀ m, n ≤ m → ∃ w, T.head false m w = i ∧ x ∈ D.core m w by
    exact hno.2 (D.mem_slice_of_forall (start_le_of_head false hv) fun m hm =>
      let ⟨w, hw, hxw⟩ := h m hm; ⟨w, hw, D.core_subset_region m w hxw⟩)
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact ⟨v, hv, hx⟩
  | succ m _ ih =>
    obtain ⟨w, hw, hxw⟩ := ih
    by_cases hb : x ∈ D.band m w
    swap
    · exact absurd ⟨m, w, hw, hxw, hb⟩ hno.1
    obtain ⟨p, hp, rfl⟩ := D.core_inter_collar m w ⟨hxw, hb⟩
    by_cases hP : p.1 ∈ T.nodePattern m w
    · exact absurd (Or.inl ⟨m, w, hw, mem_image_of_mem _ ⟨hP, hp.2⟩⟩) hno.2
    simp only [nodePattern, mem_compl_iff, not_not, mem_iUnion₂, mem_ofPred_eq] at hP
    obtain ⟨k, rfl, hk⟩ := hP
    exact ⟨T.child k false, (T.head_child_same false k).trans hw,
      D.attach_core m k false (mem_image_of_mem _ ⟨image_subset_range _ _ hk, hp.2⟩)⟩

/-- The cores along a gap accumulate in themselves and in their slice. -/
theorem closure_gapCores_subset (i : Option (Σ n, T.S n)) :
    closure (D.gapCores i) ⊆ D.gapCores i ∪ D.slice false i := by
  intro x hx
  by_cases h : ∃ n v, T.head false n v = i ∧ x ∈ D.core n v
  · obtain ⟨n, v, hv, hxv⟩ := h
    exact D.mem_gapCores_or_slice_of_mem_core hv hxv
  push Not at h
  refine Or.inr (D.mem_slice_of_forall le_rfl fun N hN => ?_)
  by_contra! hno
  have hcl : IsClosed ((⋃ n : Fin N, ⋃ v ∈ {v | T.head false n v = i}, D.core n v) ∪
      ⋃ v ∈ {v | T.head false N v = i}, D.region N v) :=
    IsClosed.union (isClosed_iUnion_of_finite fun n => (toFinite _).isClosed_biUnion fun v _ =>
      (D.isCompact_core n v).isClosed)
      ((toFinite _).isClosed_biUnion fun v _ => (D.isCompact_region N v).isClosed)
  have hsub : ∀ {n : ℕ} {v : T.Node n}, T.head false n v = i → N ≤ n → ∀ y ∈ D.region n v,
      ∃ w, T.head false N w = i ∧ y ∈ D.region N w := by
    intro n v hv hn
    induction n, hn using Nat.le_induction with
    | base => exact fun y hy => ⟨v, hv, hy⟩
    | succ n hn ih =>
      intro y hy
      obtain ⟨k, c⟩ := v
      exact ih (head_par hv (hN.trans hn)).2 y (D.region_child_subset n k c hy)
  have := closure_minimal (fun y hy => ?_) hcl hx
  · rcases this with hc | hr
    · obtain ⟨n, hc⟩ := mem_iUnion.1 hc
      obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.1 hc
      exact h n v hv hxv
    · obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.1 hr
      exact hno v hv hxv
  · obtain ⟨n, v, hv, hy⟩ := hy
    rcases lt_or_ge n N with hn | hn
    · exact Or.inl (mem_iUnion.2 ⟨⟨n, hn⟩, mem_iUnion₂.2 ⟨v, hv, hy.1⟩⟩)
    · obtain ⟨w, hw, hyw⟩ := hsub hv hn y (D.core_subset_region n v hy.1)
      exact Or.inr (mem_iUnion₂.2 ⟨w, hw, hyw⟩)

/-- A frontier point beyond the upper end of a collar is in the slice of the upper ends. -/
theorem mem_slice_of_mem_top {i : Option (Σ n, T.S n)} {x : X} {n : ℕ} {v : T.Node n}
    (hv : T.head true n v = i) (hint : x ∉ interior (D.region n v))
    (hx : x ∈ D.collar n v '' (univ ×ˢ {(T.iv n v).2}) ∪
      ⋃ j ∈ {j | T.par n j = v}, D.region (n + 1) (T.child j true) \ D.band n v) :
    x ∈ D.slice true i := by
  by_contra hno
  suffices h : ∀ m, n ≤ m → ∃ w, T.head true m w = i ∧ x ∉ interior (D.region m w) ∧
      x ∈ D.collar m w '' (univ ×ˢ {(T.iv m w).2}) ∪
        ⋃ j ∈ {j | T.par m j = w}, D.region (m + 1) (T.child j true) \ D.band m w by
    refine hno (D.mem_slice_of_forall (start_le_of_head true hv) fun m hm => ?_)
    obtain ⟨w, hw, -, hxw⟩ := h m hm
    refine ⟨w, hw, ?_⟩
    rcases hxw with ⟨p, hp, rfl⟩ | hxw
    · exact D.band_subset_region m w (mem_image_of_mem _
        ⟨mem_univ _, by rw [(hp.2 : p.2 = _)]; exact T.edge_mem true m w⟩)
    · obtain ⟨j, rfl, hj⟩ := mem_iUnion₂.1 hxw
      exact D.region_child_subset m j true hj.1
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact ⟨v, hv, hint, hx⟩
  | succ m _ ih =>
    obtain ⟨w, hw, hw', hxw⟩ := ih
    obtain ⟨j, hj, hmem, hband⟩ : ∃ j, T.par m j = w ∧ x ∈ D.region (m + 1) (T.child j true) ∧
        (x ∈ D.band m w →
          x ∈ D.collar m w '' ((T.pat m j '' T.boundaryᶜ) ×ˢ {(T.iv m w).2})) := by
      rcases hxw with ⟨p, hp, rfl⟩ | hxw
      · by_cases hP : p.1 ∈ T.nodePattern m w
        · exact absurd (Or.inl ⟨m, w, hw, mem_image_of_mem _ ⟨hP, hp.2⟩⟩) hno
        simp only [nodePattern, mem_compl_iff, not_not, mem_iUnion₂, mem_ofPred_eq] at hP
        obtain ⟨j, rfl, hj⟩ := hP
        refine ⟨j, rfl, D.attach m j true (mem_image_of_mem _
          ⟨image_subset_range _ _ hj, ?_⟩), fun _ => mem_image_of_mem _ ⟨hj, hp.2⟩⟩
        rw [(hp.2 : p.2 = _)]
        exact right_mem_Icc.2 (T.r_lt_snd m j).le
      · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hxw
        exact ⟨j, hj, hxj.1, fun hb => absurd hb hxj.2⟩
    subst hj
    have hint' : x ∉ interior (D.region (m + 1) (T.child j true)) := fun h =>
      hw' (interior_mono (D.region_child_subset m j true) h)
    refine ⟨T.child j true, (T.head_child_same true j).trans hw, hint', ?_⟩
    rcases D.frontier_region m j true ⟨subset_closure hmem, hint'⟩ with hout | hin
    · obtain ⟨p, hp, rfl⟩ := hout
      have hIcc : p.2 ∈ Icc (T.r m j) (T.iv m (T.par m j)).2 := by
        rcases hp with h | h
        · rw [(h.2 : p.2 = _)]
          exact left_mem_Icc.2 (T.r_lt_snd m j).le
        · exact h.2
      have hbox : p ∈ univ ×ˢ Icc (T.iv m (T.par m j)).1 (T.iv m (T.par m j)).2 :=
        ⟨mem_univ _, Icc_subset_Icc ((T.fst_lt_l m j).trans (T.l_lt_r m j)).le le_rfl hIcc⟩
      obtain ⟨p', hp', he⟩ := hband (mem_image_of_mem _ hbox)
      have := D.injOn_collar m _
        ⟨mem_univ _, by rw [(hp'.2 : p'.2 = _)]; exact T.edge_mem true m (T.par m j)⟩ hbox he
      subst this
      rcases hp with h | h
      · exact absurd ((h.2 : p'.2 = _).symm.trans hp'.2) (T.r_lt_snd m j).ne
      · obtain ⟨q, hq, hqe⟩ := hp'.1
        obtain ⟨q', hq', hqe'⟩ := h.1
        exact absurd (T.injective_pat m j (hqe'.trans hqe.symm) ▸ hq') hq
    · exact hin

theorem gapCores_subset_region {n : ℕ} {k : T.S n} :
    D.gapCores (some ⟨n, k⟩) ⊆ D.region (n + 1) (T.child k true) :=
  fun _ ⟨m, v, hv, hx⟩ =>
    D.region_subset_of_head false hv (D.core_subset_region m v hx.1)

variable [CompactSpace V]

theorem isCompact_image_collar {n : ℕ} {v : T.Node n} {A : Set V} {I : Set ℝ} (hA : IsClosed A)
    (hI : IsCompact I) (hsub : I ⊆ Icc (T.iv n v).1 (T.iv n v).2) :
    IsCompact (D.collar n v '' (A ×ˢ I)) :=
  (hA.isCompact.prod hI).image_of_continuousOn
    ((D.continuousOn_collar n v).mono (prod_mono (subset_univ A) hsub))

/-- A gap accumulates only in itself and in its part of the closed set of the design. -/
theorem closure_gap_subset : ∀ i, closure (D.gap i) ⊆ D.gap i ∪ D.frontierSet i
  | none => D.closure_gapCores_subset none
  | some ⟨n, k⟩ => by
    intro x hx
    set w := T.par n k
    have h₁ := T.fst_lt_l n k
    have h₂ := T.l_lt_r n k
    have h₃ := T.r_lt_snd n k
    have hsub : Icc (T.l n k) (T.r n k) ⊆ Icc (T.iv n w).1 (T.iv n w).2 :=
      Icc_subset_Icc h₁.le h₃.le
    have hcases : x ∈ D.collar n w '' ((T.pat n k '' univ) ×ˢ Icc (T.l n k) (T.r n k)) ∨
        x ∈ closure (D.gapCores (some ⟨n, k⟩)) := by
      have hx' : x ∈ closure _ := closure_mono sdiff_subset hx
      rw [closure_union] at hx'
      refine hx'.imp_left fun h => closure_minimal ?_ ?_ h
      · exact image_mono (prod_mono (image_mono (subset_univ _)) Ioo_subset_Icc_self)
      · exact ((isCompact_univ.image (T.continuous_pat n k)).prod isCompact_Icc
          |>.image_of_continuousOn ((D.continuousOn_collar n w).mono
            (prod_mono (subset_univ _) hsub))).isClosed
    have hge : ∀ p ∈ univ ×ˢ Icc (T.iv n w).1 (T.iv n w).2, D.collar n w p = x →
        T.l n k ≤ p.2 := by
      intro p hp hpx
      rcases hcases with ⟨p', hp', he⟩ | hc
      · rw [D.injOn_collar n w hp ⟨mem_univ _, hsub hp'.2⟩ (hpx.trans he.symm)]
        exact hp'.2.1
      · have htop := closure_minimal D.gapCores_subset_region
          (D.isCompact_region _ _).isClosed hc
        obtain ⟨p', hp', he⟩ := D.top_inter_collar n k ⟨htop, p, hp, hpx⟩
        rw [D.injOn_collar n w hp ⟨mem_univ _,
          Icc_subset_Icc (h₁.trans h₂).le le_rfl hp'.2⟩ (hpx.trans he.symm)]
        exact h₂.le.trans hp'.2.1
    by_cases hbot : x ∈ D.region (n + 1) (T.child k false)
    · have hint : x ∉ interior (D.region (n + 1) (T.child k false)) := fun h => by
        obtain ⟨y, hy, hy'⟩ := _root_.mem_closure_iff.1 hx _ isOpen_interior h
        exact hy'.2 (interior_subset hy)
      rcases D.frontier_region n k false ⟨subset_closure hbot, hint⟩ with ⟨p, hp, hpx⟩ | hin
      · rcases hp with h | h
        · refine absurd (hge p ⟨mem_univ _, ?_⟩ hpx) ?_
          · rw [(h.2 : p.2 = _)]
            exact left_mem_Icc.2 (h₁.trans (h₂.trans h₃)).le
          · rw [(h.2 : p.2 = _)]
            exact h₁.not_ge
        · have hl : p.2 = T.l n k := le_antisymm h.2.2
            (hge p ⟨mem_univ _, h.2.1, h.2.2.trans (h₂.trans h₃).le⟩ hpx)
          exact Or.inr (Or.inl (Or.inl ⟨p, ⟨h.1, hl.ge, hl.le.trans h₂.le⟩, hpx⟩))
      · exact Or.inr (Or.inl (Or.inr
          (D.mem_slice_of_mem_top (T.head_child_not true k) hint hin)))
    rcases hcases with ⟨p, ⟨⟨q, -, hq⟩, ht⟩, rfl⟩ | hc
    · by_cases hqB : q ∈ T.boundary
      · exact Or.inr (Or.inl (Or.inl (mem_image_of_mem _ ⟨⟨q, hqB, hq⟩, ht⟩)))
      rcases ht.1.eq_or_lt with hl | hl
      · exact absurd (D.attach n k false (mem_image_of_mem _
          ⟨⟨q, hq⟩, (T.fst_lt_l n k).le.trans hl.le, hl.ge⟩)) hbot
      rcases ht.2.eq_or_lt with hr | hr
      · rcases D.mem_gapCores_or_slice_of_mem_core (T.head_child_not false k)
          (D.attach_core n k true (mem_image_of_mem _ ⟨⟨q, hq⟩, hr⟩)) with h | h
        · exact Or.inl ⟨Or.inr h, hbot⟩
        · exact Or.inr (Or.inr h)
      · exact Or.inl ⟨Or.inl (mem_image_of_mem _ ⟨⟨q, hqB, hq⟩, hl, hr⟩), hbot⟩
    · rcases D.closure_gapCores_subset _ hc with h | h
      · exact Or.inl ⟨Or.inr h, hbot⟩
      · exact Or.inr (Or.inr h)

/-- The closed set of a design is closed. -/
theorem isClosed_designSet : IsClosed D.designSet := by
  refine isClosed_of_closure_subset fun x hx => ?_
  by_contra hno
  simp only [designSet, patternSet, ends, mem_union, mem_iUnion, mem_ofPred_eq, not_or,
    not_forall, not_exists] at hno
  obtain ⟨hpat, N, hN⟩ := hno
  have hcl : IsClosed ((⋃ n : Fin N, ⋃ v : T.Node n,
      D.collar n v '' (T.nodePattern n v ×ˢ Icc (T.iv n v).1 (T.iv n v).2)) ∪
        ⋃ v, D.region N v) :=
    IsClosed.union (isClosed_iUnion_of_finite fun n => isClosed_iUnion_of_finite fun v =>
      (D.isCompact_image_collar (T.isClosed_nodePattern n v) isCompact_Icc
        subset_rfl).isClosed)
      (isClosed_iUnion_of_finite fun v => (D.isCompact_region N v).isClosed)
  have := closure_minimal (fun y hy => ?_) hcl hx
  · rcases this with h | h
    · obtain ⟨n, h⟩ := mem_iUnion.1 h
      obtain ⟨v, h⟩ := mem_iUnion.1 h
      exact hpat n v h
    · obtain ⟨v, h⟩ := mem_iUnion.1 h
      exact hN v h
  · rcases hy with hy | hy
    · obtain ⟨n, hy⟩ := mem_iUnion.1 hy
      obtain ⟨v, p, hp, rfl⟩ := mem_iUnion.1 hy
      rcases lt_or_ge n N with hn | hn
      · exact Or.inl (mem_iUnion.2 ⟨⟨n, hn⟩, mem_iUnion.2 ⟨v, mem_image_of_mem _ hp⟩⟩)
      · exact Or.inr (mem_iUnion.2 (D.exists_mem_region_le
          (D.band_subset_region n v (mem_image_of_mem _ ⟨mem_univ _, hp.2⟩)) hn))
    · exact Or.inr (mem_iUnion.2 (hy N))

omit [CompactSpace V] in
theorem gap_subset_region : ∀ {n : ℕ} {k : T.S n},
    D.gap (some ⟨n, k⟩) ⊆ D.region n (T.par n k) := by
  intro n k x hx
  rcases hx.1 with ⟨p, hp, rfl⟩ | hc
  · exact D.band_subset_region n _ (mem_image_of_mem _ ⟨mem_univ _,
      ((T.fst_lt_l n k).trans hp.2.1).le, (hp.2.2.trans (T.r_lt_snd n k)).le⟩)
  · exact D.region_child_subset n k true (D.gapCores_subset_region hc)

/-- The gaps are open. -/
theorem isOpen_gap (i : Option (Σ n, T.S n)) : IsOpen (D.gap i) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hxD : x ∉ D.designSet := fun h => D.notMem_gap_of_mem_designSet h i hx
  obtain ⟨N, hN⟩ : ∃ N, ∀ v, x ∉ D.region N v := by
    simpa [designSet, ends] using fun h => hxD (Or.inr h)
  have hcl : IsClosed (D.designSet ∪ (⋃ v, D.region N v) ∪
      ⋃ j ∈ {j | T.start j ≤ N} \ {i}, closure (D.gap j)) :=
    (D.isClosed_designSet.union
      (isClosed_iUnion_of_finite fun v => (D.isCompact_region N v).isClosed)).union
      ((finite_start_le N).sdiff.isClosed_biUnion fun _ _ => isClosed_closure)
  refine Filter.mem_of_superset (hcl.isOpen_compl.mem_nhds ?_) fun y hy => ?_
  · rintro ((h | h) | h)
    · exact hxD h
    · obtain ⟨v, hv⟩ := mem_iUnion.1 h
      exact hN v hv
    · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h
      rcases D.closure_gap_subset j hxj with h' | h'
      · exact hj.2 (D.gap_inj h' hx)
      · exact hxD (D.frontierSet_subset_designSet j h')
  · simp only [mem_compl_iff, mem_union, not_or] at hy
    rcases D.mem_designSet_or_gap y with h | ⟨j, hj⟩
    · exact absurd h hy.1.1
    by_contra hne
    have hji : j ≠ i := fun h => hne (h ▸ hj)
    by_cases hs : T.start j ≤ N
    · exact hy.2 (mem_iUnion₂.2 ⟨j, ⟨hs, hji⟩, subset_closure hj⟩)
    rcases j with _ | ⟨n, k⟩
    · exact hs (Nat.zero_le N)
    · exact hy.1.2 (mem_iUnion.2 (D.exists_mem_region_le (D.gap_subset_region hj)
        (Nat.le_of_lt_succ (not_le.1 hs))))

omit [CompactSpace V] in
/-- The gaps form a null family. -/
theorem finite_lt_diam_gap {δ : ℝ} (hδ : 0 < δ) : {i | δ < diam (D.gap i)}.Finite := by
  obtain ⟨N, hN⟩ := D.small δ hδ
  refine (finite_start_le N).subset ?_
  rintro (_ | ⟨n, k⟩) hi
  · exact Nat.zero_le N
  by_contra hs
  exact hi.not_ge ((diam_mono D.gap_subset_region (D.isCompact_region n _).isBounded).trans
    (hN n (Nat.le_of_lt_succ (not_le.1 hs)) _))

omit [CompactSpace V] in
/-- The gap of a torus reaches its part of the closed set of the design. -/
theorem exists_mem_frontierSet {q : V} (hq : q ∈ T.boundary) (n : ℕ) (k : T.S n) :
    ∃ x ∈ D.frontierSet (some ⟨n, k⟩), x ∈ closure (D.gap (some ⟨n, k⟩)) := by
  set w := T.par n k
  have h₁ := T.fst_lt_l n k
  have h₂ := T.l_lt_r n k
  have h₃ := T.r_lt_snd n k
  have hA : (T.pat n k '' T.boundaryᶜ) ×ˢ Ioo (T.l n k) (T.r n k) ⊆
      univ ×ˢ Icc (T.iv n w).1 (T.iv n w).2 := fun p hp =>
    ⟨mem_univ _, (h₁.trans hp.2.1).le, (hp.2.2.trans h₃).le⟩
  have hp : (T.pat n k q, T.r n k) ∈ univ ×ˢ Icc (T.iv n w).1 (T.iv n w).2 :=
    ⟨mem_univ _, (h₁.trans h₂).le, h₃.le⟩
  refine ⟨D.collar n w (T.pat n k q, T.r n k), Or.inl (Or.inl (mem_image_of_mem _
    ⟨mem_image_of_mem _ hq, h₂.le, le_rfl⟩)), ?_⟩
  have hbot : D.collar n w (T.pat n k q, T.r n k) ∉ D.region (n + 1) (T.child k false) :=
    fun h => h₂.not_ge ((D.mem_range_of_mem_region_child hp.2 h).2 (mem_image_of_mem _ hq)).2
  have hmem : (T.pat n k q, T.r n k) ∈
      closure ((T.pat n k '' T.boundaryᶜ) ×ˢ Ioo (T.l n k) (T.r n k)) := by
    rw [closure_prod_eq, closure_Ioo h₂.ne]
    exact ⟨image_closure_subset_closure_image (T.continuous_pat n k)
      (mem_image_of_mem _ (T.dense_compl q)), right_mem_Icc.2 h₂.le⟩
  have himg := ((D.continuousOn_collar n w _ hp).mono hA).mem_closure_image hmem
  rw [_root_.mem_closure_iff] at himg ⊢
  intro U hU hxU
  obtain ⟨y, ⟨hyU, hy⟩, hy'⟩ := himg (U \ D.region (n + 1) (T.child k false))
    (hU.sdiff (D.isCompact_region _ _).isClosed) ⟨hxU, hbot⟩
  exact ⟨y, hyU, Or.inl hy', hy⟩

/-- A design has gaps: any embedding with its closed set as image has the complement cut into
the null family of the gaps. -/
theorem hasGaps {A : Type*} [MetricSpace A] {d : A → X} (hd : Continuous d) (hinj : Injective d)
    (hrange : range d = D.designSet) {q : V} (hq : q ∈ T.boundary)
    (hcentral : ∃ x ∈ D.frontierSet none, x ∈ closure (D.gap none)) :
    HasGaps d D.gap (fun i => d ⁻¹' D.frontierSet i) where
  continuous := hd
  injective := hinj
  isOpen := D.isOpen_gap
  disjoint := fun _ _ hij => disjoint_left.2 fun _ hi hj => hij (D.gap_inj hi hj)
  disjoint_range := fun i => disjoint_left.2 fun x hx hxd =>
    D.notMem_gap_of_mem_designSet (hrange ▸ hxd) i hx
  cover := fun x => (D.mem_designSet_or_gap x).imp_left fun h => hrange.symm ▸ h
  closure_subset := fun i => by
    rw [image_preimage_eq_of_subset (hrange.symm ▸ D.frontierSet_subset_designSet i)]
    exact D.closure_gap_subset i
  exists_mem := fun i => by
    obtain ⟨x, hx, hx'⟩ : ∃ x ∈ D.frontierSet i, x ∈ closure (D.gap i) := by
      rcases i with _ | ⟨n, k⟩
      · exact hcentral
      · exact D.exists_mem_frontierSet hq n k
    obtain ⟨a, rfl⟩ : x ∈ range d := hrange.symm ▸ D.frontierSet_subset_designSet i hx
    exact ⟨a, hx, hx'⟩
  null := fun _ hδ => D.finite_lt_diam_gap hδ

end Design

end TopologicalFour.Skyscraper.DesignTree
