/-
Two designs over the same tree have homeomorphic closed sets.
-/
import Canon.Lemmas.TopologicalFour.Skyscraper.DesignTree.Frontier

/-!
# Comparing designs

Two designs over one tree have the same closed set: points of the patterns with the same
coordinates correspond, and limit points correspond when they descend along the same nodes.

* `TopologicalFour.Skyscraper.DesignTree.Design.exists_map_designSet`: the embedding of the closed
  set of one design as the closed set of the other, respecting collars, slices and frontiers.
-/

open Set Function Metric

namespace TopologicalFour.Skyscraper.DesignTree.Design

universe u v w w'

variable {V : Type v} [TopologicalSpace V] {T : DesignTree.{u} V} {X : Type w} [MetricSpace X]
  {X' : Type w'} [MetricSpace X'] (D : T.Design X) (D' : T.Design X')

/-- The point `x` of one design and `y` of the other correspond. -/
def Paired (x : X) (y : X') : Prop :=
  (∃ n v, ∃ p ∈ T.nodePattern n v ×ˢ Icc (T.iv n v).1 (T.iv n v).2,
      x = D.collar n v p ∧ y = D'.collar n v p) ∨
    ∀ N, ∃ v, x ∈ D.body N v ∧ y ∈ D'.body N v

variable {D D'}

theorem Paired.symm {x : X} {y : X'} (h : D.Paired D' x y) : D'.Paired D y x :=
  h.imp (fun ⟨n, v, p, hp, hx, hy⟩ => ⟨n, v, p, hp, hy, hx⟩)
    fun h N => (h N).imp fun _ h => h.symm

theorem Paired.mem_designSet {x : X} {y : X'} (h : D.Paired D' x y) : x ∈ D.designSet := by
  rcases h with ⟨n, v, p, hp, rfl, -⟩ | h
  · exact Or.inl (mem_iUnion₂.2 ⟨n, v, mem_image_of_mem _ hp⟩)
  · exact Or.inr fun N => (h N).imp fun v hv => D.body_subset_region N v hv.1

/-- A pattern pairing is also one at the node at which the point stops. -/
theorem exists_stops_pair {n : ℕ} {v : T.Node n} {p : V × ℝ}
    (hp : p ∈ T.nodePattern n v ×ˢ Icc (T.iv n v).1 (T.iv n v).2) :
    ∃ m w, D.Stops (D.collar n v p) m w ∧
      ∃ p' ∈ univ ×ˢ Icc (T.iv m w).1 (T.iv m w).2,
        D.collar m w p' = D.collar n v p ∧ D'.collar m w p' = D'.collar n v p := by
  rcases D.exists_stops_pattern hp with h | ⟨k, b, q, hk, hq, hqp, ht, he, h⟩
  · exact ⟨n, v, h, p, ⟨mem_univ _, hp.2⟩, rfl, rfl⟩
  · refine ⟨n + 1, T.child k b, h, (q, p.2), ⟨mem_univ _, ht⟩, he, ?_⟩
    rw [D'.collar_child n k b q hq _ ht, hk, hqp]

/-- A point in regions of every stage has a single body at every stage. -/
theorem exists_body_of_mem_ends {x : X} (hx : x ∈ D.ends) (N : ℕ) : ∃ v, x ∈ D.body N v := by
  obtain ⟨⟨k, b⟩, h⟩ := hx (N + 1)
  exact ⟨T.par N k, Or.inr (mem_iUnion₂.2 ⟨k, rfl, mem_iUnion.2 ⟨b, h⟩⟩)⟩

/-- A point corresponds to one point at most. -/
theorem Paired.right_unique {x : X} {y y' : X'} (h : D.Paired D' x y) (h' : D.Paired D' x y') :
    y = y' := by
  have hno : ∀ {n v}, D.Stops x n v → ¬ ∀ N, ∃ w, x ∈ D.body N w :=
    fun {n _} hs hall => by
      obtain ⟨w, hw⟩ := hall (n + 1)
      exact hs.notMem (Nat.lt_succ_self n) w (D.body_subset_region _ _ hw)
  rcases h with ⟨n, v, p, hp, rfl, rfl⟩ | h
  · obtain ⟨m, w, hs, q, hq, hqx, hqy⟩ := exists_stops_pair (D := D) (D' := D') hp
    rcases h' with ⟨n', v', p', hp', he, rfl⟩ | h'
    · obtain ⟨m', w', hs', q', hq', hqx', hqy'⟩ := exists_stops_pair (D := D) (D' := D') hp'
      rw [← he] at hs' hqx'
      obtain ⟨hm, hw⟩ := Sigma.mk.inj_iff.1 (hs.unique hs')
      subst hm
      obtain rfl := eq_of_heq hw
      rw [← hqy, ← hqy', D.injOn_collar m w hq hq' (hqx.trans hqx'.symm)]
    · exact absurd (fun N => (h' N).imp fun _ hw => hw.1) (hno hs)
  · rcases h' with ⟨n', v', p', hp', rfl, rfl⟩ | h'
    · obtain ⟨m, w, hs, -⟩ := exists_stops_pair (D := D) (D' := D') hp'
      exact absurd (fun N => (h N).imp fun _ hw => hw.1) (hno hs)
    refine eq_of_forall_dist_le fun δ hδ => ?_
    obtain ⟨N, hN⟩ := D'.small δ hδ
    obtain ⟨v, hv, hy⟩ := h N
    obtain ⟨v', hv', hy'⟩ := h' N
    obtain rfl := D.reach_unique (D.reach_of_mem_body hv) (D.reach_of_mem_body hv')
    exact (dist_le_diam_of_mem (D'.isCompact_region N v).isBounded
      (D'.body_subset_region N v hy) (D'.body_subset_region N v hy')).trans (hN N le_rfl v)

/-- Every point of the closed set of a design has a partner. -/
theorem exists_paired [Nonempty V] {x : X} (hx : x ∈ D.designSet) :
    ∃ y, D.Paired D' x y := by
  rcases hx with hx | hx
  · simp only [patternSet, mem_iUnion] at hx
    obtain ⟨n, v, p, hp, rfl⟩ := hx
    exact ⟨D'.collar n v p, Or.inl ⟨n, v, p, hp, rfl, rfl⟩⟩
  choose v hv using exists_body_of_mem_ends hx
  have hnest : ∀ N, D'.region (N + 1) (v (N + 1)) ⊆ D'.body N (v N) := fun N y hy => by
    obtain ⟨k, b, hkb⟩ := T.exists_child (v (N + 1))
    have hxr := D.body_subset_region _ _ (hv (N + 1))
    rw [hkb] at hxr hy
    exact Or.inr (mem_iUnion₂.2 ⟨k, D.reach_unique (D.reach_par hxr)
      (D.reach_of_mem_body (hv N)), mem_iUnion.2 ⟨b, hy⟩⟩)
  have hne : ∀ N, (D'.region N (v N)).Nonempty := fun N =>
    ⟨_, D'.band_subset_region _ _ (mem_image_of_mem _
      (mk_mem_prod (mem_univ (Classical.arbitrary V))
        (left_mem_Icc.2 (T.fst_lt_snd N (v N)).le)))⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun N => D'.region N (v N)) (fun N => (hnest N).trans (D'.body_subset_region _ _))
    hne (D'.isCompact_region _ _) fun N => (D'.isCompact_region _ _).isClosed
  exact ⟨y, Or.inr fun N => ⟨v N, hv N, hnest N (mem_iInter.1 hy (N + 1))⟩⟩

theorem exists_body_le {n : ℕ} {v : T.Node n} {x : X} {y : X'} (hx : x ∈ D.body n v)
    (hy : y ∈ D'.body n v) {N : ℕ} (hN : N ≤ n) : ∃ w, x ∈ D.body N w ∧ y ∈ D'.body N w := by
  induction n, hN using Nat.le_induction with
  | base => exact ⟨v, hx, hy⟩
  | succ n _ ih =>
    obtain ⟨k, b⟩ := v
    exact ih (v := T.par n k)
      (Or.inr (mem_iUnion₂.2 ⟨k, rfl, mem_iUnion.2 ⟨b, D.body_subset_region _ _ hx⟩⟩))
      (Or.inr (mem_iUnion₂.2 ⟨k, rfl, mem_iUnion.2 ⟨b, D'.body_subset_region _ _ hy⟩⟩))

theorem Paired.mem_slice {x : X} {y : X'} (h : D.Paired D' x y) {b : Bool}
    {i : Option (Σ n, T.S n)} (hx : x ∈ D.slice b i) : y ∈ D'.slice b i := by
  rcases hx with ⟨n, v, hv, p, hp, hpx⟩ | hx
  · refine Or.inl ⟨n, v, hv, p, hp, ?_⟩
    refine Paired.right_unique (Or.inl ⟨n, v, p, ⟨hp.1, ?_⟩, hpx.symm, rfl⟩) h
    rw [(hp.2 : p.2 = _)]
    exact T.edge_mem b n v
  rcases h with ⟨n, v, p, hp, rfl, -⟩ | h
  · obtain ⟨m, w, hs, -⟩ := exists_stops_pair (D := D) (D' := D) hp
    obtain ⟨j, u, hj, -, hu⟩ := hx (m + 1)
    exact absurd (D.body_subset_region j u hu) (hs.notMem (Nat.lt_of_succ_le hj) u)
  refine Or.inr fun N => ?_
  obtain ⟨n, v, hn, hv, hxv⟩ := hx N
  obtain ⟨w, hw, hy⟩ := h n
  obtain rfl := D.reach_unique (D.reach_of_mem_body hxv) (D.reach_of_mem_body hw)
  exact ⟨n, v, hn, hv, hy⟩

theorem Paired.mem_frontierSet {x : X} {y : X'} (h : D.Paired D' x y) :
    ∀ {i : Option (Σ n, T.S n)}, x ∈ D.frontierSet i → y ∈ D'.frontierSet i
  | none, hx => h.mem_slice hx
  | some ⟨n, k⟩, hx => by
    rcases hx with (⟨p, hp, hpx⟩ | hx) | hx
    · refine Or.inl (Or.inl ⟨p, hp,
        Paired.right_unique (Or.inl ⟨n, T.par n k, p, ⟨?_, ?_⟩, hpx.symm, rfl⟩) h⟩)
      · obtain ⟨q, hq, hqp⟩ := hp.1
        exact hqp ▸ T.pat_mem_nodePattern hq
      · exact Icc_subset_Icc (T.fst_lt_l n k).le (T.r_lt_snd n k).le hp.2
    · exact Or.inl (Or.inr (h.mem_slice hx))
    · exact Or.inr (h.mem_slice hx)

variable (D D') [CompactSpace V]

theorem isCompact_body (n : ℕ) (v : T.Node n) : IsCompact (D.body n v) :=
  ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn (D.continuousOn_collar n v)).union
    ((toFinite _).isCompact_biUnion fun _ _ =>
      isCompact_iUnion fun _ => D.isCompact_region _ _)

theorem isClosed_setOf_paired : IsClosed {z : X × X' | D.Paired D' z.1 z.2} := by
  refine isClosed_of_closure_subset fun z hz => ?_
  by_contra hno
  simp only [Paired, mem_ofPred_eq, not_or, not_forall] at hno
  obtain ⟨hpat, N, hN⟩ := hno
  have hcl : IsClosed ((⋃ n : Fin N, ⋃ v : T.Node n,
      (fun p => (D.collar n v p, D'.collar n v p)) ''
        (T.nodePattern n v ×ˢ Icc (T.iv n v).1 (T.iv n v).2)) ∪
      ⋃ v, D.body N v ×ˢ D'.body N v) :=
    IsClosed.union (isClosed_iUnion_of_finite fun n => isClosed_iUnion_of_finite fun v =>
      (((T.isClosed_nodePattern n v).isCompact.prod isCompact_Icc).image_of_continuousOn
        (((D.continuousOn_collar n v).mono (prod_mono (subset_univ _) subset_rfl)).prodMk
          ((D'.continuousOn_collar n v).mono (prod_mono (subset_univ _) subset_rfl)))).isClosed)
      (isClosed_iUnion_of_finite fun v =>
        ((D.isCompact_body N v).prod (D'.isCompact_body N v)).isClosed)
  have := closure_minimal (fun a ha => ?_) hcl hz
  · rcases this with h | h
    · simp only [mem_iUnion] at h
      obtain ⟨n, v, p, hp, rfl⟩ := h
      exact hpat ⟨n, v, p, hp, rfl, rfl⟩
    · obtain ⟨v, hv⟩ := mem_iUnion.1 h
      exact hN ⟨v, hv.1, hv.2⟩
  · rcases ha with ⟨n, v, p, hp, hx, hy⟩ | ha
    · rcases lt_or_ge n N with hn | hn
      · exact Or.inl (mem_iUnion.2 ⟨⟨n, hn⟩, mem_iUnion.2 ⟨v, p, hp, Prod.ext hx.symm hy.symm⟩⟩)
      · obtain ⟨w, hw⟩ := exists_body_le (D := D) (D' := D') (x := a.1) (y := a.2)
          (v := v) (Or.inl (hx ▸ mem_image_of_mem _ ⟨mem_univ _, hp.2⟩))
          (Or.inl (hy ▸ mem_image_of_mem _ ⟨mem_univ _, hp.2⟩)) hn
        exact Or.inr (mem_iUnion.2 ⟨w, hw⟩)
    · exact Or.inr (mem_iUnion.2 (ha N))

/-- The closed set of a design embeds as that of any other design over the same tree, keeping
collar coordinates, limit nodes, slices and frontiers. -/
theorem exists_map_designSet [Nonempty V] [CompactSpace X] [CompactSpace X'] :
    ∃ φ : D.designSet → X', Continuous φ ∧ Injective φ ∧ range φ = D'.designSet ∧
      (∀ a, D.Paired D' a.1 (φ a)) ∧
      (∀ n v, ∀ p ∈ T.nodePattern n v ×ˢ Icc (T.iv n v).1 (T.iv n v).2,
        ∀ h : D.collar n v p ∈ D.designSet, φ ⟨_, h⟩ = D'.collar n v p) ∧
      (∀ i a, φ a ∈ D'.frontierSet i ↔ a.1 ∈ D.frontierSet i) ∧
      ∀ b i a, φ a ∈ D'.slice b i ↔ a.1 ∈ D.slice b i := by
  choose φ hφ using fun a : D.designSet => exists_paired (D' := D') a.2
  refine ⟨φ, continuous_iff_isClosed.2 fun C hC => ?_, fun a a' he => ?_, ?_, hφ,
    fun n v p hp h => (hφ ⟨_, h⟩).right_unique (Or.inl ⟨n, v, p, hp, rfl, rfl⟩),
    fun i a => ⟨(hφ a).symm.mem_frontierSet, (hφ a).mem_frontierSet⟩,
    fun b i a => ⟨(hφ a).symm.mem_slice, (hφ a).mem_slice⟩⟩
  · have heq : φ ⁻¹' C =
        Subtype.val ⁻¹' (Prod.fst '' ({z : X × X' | D.Paired D' z.1 z.2} ∩ univ ×ˢ C)) := by
      ext a
      refine ⟨fun ha => ⟨(a.1, φ a), ⟨hφ a, mem_univ _, ha⟩, rfl⟩, ?_⟩
      rintro ⟨z, ⟨hz, -, hzC⟩, hza⟩
      rw [mem_ofPred_eq, hza] at hz
      rw [mem_preimage, (hφ a).right_unique hz]
      exact hzC
    rw [heq]
    exact (((D.isClosed_setOf_paired D').inter (isClosed_univ.prod hC)).isCompact.image
      continuous_fst).isClosed.preimage continuous_subtype_val
  · exact Subtype.ext ((hφ a).symm.right_unique (he.symm ▸ (hφ a').symm))
  · refine subset_antisymm (range_subset_iff.2 fun a => (hφ a).symm.mem_designSet) fun y hy => ?_
    obtain ⟨x, hx⟩ := exists_paired (D' := D) hy
    exact ⟨⟨x, hx.symm.mem_designSet⟩, (hφ _).right_unique hx.symm⟩

end TopologicalFour.Skyscraper.DesignTree.Design
