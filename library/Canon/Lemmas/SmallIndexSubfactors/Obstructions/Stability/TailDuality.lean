import Canon.Lemmas.SmallIndexSubfactors.Enumeration.AssociativityTest
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.Stability.Propagation

/-!
# Tails on which duality differs do not end

Let two weighted graded graphs with one eigenvalue be stable from an even depth `k` on, matched by
a duality that satisfies associativity, and let all their edges from depth `k` to depth `k + 1`
join vertices of one pair of weights. If the numbers of self-dual vertices of depth `k` that have
an edge up differ in the two graphs, the tails do not end: at every odd depth associativity adds
the counts of the depths below and above to the same total in both graphs, and at the last depth
the counts agree.

## Main results

* `SmallIndexSubfactors.false_of_fixed_card_ne`: such graphs have no bound on the depths.
-/

open Subfactor.Gap

namespace SmallIndexSubfactors

open Enumeration

open Classical in
/-- Summed over the vertices of depth `k + 1` above a stable depth, the paths to a vertex of depth
`k` and back to its dual count the self-dual vertices of depth `k` that have an edge up. -/
theorem sum_paths_below {V : Type*} {G : WGraph V} {d : ℝ} (h : G.IsGraded d) {σ : V → V}
    (hσ : ∀ x, G.depth (σ x) = G.depth x) {k : ℕ} (hs : IsStableDepth G k) :
    ∑ y ∈ G.level (k + 1), ∑ x ∈ G.level k, G.adj y (σ x) * G.adj x y =
      ((G.level k).filter fun x =>
        σ x = x ∧ ∃ y, G.depth y = k + 1 ∧ G.adj x y ≠ 0).card := by
  rw [Finset.sum_comm, Finset.card_filter]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [h.mem_level] at hx
  split_ifs with hc
  · obtain ⟨hfix, y, hy, hxy⟩ := hc
    rw [Finset.sum_eq_single_of_mem y (h.mem_level.2 hy), hfix, h.adj_comm y x,
      (hs x x y y hx hx hy hy hxy hxy).2]
    intro z hz hzy
    refine mul_eq_zero_of_right _ (by_contra fun hne => ?_)
    exact hzy ((hs x x z y hx hx (h.mem_level.1 hz) hy hne hxy).1.1 rfl)
  · refine Finset.sum_eq_zero fun y hy => by_contra fun hne => hc ⟨?_, y, h.mem_level.1 hy,
      right_ne_zero_of_mul hne⟩
    have hσy : G.adj (σ x) y ≠ 0 := by
      rw [h.adj_comm]
      exact left_ne_zero_of_mul hne
    exact (hs (σ x) x y y (by rw [hσ, hx]) hx (h.mem_level.1 hy) (h.mem_level.1 hy) hσy
      (right_ne_zero_of_mul hne)).1.2 rfl

open Classical in
/-- Summed over the vertices of depth `k`, stable above, the paths to a vertex of depth `k + 1`
and back to its dual count the self-dual vertices of depth `k + 1`. -/
theorem sum_paths_above {V : Type*} {G : WGraph V} {d : ℝ} (h : G.IsGraded d) {σ : V → V}
    (hσ : ∀ x, G.depth (σ x) = G.depth x) {k : ℕ} (hs : IsStableDepth G k) :
    ∑ y ∈ G.level k, ∑ x ∈ G.level (k + 1), G.adj y (σ x) * G.adj x y =
      ((G.level (k + 1)).filter fun x => σ x = x).card := by
  rw [Finset.sum_comm, Finset.card_filter]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [h.mem_level] at hx
  split_ifs with hfix
  · obtain ⟨y, hy, hyx⟩ := h.exists_parent x (by omega)
    have hy' : G.depth y = k := by omega
    rw [Finset.sum_eq_single_of_mem y (h.mem_level.2 hy'), hfix, h.adj_comm x y,
      (hs y y x x hy' hy' hx hx hyx hyx).2]
    intro z hz hzy
    refine mul_eq_zero_of_left ?_ _
    rw [hfix]
    exact by_contra fun hne => hzy ((hs z y x x (h.mem_level.1 hz) hy' hx hx hne hyx).1.2 rfl)
  · refine Finset.sum_eq_zero fun y hy => by_contra fun hne => hfix ?_
    have hxy : G.adj y x ≠ 0 := by
      rw [h.adj_comm]
      exact right_ne_zero_of_mul hne
    exact (hs y y (σ x) x (h.mem_level.1 hy) (h.mem_level.1 hy) (by rw [hσ, hx]) hx
      (left_ne_zero_of_mul hne) hxy).1.1 rfl

/-- Above a stable depth a vertex of weight `e` over one of weight `c` has an edge up exactly when
`d e ≠ c`, and then to one vertex, of weight `d e - c`. -/
theorem edge_up_of_stable {V : Type*} {G : WGraph V} {d c e : ℝ} (h : G.IsGraded d) {k : ℕ}
    (hs : IsStableDepth G k) (hs' : IsStableDepth G (k + 1))
    (hu : ∀ v w, G.depth v = k → G.depth w = k + 1 → G.adj v w ≠ 0 → G.wt v = c ∧ G.wt w = e) :
    (∀ v w, G.depth v = k + 1 → G.depth w = k + 2 → G.adj v w ≠ 0 →
      G.wt v = e ∧ G.wt w = d * e - c) ∧
    ((∃ w, G.depth w = k + 2) → d * e - c ≠ 0) ∧
    (∀ v, G.depth v = k + 1 → d * e - c ≠ 0 → ∃ w, G.depth w = k + 2 ∧ G.adj v w ≠ 0) := by
  classical
  have hup : ∀ v, G.depth v = k + 1 → G.up v = d * e - c ∧ G.wt v = e := by
    intro v hv
    obtain ⟨u, hu1, huv⟩ := h.exists_parent v (by omega)
    have hu' : G.depth u = k := by omega
    have hsum : ∑ z ∈ G.level k, (G.adj v z : ℝ) * G.wt z = G.wt u := by
      rw [Finset.sum_eq_single_of_mem u (h.mem_level.2 hu')]
      · rw [h.adj_comm, (hs u u v v hu' hu' hv hv huv huv).2, Nat.cast_one, one_mul]
      · intro z hz hzu
        by_contra hne
        refine hzu ((hs z u v v (h.mem_level.1 hz) hu' hv hv (fun h0 => hne ?_) huv).1.2 rfl)
        rw [h.adj_comm, h0, Nat.cast_zero, zero_mul]
    have heq := h.up_add_sum_level hv
    obtain ⟨h1, h2⟩ := hu u v hu' hv huv
    rw [hsum, h1, h2] at heq
    exact ⟨by linarith, h2⟩
  have hchild : ∀ v w, G.depth v = k + 1 → G.depth w = k + 2 → G.adj v w ≠ 0 →
      G.wt w = d * e - c := by
    intro v w hv hw hvw
    rw [← (hup v hv).1, WGraph.up, hv, Finset.sum_eq_single_of_mem w (h.mem_level.2 hw),
      (hs' v v w w hv hv hw hw hvw hvw).2, Nat.cast_one, one_mul]
    intro z hz hzw
    by_contra hne
    exact hzw ((hs' v v z w hv hv (h.mem_level.1 hz) hw (fun h0 => hne (by
      rw [h0, Nat.cast_zero, zero_mul])) hvw).1.1 rfl)
  refine ⟨fun v w hv hw hvw => ⟨(hup v hv).2, hchild v w hv hw hvw⟩, ?_, fun v hv hne => ?_⟩
  · rintro ⟨w, hw⟩
    obtain ⟨v, hv, hvw⟩ := h.exists_parent w (by omega)
    rw [← hchild v w (by omega) hw hvw]
    exact (h.wt_pos w).ne'
  · by_contra hno
    push Not at hno
    exact hne ((hup v hv).1.symm.trans ((h.up_eq_zero_iff v).2 fun y hy => hno y (by omega)))

variable {V V' : Type*} {G : WGraph V} {G' : WGraph V'} {d : ℝ} {D : DepthMatching G G'}
  {T : V' → V → ℕ}

/-- Associativity between matched vertices of an odd depth `k + 1`, as sums over the depths `k`
and `k + 2`. -/
theorem sum_adj_leftMap_eq (hG : G.IsGraded d) (hG' : G'.IsGraded d) (hT : IsTwist D T) {k : ℕ}
    (hk : Even k) (y : {y // G.depth y = k + 1}) :
    ∑ x ∈ G.level k, G.adj y.1 (D.leftMap x) * G.adj x y.1 +
        ∑ x ∈ G.level (k + 2), G.adj y.1 (D.leftMap x) * G.adj x y.1 =
      ∑ x ∈ G'.level k, G'.adj (D.across (k + 1) hk.add_one y).1 (D.rightMap x) *
          G'.adj x (D.across (k + 1) hk.add_one y).1 +
        ∑ x ∈ G'.level (k + 2), G'.adj (D.across (k + 1) hk.add_one y).1 (D.rightMap x) *
          G'.adj x (D.across (k + 1) hk.add_one y).1 := by
  classical
  set v := (D.across (k + 1) hk.add_one y).1 with hv
  have hvd : G'.depth v = k + 1 := (D.across (k + 1) hk.add_one y).2
  have hyd : G.depth y.1 = k + 1 := y.2
  have hm : D.Matched y.1 v := ⟨k + 1, hk.add_one, y, rfl, rfl⟩
  have hdis : Disjoint (G.level k) (G.level (k + 2)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [hG.mem_level] at hx hx'
    omega
  have hdis' : Disjoint (G'.level k) (G'.level (k + 2)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [hG'.mem_level] at hx hx'
    omega
  rw [← Finset.sum_union hdis, ← Finset.sum_union hdis']
  have hA := hT.assoc v y.1 (G.level k ∪ G.level (k + 2)).toList
    (G'.level k ∪ G'.level (k + 2)).toList (Finset.nodup_toList _) (Finset.nodup_toList _)
    (fun x => by rw [Finset.mem_toList, Finset.mem_union, hG.mem_level, hG.mem_level]; omega)
    (fun x => by rw [Finset.mem_toList, Finset.mem_union, hG'.mem_level, hG'.mem_level]; omega)
  rw [Finset.sum_map_toList, Finset.sum_map_toList] at hA
  refine Eq.trans (Finset.sum_congr rfl fun x hx => ?_)
    (hA.trans (Finset.sum_congr rfl fun x hx => ?_))
  · rw [Finset.mem_union, hG.mem_level, hG.mem_level] at hx
    have he : Even (G.depth x) := by
      rcases hx with hx | hx <;> rw [hx]
      · exact hk
      · exact hk.add even_two
    rw [hT.twist_left y.1 v x hm he (by omega), hG.adj_comm (D.leftMap x)]
  · rw [Finset.mem_union, hG'.mem_level, hG'.mem_level] at hx
    have he : Even (G'.depth x) := by
      rcases hx with hx | hx <;> rw [hx]
      · exact hk
      · exact hk.add even_two
    rw [hT.twist_right y.1 v x hm he (by omega), hG'.adj_comm v x, mul_comm]

open Classical in
/-- Above an even stable depth the self-dual vertices with an edge up of depth `k` and the
self-dual vertices of depth `k + 2` are as many in the two graphs. -/
theorem fixed_card_add_eq (hG : G.IsGraded d) (hG' : G'.IsGraded d) (hT : IsTwist D T) {k : ℕ}
    (hk : Even k) (hs : ∀ l, k ≤ l → IsStableDepth G l)
    (hs' : ∀ l, k ≤ l → IsStableDepth G' l) :
    ((G.level k).filter fun x =>
        D.leftMap x = x ∧ ∃ y, G.depth y = k + 1 ∧ G.adj x y ≠ 0).card +
        ((G.level (k + 2)).filter fun x => D.leftMap x = x).card =
      ((G'.level k).filter fun x =>
        D.rightMap x = x ∧ ∃ y, G'.depth y = k + 1 ∧ G'.adj x y ≠ 0).card +
        ((G'.level (k + 2)).filter fun x => D.rightMap x = x).card := by
  rw [← sum_paths_below hG D.depth_leftMap (hs k le_rfl),
    ← sum_paths_above hG D.depth_leftMap (hs (k + 1) (by omega)),
    ← sum_paths_below hG' D.depth_rightMap (hs' k le_rfl),
    ← sum_paths_above hG' D.depth_rightMap (hs' (k + 1) (by omega)),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_bij (fun y hy => (D.across (k + 1) hk.add_one ⟨y, hG.mem_level.1 hy⟩).1)
    (fun y hy => hG'.mem_level.2 (D.across (k + 1) hk.add_one ⟨y, hG.mem_level.1 hy⟩).2)
    (fun a ha b hb hab => congrArg Subtype.val
      ((D.across (k + 1) hk.add_one).injective (Subtype.ext hab)))
    (fun z hz => ?_) fun y hy => sum_adj_leftMap_eq hG hG' hT hk ⟨y, hG.mem_level.1 hy⟩
  refine ⟨((D.across (k + 1) hk.add_one).symm ⟨z, hG'.mem_level.1 hz⟩).1,
    hG.mem_level.2 ((D.across (k + 1) hk.add_one).symm ⟨z, hG'.mem_level.1 hz⟩).2, ?_⟩
  exact congrArg Subtype.val ((D.across (k + 1) hk.add_one).apply_symm_apply _)

open Classical in
/-- At a last even depth `k + 1`, above a depth all of whose vertices have an edge up, the
self-dual vertices are as many in the two graphs. -/
theorem fixed_card_eq_of_last (hG : G.IsGraded d) (hG' : G'.IsGraded d) (hT : IsTwist D T)
    {k : ℕ} (hk : Odd k) (hs : IsStableDepth G k) (hs' : IsStableDepth G' k)
    (hup : ∀ v, G.depth v = k → ∃ w, G.depth w = k + 1 ∧ G.adj v w ≠ 0)
    (hup' : ∀ v, G'.depth v = k → ∃ w, G'.depth w = k + 1 ∧ G'.adj v w ≠ 0)
    (hend : ∀ w, G.depth w ≠ k + 2) (hend' : ∀ w, G'.depth w ≠ k + 2) :
    ((G.level (k + 1)).filter fun x => D.leftMap x = x).card =
      ((G'.level (k + 1)).filter fun x => D.rightMap x = x).card := by
  -- the vertices of the two graphs are joined through the matching of their parents
  let R : V → V' → Prop := fun w v => ∃ x : {x // G.depth x = k},
    G.adj x.1 w ≠ 0 ∧ G'.adj (D.across k hk x).1 v ≠ 0
  have hRtot : ∀ w, G.depth w = k + 1 → ∃ v, G'.depth v = k + 1 ∧ R w v := by
    intro w hw
    obtain ⟨p, hp, hpw⟩ := hG.exists_parent w (by omega)
    obtain ⟨v, hv, hpv⟩ := hup' (D.across k hk ⟨p, by omega⟩).1 (D.across k hk ⟨p, by omega⟩).2
    exact ⟨v, hv, ⟨p, by omega⟩, hpw, hpv⟩
  have hRtot' : ∀ v, G'.depth v = k + 1 → ∃ w, G.depth w = k + 1 ∧ R w v := by
    intro v hv
    obtain ⟨p, hp, hpv⟩ := hG'.exists_parent v (by omega)
    set x := (D.across k hk).symm ⟨p, by omega⟩ with hx
    obtain ⟨w, hw, hxw⟩ := hup x.1 x.2
    refine ⟨w, hw, x, hxw, ?_⟩
    rw [hx, Equiv.apply_symm_apply]
    exact hpv
  have hRfun : ∀ w v v', G.depth w = k + 1 → G'.depth v = k + 1 → G'.depth v' = k + 1 →
      R w v → R w v' → v = v' := by
    rintro w v v' hw hv hv' ⟨x, hxw, hxv⟩ ⟨x', hxw', hxv'⟩
    obtain rfl : x = x' := Subtype.ext ((hs x.1 x'.1 w w x.2 x'.2 hw hw hxw hxw').1.2 rfl)
    exact (hs' _ _ v v' (D.across k hk x).2 (D.across k hk x).2 hv hv' hxv hxv').1.1 rfl
  have hRinj : ∀ w w' v, G.depth w = k + 1 → G.depth w' = k + 1 → G'.depth v = k + 1 →
      R w v → R w' v → w = w' := by
    rintro w w' v hw hw' hv ⟨x, hxw, hxv⟩ ⟨x', hxw', hxv'⟩
    obtain rfl : x = x' := (D.across k hk).injective (Subtype.ext ((hs' _ _ v v
      (D.across k hk x).2 (D.across k hk x').2 hv hv hxv hxv').1.2 rfl))
    exact (hs x.1 x.1 w w' x.2 x.2 hw hw' hxw hxw').1.1 rfl
  -- associativity carries the duality of one graph to that of the other
  have key : ∀ w v, G.depth w = k + 1 → G'.depth v = k + 1 → R w v →
      R (D.leftMap w) (D.rightMap v) := by
    intro w v hw hv ⟨x, hxw, hxv⟩
    have heven : Even (k + 1) := hk.add_one
    have hA := hT.assoc (D.rightMap v) w (G.level k).toList (G'.level k).toList
      (Finset.nodup_toList _) (Finset.nodup_toList _)
      (fun z => by
        rw [Finset.mem_toList, hG.mem_level, D.depth_rightMap, hv, hw]
        have := hend z
        omega)
      (fun z => by
        rw [Finset.mem_toList, hG'.mem_level, D.depth_rightMap, hv, hw]
        have := hend' z
        omega)
    rw [Finset.sum_map_toList, Finset.sum_map_toList] at hA
    have h1 : T (D.rightMap v) x.1 * G.adj x.1 w ≠ 0 := by
      refine mul_ne_zero ?_ hxw
      rw [hT.twist_right x.1 (D.across k hk x).1 (D.rightMap v) ⟨k, hk, x, rfl, rfl⟩
        (by rw [D.depth_rightMap, hv]; exact heven)
        (Or.inl (by rw [D.depth_rightMap, hv, (D.across k hk x).2])),
        D.rightMap_rightMap v]
      exact hxv
    have hne : ∑ z ∈ G.level k, T (D.rightMap v) z * G.adj z w ≠ 0 := fun h0 =>
      h1 (Finset.sum_eq_zero_iff.1 h0 x.1 (hG.mem_level.2 x.2))
    rw [hA] at hne
    obtain ⟨z, hz, hz0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [hG'.mem_level] at hz
    set x' := (D.across k hk).symm ⟨z, hz⟩ with hx'
    have hxz : (D.across k hk x').1 = z := by rw [hx', Equiv.apply_symm_apply]
    have h2 := right_ne_zero_of_mul hz0
    rw [hT.twist_left x'.1 z w ⟨k, hk, x', rfl, hxz⟩ (by rw [hw]; exact heven)
      (Or.inl (by rw [hw, x'.2])), hG.adj_comm] at h2
    refine ⟨x', h2, ?_⟩
    rw [hxz, hG'.adj_comm]
    exact left_ne_zero_of_mul hz0
  have : Nonempty V' := ⟨G'.base⟩
  choose! f hf using hRtot
  refine Finset.card_bij (fun w _ => f w) (fun w hw => ?_) (fun w hw w' hw' he => ?_)
    fun v hv => ?_
  · rw [Finset.mem_filter, hG.mem_level] at hw
    rw [Finset.mem_filter, hG'.mem_level]
    obtain ⟨hfd, hR⟩ := hf w hw.1
    have h3 := key w (f w) hw.1 hfd hR
    rw [hw.2] at h3
    exact ⟨hfd, hRfun w _ _ hw.1 (by rw [D.depth_rightMap, hfd]) hfd h3 hR⟩
  · rw [Finset.mem_filter, hG.mem_level] at hw hw'
    obtain ⟨hfd, hR⟩ := hf w hw.1
    refine hRinj w w' (f w) hw.1 hw'.1 hfd hR ?_
    rw [he]
    exact (hf w' hw'.1).2
  · rw [Finset.mem_filter, hG'.mem_level] at hv
    obtain ⟨w, hw, hR⟩ := hRtot' v hv.1
    refine ⟨w, ?_, hRfun w _ v hw (hf w hw).1 hv.1 (hf w hw).2 hR⟩
    rw [Finset.mem_filter, hG.mem_level]
    have h3 := key w v hw hv.1 hR
    rw [hv.2] at h3
    exact ⟨hw, hRinj _ w v (by rw [D.depth_leftMap, hw]) hw hv.1 h3 hR⟩

open Classical in
/-- **Tails on which duality differs do not end.** Two graded graphs matched with associativity,
stable from the even depth `k` on, all edges from depth `k` up joining weights `c` and `e`, have
no bound on their depths if the numbers of self-dual vertices of depth `k` with an edge up
differ. -/
theorem false_of_fixed_card_ne (hG : G.IsGraded d) (hG' : G'.IsGraded d) (hT : IsTwist D T)
    {N : ℕ} (hN : ∀ v, G.depth v < N) {k : ℕ} (hk : Even k)
    (hs : ∀ l, k ≤ l → IsStableDepth G l) (hs' : ∀ l, k ≤ l → IsStableDepth G' l) {c e : ℝ}
    (hu : ∀ v w, G.depth v = k → G.depth w = k + 1 → G.adj v w ≠ 0 → G.wt v = c ∧ G.wt w = e)
    (hu' : ∀ v w, G'.depth v = k → G'.depth w = k + 1 → G'.adj v w ≠ 0 →
      G'.wt v = c ∧ G'.wt w = e)
    (hne : ((G.level k).filter fun x =>
        D.leftMap x = x ∧ ∃ y, G.depth y = k + 1 ∧ G.adj x y ≠ 0).card ≠
      ((G'.level k).filter fun x =>
        D.rightMap x = x ∧ ∃ y, G'.depth y = k + 1 ∧ G'.adj x y ≠ 0).card) : False := by
  induction i : N - k using Nat.strong_induction_on generalizing k c e with
  | _ i ih =>
    subst i
    by_cases hkN : N ≤ k + 1
    · -- no vertex of depth `k + 1` in either graph
      have h1 : ∀ y, G.depth y ≠ k + 1 := fun y hy => by
        have := hN y
        omega
      have h2 : ∀ y, G'.depth y ≠ k + 1 := fun y hy =>
        h1 _ ((D.across (k + 1) hk.add_one).symm ⟨y, hy⟩).2
      rw [Finset.filter_false_of_mem (s := G.level k) (fun x _ h => h.2.elim fun y hy => h1 y hy.1),
        Finset.filter_false_of_mem (s := G'.level k)
          (fun x _ h => h.2.elim fun y hy => h2 y hy.1)] at hne
      exact hne rfl
    obtain ⟨hu1, hz1, hc1⟩ := edge_up_of_stable hG (hs k le_rfl) (hs (k + 1) (by omega)) hu
    obtain ⟨hu1', hz1', hc1'⟩ :=
      edge_up_of_stable hG' (hs' k le_rfl) (hs' (k + 1) (by omega)) hu'
    obtain ⟨hu2, hz2, hc2⟩ := edge_up_of_stable hG (hs (k + 1) (by omega))
      (hs (k + 2) (by omega)) hu1
    obtain ⟨hu2', hz2', hc2'⟩ := edge_up_of_stable hG' (hs' (k + 1) (by omega))
      (hs' (k + 2) (by omega)) hu1'
    have hsum := fixed_card_add_eq hG hG' hT hk hs hs'
    by_cases he2 : d * e - c = 0
    · -- depth `k + 1` is the last
      rw [Finset.filter_false_of_mem (s := G.level (k + 2))
          (fun x hx _ => hz1 ⟨x, hG.mem_level.1 hx⟩ he2),
        Finset.filter_false_of_mem (s := G'.level (k + 2))
          (fun x hx _ => hz1' ⟨x, hG'.mem_level.1 hx⟩ he2)] at hsum
      exact hne (by simpa using hsum)
    by_cases he3 : d * (d * e - c) - e = 0
    · -- depth `k + 2` is the last
      rw [fixed_card_eq_of_last hG hG' hT hk.add_one (hs (k + 1) (by omega))
        (hs' (k + 1) (by omega)) (fun v hv => hc1 v hv he2) (fun v hv => hc1' v hv he2)
        (fun w hw => hz2 ⟨w, hw⟩ he3) (fun w hw => hz2' ⟨w, hw⟩ he3)] at hsum
      exact hne (Nat.add_right_cancel hsum)
    refine ih (N - (k + 2)) (by omega) (hk.add even_two) (fun l hl => hs l (by omega))
      (fun l hl => hs' l (by omega)) hu2 hu2' (fun heq => hne ?_) rfl
    rw [Finset.filter_congr (s := G.level (k + 2)) (q := fun x => D.leftMap x = x)
        fun x hx => and_iff_left (hc2 x (hG.mem_level.1 hx) he3),
      Finset.filter_congr (s := G'.level (k + 2)) (q := fun x => D.rightMap x = x)
        fun x hx => and_iff_left (hc2' x (hG'.mem_level.1 hx) he3)] at heq
    rw [heq] at hsum
    exact Nat.add_right_cancel hsum

end SmallIndexSubfactors
