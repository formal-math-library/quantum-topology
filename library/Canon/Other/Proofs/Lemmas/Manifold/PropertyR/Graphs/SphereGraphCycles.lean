import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.SphereGraphCount

/-!
# Cycles in fat-vertex graphs in the sphere

A simple cycle of the graph, with the discs, leaves at most two regions by Euler's count, and the
two sides of each of its arcs are different ones, as the rest of the cycle joins the ends of the
arc. The other arcs and the discs do not separate, so all regions are linked across the arcs.

## Main results

* `Canon.PropertyR.SphereGraph.exists_separation`: a simple cycle has two sides.
* `Canon.PropertyR.SphereGraph.sector_induction`: the regions are linked across the arcs.
-/

noncomputable section

open Set Filter Metric Function
open scoped Topology

namespace Canon.PropertyR.SphereGraph

variable {V D : Type} (G : SphereGraph V D) [Finite V] [Finite D]

theorem sector_flip (d : D) : G.sector (G.flip d) = G.sector (G.rotation.symm d) := by
  conv_rhs => rw [← G.flip_flip d]
  exact G.sector_side _

/-- Two regions next to an arc whose ends a connected set joins lie on different sides. -/
theorem side_ne {e : D} {K : Set Sphere2} (hKc : IsClosed K) (hK : IsPreconnected K)
    (hKX : K ⊆ G.carrierWithout e) (h0 : G.arc e 0 ∈ K) (h1 : G.arc e 1 ∈ K) :
    connectedComponentIn (K ∪ G.arc e '' Icc 0 1)ᶜ (G.sectorPoint e) ≠
      connectedComponentIn (K ∪ G.arc e '' Icc 0 1)ᶜ (G.sectorPoint (G.rotation.symm e)) := by
  intro heq
  set L := G.arc e '' Icc 0 1
  have h : Sphere2.IsChord K (G.arc e) := ⟨hKc, G.continuousOn_arc e, G.injOn_arc e, h0, h1,
    fun t ht hm => G.arc_notMem_carrierWithout ht (hKX hm)⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Sphere2.exists_chord_sides h
  obtain ⟨t, ht, N, hN, hNsub, -⟩ := G.exists_arc_nhds e
  have hN' : N ∩ (G.carrierWithout e)ᶜ ∈ 𝓝 (G.arc e t) := Filter.inter_mem hN
    ((G.isChord_carrierWithout e).isClosed.isOpen_compl.mem_nhds
      (G.arc_notMem_carrierWithout ht))
  have hsub : G.carrierᶜ ⊆ (K ∪ L)ᶜ := compl_subset_compl.2
    (union_subset (hKX.trans (G.carrierWithout_union e ▸ subset_union_left))
      (subset_union_of_subset_right (subset_iUnion (fun d => G.arc d '' Icc 0 1) e) _))
  have key : ∀ x ∈ Sphere2.chordRegion K (G.arc e) \ L,
      connectedComponentIn (K ∪ L)ᶜ x = connectedComponentIn (K ∪ L)ᶜ (G.sectorPoint e) := by
    intro x hx
    obtain ⟨y, ⟨hyN, hyX⟩, hy⟩ := mem_closure_iff_nhds.1 (h.apply_mem_closure hx ht) _ hN'
    have hyc : y ∉ G.carrier := by
      rw [← G.carrierWithout_union e]
      rintro (h' | h')
      exacts [hyX h', connectedComponentIn_subset _ _ hy (Or.inr h')]
    rw [connectedComponentIn_eq hy]
    rcases hNsub ⟨hyN, hyc⟩ with h' | h'
    · exact (connectedComponentIn_eq (connectedComponentIn_mono _ hsub h')).symm
    · rw [heq]
      exact (connectedComponentIn_eq (connectedComponentIn_mono _ hsub h')).symm
  exact h.sides_ne hKc hK subset_rfl h0 h1 ha hab ((key a ha).trans (key b hb).symm)

variable {p : ℕ} [NeZero p] {d : ZMod p → D}

/-- The discs and arcs of some steps of a cycle. -/
private def chain (d : ZMod p → D) (a : ZMod p) : ℕ → Set Sphere2
  | 0 => G.chart (G.base (d a)) '' closedBall 0 1
  | n + 1 => chain d a n ∪ G.arc (d (a + n)) '' Icc 0 1 ∪
      G.chart (G.base (d (a + (n + 1 : ℕ)))) '' closedBall 0 1

omit [NeZero p] [Finite V] [Finite D] in
private theorem chain_spec (hnext : ∀ i, G.base (G.flip (d i)) = G.base (d (i + 1))) (a : ZMod p) :
    ∀ n, IsClosed (G.chain d a n) ∧ IsPreconnected (G.chain d a n) ∧
      G.chart (G.base (d a)) '' closedBall 0 1 ⊆ G.chain d a n ∧
      G.chart (G.base (d (a + n))) '' closedBall 0 1 ⊆ G.chain d a n := by
  have hc : ∀ v, IsClosed (G.chart v '' closedBall 0 1) ∧
      IsPreconnected (G.chart v '' closedBall 0 1) := fun v =>
    have hv := (G.continuousOn_chart v).mono closedBall_subset_ball
    ⟨((isCompact_closedBall _ _).image_of_continuousOn hv).isClosed,
      (convex_closedBall (0 : ℂ) 1).isPreconnected.image _ hv⟩
  intro n
  induction n with
  | zero => exact ⟨(hc _).1, (hc _).2, subset_rfl, by rw [Nat.cast_zero, add_zero]; rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨(h1.union (isCompact_Icc.image_of_continuousOn (G.continuousOn_arc _)).isClosed).union
      (hc _).1, ?_, h3.trans (subset_union_of_subset_left subset_union_left _), subset_union_right⟩
    refine IsPreconnected.union (G.arc (d (a + n)) 1) (Or.inr ⟨1, by simp, rfl⟩) ?_
      (IsPreconnected.union (G.arc (d (a + n)) 0) (h4 ?_) ⟨0, by simp, rfl⟩ h2
        (isPreconnected_Icc.image _ (G.continuousOn_arc _))) (hc _).2
    · refine ⟨G.point (G.flip (d (a + n))), by simp [G.norm_point], ?_⟩
      rw [G.arc_one, hnext, Nat.cast_succ, add_assoc]
    · exact ⟨_, by simp [G.norm_point], (G.arc_zero _).symm⟩

omit [Finite V] [Finite D] [NeZero p] in
private theorem chain_subset {a : ZMod p} {F : Set Sphere2}
    (hdisc : ∀ v, G.chart v '' closedBall 0 1 ⊆ F) :
    ∀ {n}, (∀ k < n, G.arc (d (a + (k : ℕ))) '' Icc 0 1 ⊆ F) → G.chain d a n ⊆ F
  | 0, _ => hdisc _
  | _ + 1, h => union_subset (union_subset (chain_subset hdisc fun k hk => h k (by omega))
      (h _ (by omega))) (hdisc _)

/-- **A simple cycle has two sides**, which switch exactly across its arcs. -/
theorem exists_separation (hinj : Injective fun i => G.base (d i))
    (hnext : ∀ i, G.base (G.flip (d i)) = G.base (d (i + 1)))
    (hne : ∀ i, G.flip (d i) ≠ d (i + 1)) :
    ∃ h : Set Sphere2 → Bool, ∀ e, h (G.sector e) ≠ h (G.sector (G.rotation.symm e)) ↔
      ∃ i, e = d i ∨ e = G.flip (d i) := by
  classical
  have := Fintype.ofFinite V
  have hA : ∀ e ∈ range d, G.flip e ∉ range d := by
    rintro _ ⟨i, rfl⟩ ⟨k, hk⟩
    refine hne i ?_
    rw [← hk]
    exact congrArg d (hinj (show G.base (d k) = G.base (d (i + 1)) by rw [hk, hnext]))
  set T := G.toArcSystem (range d) hA
  have : Fintype (range d) := Fintype.ofFinite _
  obtain ⟨f, S, hS, hf, -, hcount, -⟩ := T.exists_count Finset.univ
  set X := T.carrier Finset.univ
  -- there are at most two regions
  have hS2 : S.card ≤ 2 := by
    have hstep : ∀ i, f (G.base (d (i + 1))) = f (G.base (d i)) := fun i => by
      rw [← hnext]; exact (hf ⟨d i, i, rfl⟩ (Finset.mem_univ _)).symm
    have hconst : ∀ i, f (G.base (d i)) = f (G.base (d 0)) := fun i => by
      rw [← ZMod.natCast_zmod_val i]
      induction i.val with
      | zero => rw [Nat.cast_zero]
      | succ n ih => rw [Nat.cast_succ, hstep, ih]
    set B : Finset V := Finset.univ.image fun i => G.base (d i)
    have hB : B.card = p := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]
    have hC : (Finset.univ.image f).card ≤ 1 + Bᶜ.card := by
      refine (Finset.card_le_card (t := insert (f (G.base (d 0))) (Bᶜ.image f)) ?_).trans ?_
      · intro y hy
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hy
        by_cases hv : v ∈ B
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
          exact hconst i ▸ Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_compl.2 hv))
      · have := Finset.card_insert_le (f (G.base (d 0))) (Bᶜ.image f)
        have := Finset.card_image_le (f := f) (s := Bᶜ)
        omega
    have hp : (Finset.univ : Finset (range d)).card = p := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_range_of_injective
        (fun a b h => hinj (congrArg G.base h)), Nat.card_zmod]
    have := B.card_add_card_compl
    omega
  have hXc : X ⊆ G.carrier := union_subset subset_union_left
    (iUnion₂_subset fun e _ => subset_union_of_subset_right
      (subset_iUnion (fun d => G.arc d '' Icc 0 1) e.1) _)
  let comp : D → Set Sphere2 := fun e => connectedComponentIn Xᶜ (G.sectorPoint e)
  have hcomp : ∀ e, G.sector e ⊆ comp e := fun e =>
    connectedComponentIn_mono _ (compl_subset_compl.2 hXc)
  have hcompS : ∀ e, comp e ∈ S := fun e => by
    rw [← Finset.mem_coe, hS]
    exact ⟨_, fun h => G.sectorPoint_notMem e (hXc h), rfl⟩
  have heq : ∀ e, G.sector e ⊆ comp (d 0) ↔ comp e = comp (d 0) := fun e =>
    ⟨fun h => (connectedComponentIn_eq (h (G.sectorPoint_mem_sector e))).symm,
      fun h => h ▸ hcomp e⟩
  refine ⟨fun R => decide (R ⊆ comp (d 0)), fun e => ?_⟩
  simp only [ne_eq, decide_eq_decide, heq]
  by_cases he : ∃ i, e = d i ∨ e = G.flip (d i)
  · refine iff_of_true (fun h => ?_) he
    obtain ⟨j, hj⟩ := he
    -- the two sides differ
    have hne' : comp e ≠ comp (G.rotation.symm e) := by
      have main : comp (d j) ≠ comp (G.rotation.symm (d j)) := by
        set a := j + 1
        obtain ⟨hKc, hK, hKa, hKb⟩ := G.chain_spec hnext a (p - 1)
        have hlast : a + ((p - 1 : ℕ) : ZMod p) = j := by
          rw [Nat.cast_sub (NeZero.one_le (n := p)), ZMod.natCast_self]
          simp [a]
        rw [hlast] at hKb
        have hKX : G.chain d a (p - 1) ⊆ G.carrierWithout (d j) ∩ X := by
          refine G.chain_subset (fun v => subset_inter
            (subset_union_of_subset_left (subset_iUnion (fun v => G.chart v '' closedBall 0 1) v) _)
            (subset_union_of_subset_left (subset_iUnion T.piece v) _)) fun k hk => ?_
          refine subset_inter (subset_union_of_subset_right ?_ _) (fun x hx => Or.inr
            (mem_biUnion (x := (⟨_, mem_range_self (a + (k : ℕ))⟩ : range d))
              (Finset.mem_univ _) hx))
          have hak : a + (k : ZMod p) ≠ j := fun h => by
            have h0 : ((k + 1 : ℕ) : ZMod p) = 0 := by
              push_cast; linear_combination h
            have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h0)
            omega
          refine subset_biUnion_of_mem (u := fun e => G.arc e '' Icc 0 1) ⟨fun h => ?_, fun h => ?_⟩
          · exact hak (hinj (congrArg G.base h))
          · exact hA (d j) ⟨j, rfl⟩ ⟨_, h⟩
        intro heq'
        have hsub : G.chain d a (p - 1) ∪ G.arc (d j) '' Icc 0 1 ⊆ X :=
          union_subset (hKX.trans inter_subset_right) fun x hx => Or.inr
            (mem_biUnion (x := (⟨_, mem_range_self j⟩ : range d)) (Finset.mem_univ _) hx)
        refine G.side_ne hKc hK (hKX.trans inter_subset_left) (hKb ?_) (hKa ?_) ?_
        · exact ⟨_, by simp [G.norm_point], (G.arc_zero _).symm⟩
        · refine ⟨G.point (G.flip (d j)), by simp [G.norm_point], ?_⟩
          rw [G.arc_one, hnext]
        · have hmem : G.sectorPoint (G.rotation.symm (d j)) ∈ comp (d j) := by
            rw [heq']; exact hcomp _ (G.sectorPoint_mem_sector _)
          exact connectedComponentIn_eq
            (connectedComponentIn_mono _ (compl_subset_compl.2 hsub) hmem)
      rcases hj with rfl | rfl
      · exact main
      · intro h'
        have e1 : comp (G.flip (d j)) = comp (G.rotation.symm (d j)) := by
          refine connectedComponentIn_eq (hcomp _ ?_)
          rw [G.sector_flip]; exact G.sectorPoint_mem_sector _
        have e2 : comp (G.rotation.symm (G.flip (d j))) = comp (d j) := by
          refine connectedComponentIn_eq (hcomp _ ?_)
          rw [← G.sector_side]; exact G.sectorPoint_mem_sector _
        exact main (e2.symm.trans (h'.symm.trans e1))
    by_cases h1 : comp e = comp (d 0)
    · exact hne' (h1.trans (h.1 h1).symm)
    · refine absurd hS2 (not_le.2 (Finset.two_lt_card.2 ⟨comp (d 0), hcompS _, comp e, hcompS _,
        comp (G.rotation.symm e), hcompS _, Ne.symm h1, fun h2 => h1 (h.2 h2.symm), hne'⟩))
  · refine iff_of_false (not_not_intro ?_) he
    push Not at he
    have hm : G.arc e (1 / 2) ∈ Xᶜ := by
      rintro (h | h)
      · obtain ⟨v, hv⟩ := mem_iUnion.1 h
        exact (G.eq_of_arc_mem (by norm_num)).1 v hv
      · obtain ⟨⟨_, i, rfl⟩, -, u, hu, h⟩ := mem_iUnion₂.1 h
        rcases (G.eq_of_arc_mem (by norm_num)).2 _ u hu h with ⟨h, -⟩ | ⟨h, -⟩
        · exact (he i).1 h.symm
        · exact (he i).2 ((G.flip_flip e).symm.trans (congrArg G.flip h.symm))
    have key : ∀ c, G.arc e (1 / 2) ∈ closure (G.sector c) →
        comp c = connectedComponentIn Xᶜ (G.arc e (1 / 2)) := fun c hc =>
      connectedComponentIn_eq (closure_connectedComponentIn_inter_subset_of_isOpen
        (T.isClosed_carrier Finset.univ).isOpen_compl _ ⟨closure_mono (hcomp c) hc, hm⟩)
    obtain ⟨h1, h2, -⟩ := G.arc_mem_closure (d := e) (t := 1 / 2) (by norm_num)
    rw [key e h1, key _ h2]

/-- What agrees on the two sides of every arc agrees on all regions. -/
theorem sector_induction [Nonempty V] (hbase : Surjective G.base) {Q : Set Sphere2 → Prop}
    (h : ∀ e, Q (G.sector e) ↔ Q (G.sector (G.rotation.symm e))) {a : D} (ha : Q (G.sector a))
    (b : D) : Q (G.sector b) := by
  by_contra hb
  set W := (⋃ v, G.chart v '' closedBall 0 1)ᶜ
  have hcl : ∀ q : D → Prop, IsClosed (⋃ e ∈ {e | q e}, closure (G.sector e)) := fun q =>
    (Set.toFinite _).isClosed_biUnion fun _ _ => isClosed_closure
  have hin : ∀ c, G.sectorPoint c ∈ W ∩ closure (G.sector c) := fun c =>
    ⟨fun h => G.sectorPoint_notMem c (Or.inl h), subset_closure (G.sectorPoint_mem_sector c)⟩
  obtain ⟨z, hzW, hz₁, hz₂⟩ := isPreconnected_closed_iff.1 G.isPreconnected_compl_discs _ _
    (hcl fun e => Q (G.sector e)) (hcl fun e => ¬ Q (G.sector e))
    (fun z hz => by
      obtain ⟨c, hc⟩ : ∃ c, z ∈ closure (G.sector c) := by
        by_cases hzc : z ∈ G.carrier
        · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 (hzc.resolve_left hz)
          refine ⟨e, (G.arc_mem_closure ⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩).1⟩ <;> intro h' <;>
            refine hz (mem_iUnion.2 ?_)
          · exact ⟨_, G.point e, by simp [G.norm_point], by rw [← h', G.arc_zero]⟩
          · exact ⟨_, G.point (G.flip e), by simp [G.norm_point], by rw [h', G.arc_one]⟩
        · obtain ⟨c, hc⟩ := G.exists_sector_eq hbase hzc
          exact ⟨c, subset_closure (hc ▸ mem_connectedComponentIn hzc)⟩
      by_cases hq : Q (G.sector c)
      · exact Or.inl (mem_biUnion (show c ∈ {e | Q (G.sector e)} from hq) hc)
      · exact Or.inr (mem_biUnion (show c ∈ {e | ¬ Q (G.sector e)} from hq) hc))
    ⟨_, (hin a).1, mem_biUnion (show a ∈ {e | Q (G.sector e)} from ha) (hin a).2⟩
    ⟨_, (hin b).1, mem_biUnion (show b ∈ {e | ¬ Q (G.sector e)} from hb) (hin b).2⟩
  obtain ⟨c₁, hc₁, hzc₁⟩ := mem_iUnion₂.1 hz₁
  obtain ⟨c₂, hc₂, hzc₂⟩ := mem_iUnion₂.1 hz₂
  by_cases hzc : z ∈ G.carrier
  · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 (hzc.resolve_left hzW)
    have ht' : t ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩ <;> intro h' <;> refine hzW (mem_iUnion.2 ?_)
      · exact ⟨_, G.point e, by simp [G.norm_point], by rw [← h', G.arc_zero]⟩
      · exact ⟨_, G.point (G.flip e), by simp [G.norm_point], by rw [h', G.arc_one]⟩
    have key : ∀ c, G.arc e t ∈ closure (G.sector c) → (Q (G.sector c) ↔ Q (G.sector e)) := by
      intro c hc
      have hs : ∀ x, G.sectorPoint c ∈ G.sector x → G.sector c = G.sector x := fun x hx =>
        (connectedComponentIn_eq hx).symm
      rcases (G.arc_mem_closure ht').2.2 _ (G.sectorPoint_notMem c) hc with h' | h' <;>
        rw [hs _ h']
      exact (h e).symm
    exact hc₂ ((key c₂ hzc₂).2 ((key c₁ hzc₁).1 hc₁))
  · have key : ∀ c, z ∈ closure (G.sector c) → G.sector c = connectedComponentIn G.carrierᶜ z :=
      fun c hc => connectedComponentIn_eq (closure_connectedComponentIn_inter_subset_of_isOpen
        G.isClosed_carrier.isOpen_compl _ ⟨hc, hzc⟩)
    exact hc₂ (key c₂ hzc₂ ▸ key c₁ hzc₁ ▸ hc₁)

end Canon.PropertyR.SphereGraph

end
