import Canon.Lemmas.WFoam.FlowPairing

/-!
# The linking pairing under the congruences of w-tangled foams

The pairing of two flows modulo two (`WFoamB.FlowPairing.pairing`) is kept by every operation of
w-tangled foams, because every flow on the result comes from a flow on the input with the same
weights: at a wiring the joined edges get the common value, at an unzip the edge gets the sum of
the values of its two copies, and at a deletion the long strand gets the value zero. So it is an
invariant of the classes of `wTF` and of `wTFo`.

## Main results

* `WFoamB.FlowPairing.pairing_eq_of_mk_eq`: diagrams of one class of `wTF` have the same pairing
  of every two flows.
* `WFoamB.FlowPairing.pairing_eq_of_mk_eq_orientable`: the same for `wTFo`.
-/

namespace WFoamB

namespace FlowPairing

open Diagram SKTG.Parity

variable {σ : Type}

/-! ### The general rules -/

/-- Two functions with the same values at the starts of the edges give the same weights. -/
theorem weigh_congr_ends {d : Diagram σ} {k k' : End → ZMod 2}
    (h : ∀ p ∈ pairs d, k p.1 = k' p.1) (φ : Mark → ZMod 2) :
    weigh k 0 d φ = weigh k' 0 d φ := by
  rw [weigh_zero, weigh_zero]
  exact total_strandsVals_congr φ fun s hs => h (s.1, s.2.2) (List.mem_map.2 ⟨s, hs, rfl⟩)

/-- A function on the ends that extends a flow on the diagram with two edges joined at `ε`. -/
theorem exists_lift_fuse {V : ℕ → Prop} {ε : End} (hV : ∀ v, V v → ∀ l, End.leg v l ≠ ε)
    {d : Diagram σ} (hs : d.starts.Nodup) (ht : d.stops.Nodup) {x y : Strand}
    (hx : d.strandInto ε = some x) (hy : d.strandFrom ε = some y) {k : End → ZMod 2}
    (hk : IsFlow V (Diagram.fuse ε d) k) :
    IsFlow V d (setAt k ε (if x.1 = ε then 0 else k x.1)) ∧
      ∀ φ, weigh k 0 (Diagram.fuse ε d) φ =
        weigh (setAt k ε (if x.1 = ε then 0 else k x.1)) 0 d φ := by
  obtain ⟨h1, h2⟩ := (exists_flow_of_fuse hV hs ht hx hy k 0).1 hk
  refine ⟨h1, fun φ => (h2 φ).trans ?_⟩
  by_cases he : x.1 = ε
  · rw [if_pos he, if_pos he, if_pos he]
    rfl
  · rw [if_neg he, if_neg he, if_neg he]

/-- Joining at an end that is not a cap keeps agreement. -/
theorem Agrees.fuse {V : ℕ → Prop} {a b : Diagram σ} (h : Agrees V a b) (hs : a.starts.Nodup)
    (ht : a.stops.Nodup) {ε : End} (hV : ∀ v, V v → ∀ l, End.leg v l ≠ ε)
    (hε : ∀ c, End.cap c ≠ ε) : Agrees V (Diagram.fuse ε a) (Diagram.fuse ε b) := by
  obtain ⟨hs', ht'⟩ := nodup_of_pairs_perm h.1 hs ht
  cases hx : a.strandInto ε with
  | none =>
    have hb : b.strandInto ε = none := by
      cases hb : b.strandInto ε with
      | none => rfl
      | some x =>
        obtain ⟨z, hz, -⟩ := strandInto_of_pairs_perm h.1.symm ht hb
        rw [hx] at hz
        cases hz
    rw [fuse_of_strandInto_eq_none hx, fuse_of_strandInto_eq_none hb]
    exact h
  | some x =>
    cases hy : a.strandFrom ε with
    | none =>
      have hb : b.strandFrom ε = none := by
        cases hb : b.strandFrom ε with
        | none => rfl
        | some y =>
          obtain ⟨z, hz, -⟩ := strandFrom_of_pairs_perm h.1.symm hs hb
          rw [hy] at hz
          cases hz
      rw [fuse_of_strandFrom_eq_none hy, fuse_of_strandFrom_eq_none hb]
      exact h
    | some y =>
      obtain ⟨x', hx', ex⟩ := strandInto_of_pairs_perm h.1 ht' hx
      obtain ⟨y', hy', -, ey⟩ := strandFrom_of_pairs_perm h.1 hs' hy
      obtain ⟨-, ha1, ha2⟩ := exists_flow_of_fuse hV hs ht hx hy (fun _ => 0) (fun _ => 0)
      obtain ⟨-, hb1, hb2⟩ := exists_flow_of_fuse hV hs' ht' hx' hy' (fun _ => 0) (fun _ => 0)
      rw [ex] at hb1 hb2
      rw [ey] at hb2
      have key : (pairs (Diagram.fuse ε b)).Perm (pairs (Diagram.fuse ε a)) := by
        by_cases he : x.1 = ε
        · exact (((hb1 he).1.symm.trans h.1).trans (ha1 he).1).cons_inv
        · rw [(ha2 he).2.1, (hb2 he).2.1]
          exact ((((hb2 he).1.symm.trans h.1).trans (ha2 he).1).cons_inv.cons_inv).cons _
      refine ⟨key, fun f g hf hg hc => ?_⟩
      obtain ⟨hf₀, wf⟩ := exists_lift_fuse hV hs ht hx hy hf
      obtain ⟨hg₀, wg⟩ := exists_lift_fuse hV hs ht hx hy hg
      obtain ⟨-, wf'⟩ := exists_lift_fuse hV hs' ht' hx' hy' (hf.congr key)
      obtain ⟨-, wg'⟩ := exists_lift_fuse hV hs' ht' hx' hy' (hg.congr key)
      rw [ex] at wf' wg'
      rw [pairing_congr (fun φ _ => wf φ) (fun φ _ => wg φ),
        pairing_congr (fun φ _ => wf' φ) (fun φ _ => wg' φ)]
      exact h.2 _ _ hf₀ hg₀ fun c => (setAt_of_ne (hε c)).trans (hc c)

/-- Joining at several ends keeps agreement. -/
theorem Agrees.foldr_fuse {V : ℕ → Prop} {a b : Diagram σ} (h : Agrees V a b)
    (hs : a.starts.Nodup) (ht : a.stops.Nodup) : ∀ εs : List End,
    (∀ ε ∈ εs, (∀ v, V v → ∀ l, End.leg v l ≠ ε) ∧ ∀ c, End.cap c ≠ ε) →
    Agrees V (εs.foldr Diagram.fuse a) (εs.foldr Diagram.fuse b)
  | [], _ => h
  | ε :: εs, hh =>
    (Agrees.foldr_fuse h hs ht εs fun e he => hh e (List.mem_cons_of_mem _ he)).fuse
      (nodup_foldr_fuse εs hs ht).1 (nodup_foldr_fuse εs hs ht).2
      (hh ε List.mem_cons_self).1 (hh ε List.mem_cons_self).2

/-- Renaming the ends other than the caps keeps agreement. -/
theorem Agrees.mapEnds {V V' : ℕ → Prop} {a b : Diagram σ} (h : Agrees V a b) (e : End → End)
    (hV : ∀ v, V v → ∃ v', V' v' ∧ ∀ l, e (End.leg v l) = End.leg v' l)
    (hc : ∀ c, e (End.cap c) = End.cap c) : Agrees V' (a.mapEnds e) (b.mapEnds e) := by
  refine ⟨by rw [pairs_mapEnds, pairs_mapEnds]; exact h.1.map _, fun f g hf hg h0 => ?_⟩
  have hflow : ∀ k, IsFlow V' (a.mapEnds e) k → IsFlow V a (k ∘ e) := fun k hk =>
    ⟨fun p hp => hk.1 (e p.1, e p.2) (by rw [pairs_mapEnds]; exact List.mem_map.2 ⟨p, hp, rfl⟩),
      fun v hv => by
        obtain ⟨v', hv', he⟩ := hV v hv
        simpa [Function.comp_apply, he] using hk.2 v' hv'⟩
  rw [pairing_mapEnds, pairing_mapEnds]
  exact h.2 _ _ (hflow f hf) (hflow g hg) fun c => by rw [Function.comp_apply, hc, h0]

theorem pairs_setEnds (d : Diagram σ) (n : ℕ) : pairs (d.setEnds n) = pairs d :=
  rfl

theorem pairing_setEnds (f h : End → ZMod 2) (d : Diagram σ) (n : ℕ) :
    pairing f h (d.setEnds n) = pairing f h d :=
  rfl

/-- Changing the types of the vertices keeps agreement. -/
theorem Agrees.setVertices {V : ℕ → Prop} {a b : Diagram σ} (h : Agrees V a b)
    (vs ws : List Bool) : Agrees V (a.setVertices vs) (b.setVertices ws) :=
  ⟨h.1, h.2⟩

theorem Agrees.compact {V : ℕ → Prop} {a b : Diagram σ} (h : Agrees V a b) :
    Agrees V (Diagram.compact a) (Diagram.compact b) :=
  ⟨by rw [pairs_compact, pairs_compact]; exact h.1, fun f g hf hg hc => by
    rw [pairing_compact, pairing_compact]
    exact h.2 f g (hf.congr (by rw [pairs_compact])) (hg.congr (by rw [pairs_compact])) hc⟩

/-! ### Disjoint unions and wiring diagrams -/

/-- Valid diagrams with the same edges and parities that agree on all pairs of flows. -/
structure Linked (a b : Diagram σ) : Prop where
  valid : a.Valid
  valid' : b.Valid
  parity : ParityEq a b
  agree : Agrees (vertexSet a) a b

theorem Linked.refl {a : Diagram σ} (h : a.Valid) : Linked a a :=
  ⟨h, h, ParityEq.refl a, Agrees.refl _ a⟩

theorem vertexSet_eq {a b : Diagram σ} (h : a.vertices.length = b.vertices.length) :
    vertexSet a = vertexSet b :=
  funext fun v => by rw [vertexSet, vertexSet, h]

theorem Linked.symm {a b : Diagram σ} (h : Linked a b) : Linked b a :=
  ⟨h.valid', h.valid, h.parity.symm, vertexSet_eq h.parity.2.1 ▸ h.agree.symm⟩

theorem Linked.trans {a b c : Diagram σ} (h : Linked a b) (h' : Linked b c) : Linked a c :=
  ⟨h.valid, h'.valid', h.parity.trans h'.parity,
    h.agree.trans ((vertexSet_eq h.parity.2.1).symm ▸ h'.agree)⟩

theorem Linked.juxt {T T' S S' : Diagram σ} (hT : Linked T T') (hS : Linked S S') :
    Linked (Diagram.juxt T S) (Diagram.juxt T' S') := by
  refine ⟨hT.valid.juxt hS.valid, hT.valid'.juxt hS.valid',
    ParityEq.juxt hT.valid.1 hT.valid'.1 hT.parity hS.parity, ?_⟩
  have he : shift T' = shift T := by
    unfold shift
    rw [hT.parity.1, hT.parity.2.1, hT.parity.2.2.1]
  refine ⟨?_, fun f g hf hg hc => ?_⟩
  · rw [pairs_juxt, pairs_juxt, he]
    exact hT.agree.1.append (hS.agree.1.map _)
  · have hlen : (Diagram.juxt T S).vertices.length = T.vertices.length + S.vertices.length :=
      List.length_append
    have hl : ∀ k, IsFlow (vertexSet (Diagram.juxt T S)) (Diagram.juxt T S) k →
        IsFlow (vertexSet T) T k ∧ IsFlow (vertexSet S) S (k ∘ shift T) := fun k hk =>
      ⟨⟨fun p hp => hk.1 p (by rw [pairs_juxt]; exact List.mem_append_left _ hp),
          fun v hv => hk.2 v (show v < _ by rw [hlen]; exact Nat.lt_add_right _ hv)⟩,
        ⟨fun p hp => hk.1 (shift T p.1, shift T p.2) (by
            rw [pairs_juxt]
            exact List.mem_append_right _ (List.mem_map.2 ⟨p, hp, rfl⟩)),
          fun v hv => hk.2 (v + T.vertices.length) (show _ < _ by rw [hlen]; exact
            (by have : v < S.vertices.length := hv; omega))⟩⟩
    rw [pairing_juxt hT.valid, pairing_juxt hT.valid', he,
      hT.agree.2 f g (hl f hf).1 (hl g hg).1 hc,
      hS.agree.2 _ _ (hl f hf).2 (hl g hg).2 fun c => hc (c + T.caps)]

theorem Linked.contract {a b : Diagram σ} (h : Linked a b) (i j : ℕ) :
    Linked (Diagram.contract i j a) (Diagram.contract i j b) := by
  refine ⟨h.valid.contract i j, h.valid'.contract i j,
    ParityEq.contract h.valid.1 h.valid'.1 h.parity i j, ?_⟩
  by_cases hc : i < a.ends ∧ j < a.ends ∧ i ≠ j ∧
      a.isOut (End.tangle i) ≠ a.isOut (End.tangle j)
  · have hc' : i < b.ends ∧ j < b.ends ∧ i ≠ j ∧
        b.isOut (End.tangle i) ≠ b.isOut (End.tangle j) := by
      rw [← h.parity.1, ← h.parity.isOut_eq, ← h.parity.isOut_eq]
      exact hc
    obtain ⟨n1, n2⟩ := HasSkeleton.nodup_mapEnds_ite h.valid.1 hc.1 hc.2.1 hc.2.2.2
    have hv : vertexSet (Diagram.contract i j a) = vertexSet a :=
      vertexSet_eq (by rw [contract_of hc]; exact congrArg List.length (vertices_fuse _ _))
    rw [hv, contract_of hc, contract_of hc']
    have h1 := h.agree.mapEnds (V' := vertexSet a)
      (End.map (fun k => if k = j then i else k) id id)
      (fun v hv => ⟨v, hv, fun _ => rfl⟩) fun _ => rfl
    exact (h1.fuse n1 n2 (ε := End.tangle i) (fun _ _ _ e => by cases e)
      fun _ e => by cases e).mapEnds _ (fun v hv => ⟨v, hv, fun _ => rfl⟩) fun _ => rfl
  · have hc' : ¬(i < b.ends ∧ j < b.ends ∧ i ≠ j ∧
        b.isOut (End.tangle i) ≠ b.isOut (End.tangle j)) := by
      rw [← h.parity.1, ← h.parity.isOut_eq, ← h.parity.isOut_eq]
      exact hc
    rw [contract_of_not hc, contract_of_not hc']
    exact h.agree

theorem Linked.contractLast (n : ℕ) : ∀ (m : ℕ) {a b : Diagram σ}, Linked a b →
    Linked (Diagram.contractLast n m a) (Diagram.contractLast n m b)
  | 0, _, _, h => h
  | m + 1, _, _, h => Linked.contractLast n m (h.contract _ _)

theorem Linked.rewire {ins : List (List Bool)} {out : List Bool} (D : WiringDiagram ins out)
    {a b : Diagram σ} (h : Linked a b) :
    Linked (Diagram.rewire D a) (Diagram.rewire D b) := by
  unfold Diagram.rewire
  rw [← h.parity.boundary_eq]
  split_ifs
  · exact ((Linked.refl (valid_ofWiring D)).juxt h).contractLast _ _
  · exact h

/-! ### Orientation switches, wenjugation, deletions -/

theorem weigh_switchEdge {d : Diagram Bool} {ε : End} {s : Strand}
    (hs : d.strandAt ε = some s) {k : End → ZMod 2} (hk : k s.1 = k s.2.2)
    (φ : Mark → ZMod 2) : weigh k 0 (switchEdge ε d) φ = weigh k 0 d φ := by
  unfold switchEdge Diagram.switch
  rw [hs, weigh_zero, weigh_zero]
  simp only [total, strandsVals, setStrands, setChords, strands_mk, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  simp only [Function.comp_apply]
  split_ifs with h
  · subst h
    rw [← hk, wordSum_perm φ (List.reverse_perm _)]
  · rfl

theorem agrees_switchEdge {a b : Diagram Bool} (h : Linked a b) (ε : End) :
    Agrees (vertexSet (switchEdge ε a)) (switchEdge ε a) (switchEdge ε b) := by
  cases hs : a.strandAt ε with
  | none =>
    have hs' := strandAt_eq_none h.agree.1 h.valid.1 hs
    unfold switchEdge Diagram.switch
    rw [hs, hs']
    exact h.agree
  | some s =>
    obtain ⟨s', hs', e1, e2⟩ := strandAt_of_pairs_perm h.agree.1 h.valid'.1 hs
    have hp : ∀ {d : Diagram Bool} {t : Strand}, d.HasSkeleton → d.strandAt ε = some t →
        pairs (switchEdge ε d) =
          (pairs d).map (fun p => if p = (t.1, t.2.2) then p.swap else p) := by
      intro d t hd ht
      have htm : t ∈ d.strands := List.mem_of_find?_eq_some ht
      unfold switchEdge Diagram.switch
      rw [ht]
      simp only [pairs, setStrands, setChords, strands_mk, List.map_map]
      refine List.map_congr_left fun u hu => ?_
      simp only [Function.comp_apply]
      by_cases h : u = t
      · subst h
        simp
      · rw [if_neg h, if_neg fun e => h (SKTG.eq_of_at hd hu htm (Or.inl (Prod.mk.inj e).1)
          (Or.inl rfl))]
    have hva : vertexSet (switchEdge ε a) = vertexSet a := by
      refine vertexSet_eq ?_
      unfold switchEdge Diagram.switch
      rw [hs]
      rfl
    refine ⟨?_, fun f g hf hg hc => ?_⟩
    · rw [hp h.valid.1 hs, hp h.valid'.1 hs', e1, e2]
      exact h.agree.1.map _
    · have hl : ∀ k, IsFlow (vertexSet (switchEdge ε a)) (switchEdge ε a) k →
          IsFlow (vertexSet a) a k := fun k hk => by
        refine ⟨fun q hq => ?_, fun u hu => hk.2 u (hva.symm ▸ hu)⟩
        have := hk.1 _ (by rw [hp h.valid.1 hs]; exact List.mem_map.2 ⟨q, hq, rfl⟩)
        split_ifs at this
        · exact this.symm
        · exact this
      have ef := (hl f hf).eq (List.mem_of_find?_eq_some hs)
      have eg := (hl g hg).eq (List.mem_of_find?_eq_some hs)
      rw [pairing_congr (fun φ _ => weigh_switchEdge hs ef φ)
          (fun φ _ => weigh_switchEdge hs eg φ),
        pairing_congr (fun φ _ => weigh_switchEdge hs' (by rw [e1, e2, ef]) φ)
          (fun φ _ => weigh_switchEdge hs' (by rw [e1, e2, eg]) φ)]
      exact h.agree.2 f g (hl f hf) (hl g hg) hc

theorem Linked.switchEdge {a b : Diagram Bool} (h : Linked a b) (ε : End) :
    Linked (WFoamB.switchEdge ε a) (WFoamB.switchEdge ε b) :=
  ⟨(valid_switchEdge ε a).2 h.valid, (valid_switchEdge ε b).2 h.valid',
    parityEq_switchEdge h.valid.1 h.valid'.1 h.parity ε, agrees_switchEdge h ε⟩

theorem Linked.wenjugate {a b : Diagram Bool} (h : Linked a b) :
    Linked (WFoamB.wenjugate a) (WFoamB.wenjugate b) := by
  refine ⟨(valid_wenjugate a).2 h.valid, (valid_wenjugate b).2 h.valid',
    parityEq_wenjugate h.valid.1 h.valid'.1 h.parity, ?_⟩
  rw [show vertexSet (WFoamB.wenjugate a) = vertexSet a from vertexSet_eq (List.length_map _)]
  exact ⟨h.agree.1, h.agree.2⟩

/-- Removing a long strand and its crossings keeps the pairing of flows that vanish on it. -/
theorem pairing_deleted {d : Diagram σ} (hd : d.Valid) {s : Strand} (hs : s ∈ d.strands)
    {f h : End → ZMod 2} (hf : f s.1 = 0) (hh : h s.1 = 0) :
    pairing f h (removeChords (s.2.1.filterMap Mark.chord)
      (d.setStrands (d.strands.erase s))) = pairing f h d := by
  set d' : Diagram σ := d.setStrands (d.strands.erase s) with hd'
  have hw : ∀ (k : End → ZMod 2) φ, k s.1 = 0 → weigh k 0 d φ = weigh k 0 d' φ :=
    fun k φ hk => by
    rw [weigh_zero, weigh_zero, total_strandsVals_perm φ _ (List.perm_cons_erase hs),
      total_strandsVals_cons, hk, zero_mul, zero_add]
    rfl
  rw [← pairing_congr (a := d') (fun φ _ => (hw f φ hf).symm) (fun φ _ => (hw h φ hh).symm),
    pairing_removeChords]
  refine weigh_congr (fun x hx => ?_) f 0
  split_ifs with hq
  · rfl
  · have hm : d.marks.Perm (s.2.1 ++ d'.marks) := by
      have := marksOf_perm (List.perm_cons_erase hs) d.loops
      rw [marksOf_cons] at this
      exact this
    rcases x with (i | i) | u
    · obtain ⟨y, hy, hyi⟩ : ∃ y ∈ s.2.1, Mark.chord y = some i := by
        simpa [List.mem_filterMap, Mark.chord] using hq
      have hi : i < d.chords.length :=
        chord_lt hd (hm.symm.subset (List.mem_append_left _ hy)) hyi
      rcases y with (j | j) | u
      · obtain rfl : j = i := by simpa [Mark.chord] using hyi
        have h1 := (count_mark hd hi).1
        rw [hm.count_eq, List.count_append] at h1
        have h2 := List.count_pos_iff.2 hy
        have h3 := List.count_pos_iff.2 hx
        change 0 < List.count (Mark.over j) s.2.1 at h2
        change 0 < List.count (Mark.over j) d'.marks at h3
        omega
      · obtain rfl : j = i := by simpa [Mark.chord] using hyi
        show (0 : ZMod 2) = weigh h 0 d' (ind (Mark.under j))
        rw [← hw h _ hh]
        have hv : (h s.1, s.2.1) ∈ valued h 0 d :=
          List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩)
        have hc : ((valued h 0 d).map Prod.snd).flatten.count (Mark.under j) = 1 := by
          rw [valued_map_snd]
          exact (count_mark hd hi).2
        exact (hh.symm.trans (total_ind_of_count_eq_one hc _ hv hy).symm)
      · simp [Mark.chord] at hyi
    · rfl
    · rfl

theorem agrees_delete {a b : Diagram Bool} (h : Linked a b) (ε : End) :
    Agrees (vertexSet (Diagram.delete ε a)) (Diagram.delete ε a) (Diagram.delete ε b) := by
  cases hs : a.strandAt ε with
  | none =>
    rw [delete_of_none hs, delete_of_none (strandAt_eq_none h.agree.1 h.valid.1 hs)]
    exact h.agree
  | some s =>
    obtain ⟨⟨t1, w', t2⟩, hs', e1, e2⟩ := strandAt_of_pairs_perm h.agree.1 h.valid'.1 hs
    obtain ⟨s1, w, s2⟩ := s
    obtain rfl : t1 = s1 := e1
    obtain rfl : t2 = s2 := e2
    by_cases hc : ∃ i j, t1 = End.tangle i ∧ t2 = End.tangle j
    swap
    · rw [delete_of_not_tangle hs fun i j hij => hc ⟨i, j, hij⟩,
        delete_of_not_tangle hs' fun i j hij => hc ⟨i, j, hij⟩]
      exact h.agree
    obtain ⟨i, j, rfl, rfl⟩ := hc
    rw [delete_of_tangle hs, delete_of_tangle hs', ← h.parity.1]
    split_ifs
    swap
    · exact h.agree
    have hsm : (End.tangle i, w, End.tangle j) ∈ a.strands := List.mem_of_find?_eq_some hs
    have hsm' : (End.tangle i, w', End.tangle j) ∈ b.strands := List.mem_of_find?_eq_some hs'
    set e : End → End := End.map (shiftDown [i, j]) id id with he
    have hp : (pairs (removeChords (w'.filterMap Mark.chord)
          (b.setStrands (b.strands.erase (End.tangle i, w', End.tangle j))))).Perm
        (pairs (removeChords (w.filterMap Mark.chord)
          (a.setStrands (a.strands.erase (End.tangle i, w, End.tangle j))))) := by
      rw [pairs_removeChords, pairs_removeChords]
      exact (((pairs_of_mem hsm').symm.trans h.agree.1).trans (pairs_of_mem hsm)).cons_inv
    refine ⟨?_, fun f g hf hg h0 => ?_⟩
    · rw [pairs_setEnds, pairs_setEnds, pairs_mapEnds, pairs_mapEnds]
      exact hp.map _
    · let ext : (End → ZMod 2) → End → ZMod 2 := fun k =>
        setAt (setAt (k ∘ e) (End.tangle i) 0) (End.tangle j) 0
      have hzero : ∀ k, ext k (End.tangle i) = 0 := fun k => by
        simp only [ext]
        by_cases hij : End.tangle i = End.tangle j
        · rw [hij, setAt_self]
        · rw [setAt_of_ne hij, setAt_self]
      have hzero' : ∀ k, ext k (End.tangle j) = 0 := fun k => setAt_self _ _ _
      have hoff : ∀ {d : Diagram Bool} {u : List Mark}, d.HasSkeleton →
          (End.tangle i, u, End.tangle j) ∈ d.strands → ∀ k, ∀ p ∈ pairs (removeChords
            (u.filterMap Mark.chord) (d.setStrands (d.strands.erase (End.tangle i, u,
              End.tangle j)))), ext k p.1 = k (e p.1) ∧ ext k p.2 = k (e p.2) := by
        intro d u hd hu k p hpm
        rw [pairs_removeChords] at hpm
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hpm
        obtain ⟨hne, hzm⟩ := (List.Nodup.mem_erase_iff
          (List.Nodup.of_map _ (HasSkeleton.nodup_starts hd))).1 hz
        have h1 : ∀ x, (End.tangle i = x ∨ End.tangle j = x) → z.1 ≠ x ∧ z.2.2 ≠ x :=
          fun x hx => ⟨fun h => hne (SKTG.eq_of_at hd hzm hu (Or.inl h) hx),
            fun h => hne (SKTG.eq_of_at hd hzm hu (Or.inr h) hx)⟩
        obtain ⟨a1, a2⟩ := h1 _ (Or.inl rfl)
        obtain ⟨b1, b2⟩ := h1 _ (Or.inr rfl)
        exact ⟨(setAt_of_ne b1).trans (setAt_of_ne a1), (setAt_of_ne b2).trans (setAt_of_ne a2)⟩
      have hflow : ∀ k, IsFlow (vertexSet a) (((removeChords (w.filterMap Mark.chord)
          (a.setStrands (a.strands.erase (End.tangle i, w, End.tangle j)))).mapEnds e).setEnds
            (a.ends - 2)) k → IsFlow (vertexSet a) a (ext k) := fun k hk => by
        refine ⟨fun p hp' => ?_, fun v hv => ?_⟩
        · rcases List.mem_cons.1 ((pairs_of_mem hsm).subset hp') with rfl | hp'
          · exact (hzero k).trans (hzero' k).symm
          · have hpm : p ∈ pairs (removeChords (w.filterMap Mark.chord)
                (a.setStrands (a.strands.erase (End.tangle i, w, End.tangle j)))) := by
              rw [pairs_removeChords]
              exact hp'
            rw [(hoff h.valid.1 hsm k p hpm).1, (hoff h.valid.1 hsm k p hpm).2]
            refine hk.1 (e p.1, e p.2) ?_
            rw [pairs_setEnds, pairs_mapEnds]
            exact List.mem_map.2 ⟨p, hpm, rfl⟩
        · have hl : ∀ l, ext k (End.leg v l) = k (End.leg v l) := fun l =>
            (setAt_of_ne fun h => by cases h).trans (setAt_of_ne fun h => by cases h)
          rw [hl, hl, hl]
          exact hk.2 v hv
      have side : ∀ {d : Diagram Bool} {u : List Mark}, d.Valid →
          (End.tangle i, u, End.tangle j) ∈ d.strands →
          pairing f g (((removeChords (u.filterMap Mark.chord) (d.setStrands
            (d.strands.erase (End.tangle i, u, End.tangle j)))).mapEnds e).setEnds (a.ends - 2)) =
            pairing (ext f) (ext g) d := fun {d u} hd hu => by
        rw [← pairing_deleted hd hu (hzero f) (hzero g), pairing_setEnds, pairing_mapEnds]
        refine pairing_congr ?_ ?_ <;>
          exact fun φ _ => weigh_congr_ends (fun p hp' => ((hoff hd.1 hu _ p hp').1).symm) φ
      rw [side h.valid hsm, side h.valid' hsm']
      exact h.agree.2 _ _ (hflow f hf) (hflow g hg) fun c =>
        ((setAt_of_ne fun h => by cases h).trans (setAt_of_ne fun h => by cases h)).trans (h0 c)

/-! ### Doubling an edge -/

theorem strands_doubled (v : ℕ) {s : Strand} {d : Diagram Bool} (hs : s ∈ d.strands) :
    ((doubled v s.2.1 d).1.strands.erase (s.1, (doubled v s.2.1 d).2.1, s.2.2)).Perm
      ((d.strands.erase s).map fun t =>
        (t.1, t.2.1.flatMap (unzipMark d.chords (d.vertices.getD v true) s.2.1 false), t.2.2)) := by
  have h := (List.perm_cons_erase hs).map fun t : Strand =>
    ((t.1, t.2.1.flatMap (unzipMark d.chords (d.vertices.getD v true) s.2.1 false), t.2.2) :
      Strand)
  rw [List.map_cons] at h
  have hm : (s.1, (doubled v s.2.1 d).2.1, s.2.2) ∈ (doubled v s.2.1 d).1.strands :=
    List.mem_map.2 ⟨s, hs, rfl⟩
  exact ((List.perm_cons_erase hm).symm.trans h).cons_inv

/-- The diagram in which the edge `s` is doubled and its two copies are the separate edges
`p₁`, `q₁` and `p₂`, `q₂`, before they are joined to the edges next to them. -/
def split (p₁ q₁ p₂ q₂ : End) (v k : ℕ) (s : Strand) (d : Diagram Bool) : Diagram Bool :=
  Diagram.mk d.ends d.vertices k
    ((p₁, (doubled v s.2.1 d).2.1, q₁) :: (p₂, (doubled v s.2.1 d).2.2, q₂) ::
      (doubled v s.2.1 d).1.strands.erase (s.1, (doubled v s.2.1 d).2.1, s.2.2))
    (doubled v s.2.1 d).1.loops (doubled v s.2.1 d).1.chords

theorem pairs_split {p₁ q₁ p₂ q₂ : End} {v k : ℕ} {s : Strand} {d : Diagram Bool}
    (hs : s ∈ d.strands) : (pairs (split p₁ q₁ p₂ q₂ v k s d)).Perm
      ((p₁, q₁) :: (p₂, q₂) :: ((d.strands.erase s).map fun t => (t.1, t.2.2))) := by
  refine List.Perm.cons _ (List.Perm.cons _ ?_)
  have h := (strands_doubled v hs).map fun t : Strand => (t.1, t.2.2)
  rw [List.map_map] at h
  exact h

theorem pairs_split_perm {p₁ q₁ p₂ q₂ : End} {v k : ℕ} {s s' : Strand} {a b : Diagram Bool}
    (hs : s ∈ a.strands) (hs' : s' ∈ b.strands) (h1 : s'.1 = s.1) (h2 : s'.2.2 = s.2.2)
    (h : (pairs b).Perm (pairs a)) :
    (pairs (split p₁ q₁ p₂ q₂ v k s' b)).Perm (pairs (split p₁ q₁ p₂ q₂ v k s a)) := by
  have e := ((pairs_of_mem hs').symm.trans h).trans (pairs_of_mem hs)
  rw [h1, h2] at e
  exact (pairs_split hs').trans (((e.cons_inv.cons _).cons _).trans (pairs_split hs).symm)

/-- A function that takes the sum of its values at the two copies on the doubled edge has the
same pairing on the diagram as on the split one. -/
theorem pairing_split {p₁ q₁ p₂ q₂ : End} {v k : ℕ} {s : Strand} {d : Diagram Bool}
    (hd : d.Valid) (hs : s ∈ d.strands) {f h f₀ h₀ : End → ZMod 2}
    (hf : f₀ s.1 = f p₁ + f p₂) (hh : h₀ s.1 = h p₁ + h p₂)
    (hf' : ∀ t ∈ d.strands.erase s, f₀ t.1 = f t.1)
    (hh' : ∀ t ∈ d.strands.erase s, h₀ t.1 = h t.1) :
    pairing f h (split p₁ q₁ p₂ q₂ v k s d) = pairing f₀ h₀ d := by
  set t := d.vertices.getD v true
  have hX : ∀ (g : End → ZMod 2) φ, weigh g 0 (split p₁ q₁ p₂ q₂ v k s d) φ =
      total (fun x => wordSum φ (unzipMark d.chords t s.2.1 false x))
          (strandsVals g (d.strands.erase s)) +
        g p₁ * wordSum (fun x => wordSum φ (unzipMark d.chords t s.2.1 false x)) s.2.1 +
        g p₂ * wordSum (fun x => wordSum φ (unzipMark d.chords t s.2.1 true x)) s.2.1 := by
    intro g φ
    rw [weigh_zero]
    show g p₁ * wordSum φ (s.2.1.flatMap (unzipMark d.chords t s.2.1 false)) +
      (g p₂ * wordSum φ (s.2.1.flatMap (unzipMark d.chords t s.2.1 true)) +
        total φ (strandsVals g ((doubled v s.2.1 d).1.strands.erase _))) = _
    rw [wordSum_flatMap, wordSum_flatMap, total_strandsVals_perm φ g (strands_doubled v hs),
      ← total_map_flatMap φ (unzipMark d.chords t s.2.1 false)]
    simp only [strandsVals, List.map_map, Function.comp_def]
    ring
  have h0 : ∀ (g g₀ : End → ZMod 2), g₀ s.1 = g p₁ + g p₂ →
      (∀ t ∈ d.strands.erase s, g₀ t.1 = g t.1) → ∀ φ, weigh g₀ 0 d φ =
        total φ ((g p₁ + g p₂, s.2.1) :: strandsVals g (d.strands.erase s)) := by
    intro g g₀ hg hg' φ
    rw [weigh_zero, total_strandsVals_perm φ g₀ (List.perm_cons_erase hs),
      total_strandsVals_cons, hg, total_strandsVals_congr φ hg', total_cons]
  have hb : ∀ (g : End → ZMod 2), ∀ p ∈ strandsVals g (d.strands.erase s), ∀ x ∈ p.2, ∀ c,
      x.chord = some c → c < d.chords.length := fun g p hp x hx c hc => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp
    exact chord_lt hd (mem_marks_of_mem_strand (List.mem_of_mem_erase hz) hx) hc
  show weigh f 0 _ (overValue h (split p₁ q₁ p₂ q₂ v k s d)) = weigh f₀ 0 d (overValue h₀ d)
  rw [hX, h0 f f₀ hf hf']
  exact total_doubled d.chords t s.2.1 _ (strandsVals h (d.strands.erase s))
    (A' := h p₁) (B' := h p₂)
    (fun x hx c hc => chord_lt hd (mem_marks_of_mem_strand hs hx) hc) (hb f) (hb h)
    _ _ (fun _ => rfl) rfl (fun _ => rfl) rfl (fun _ => h0 h h₀ hh hh' _) fun _ => hX h _

/-- The split diagram has pairwise different starts and pairwise different stops. -/
theorem nodup_split {p₁ q₁ p₂ q₂ : End} {v k : ℕ} {s : Strand} {d : Diagram Bool}
    (hd : d.HasSkeleton) (hs : s ∈ d.strands) (hp : p₁ ≠ p₂) (hq : q₁ ≠ q₂)
    (hp1 : p₁ ∉ d.starts) (hp2 : p₂ ∉ d.starts) (hq1 : q₁ ∉ d.stops ∨ q₁ = s.2.2)
    (hq2 : q₂ ∉ d.stops) : (split p₁ q₁ p₂ q₂ v k s d).starts.Nodup ∧
      (split p₁ q₁ p₂ q₂ v k s d).stops.Nodup := by
  rw [starts_eq_pairs, stops_eq_pairs, ((pairs_split hs).map _).nodup_iff,
    ((pairs_split hs).map _).nodup_iff]
  simp only [List.map_cons, List.map_map, List.nodup_cons, List.mem_cons, not_or]
  have hm := mem_erase_ends hd hs
  refine ⟨⟨⟨hp, fun h => hp1 ((hm _).1.1 h).1⟩, fun h => hp2 ((hm _).1.1 h).1,
      hd.nodup_starts.sublist (List.erase_sublist.map _)⟩,
    ⟨⟨hq, fun h => ?_⟩, fun h => hq2 ((hm _).2.1 h).1,
      hd.nodup_stops.sublist (List.erase_sublist.map _)⟩⟩
  rcases hq1 with hn | he
  · exact hn ((hm _).2.1 h).1
  · exact ((hm _).2.1 h).2 he

theorem agrees_edgeUnzipFrom {a b : Diagram Bool} (h : Linked a b) (v : ℕ) :
    Agrees (vertexSet (edgeUnzipFrom v a)) (edgeUnzipFrom v a) (edgeUnzipFrom v b) := by
  by_cases hu : ∃ v', EdgeUnzippable v v' a
  swap
  · rw [edgeUnzipFrom_of_not fun v' hv' => hu ⟨v', hv'⟩, edgeUnzipFrom_of_not fun v' hv' =>
      hu ⟨v', (h.parity.edgeUnzippable_iff h.valid.1 h.valid'.1 v v').2 hv'⟩]
    exact h.agree
  obtain ⟨v', hu⟩ := hu
  have hu' := (h.parity.edgeUnzippable_iff h.valid.1 h.valid'.1 v v').1 hu
  have spec := (edgeUnzipFrom_spec h.valid.1 hu).2.2.2.2
  obtain ⟨w', hw', -⟩ := hu'.2.2.2.2.2
  obtain ⟨hvv, ho1, ho2, hf1, hf2, w, hw, -⟩ := id hu
  have hsm : (End.leg v 0, w, End.leg v' 0) ∈ a.strands := List.mem_of_find?_eq_some hw
  have hsm' : (End.leg v 0, w', End.leg v' 0) ∈ b.strands := List.mem_of_find?_eq_some hw'
  have hsplit : Agrees (otherVertices v v' a)
      (split (End.leg v 1) (End.leg v' 1) (End.leg v 2) (End.leg v' 2) v a.caps
        (End.leg v 0, w, End.leg v' 0) a)
      (split (End.leg v 1) (End.leg v' 1) (End.leg v 2) (End.leg v' 2) v a.caps
        (End.leg v 0, w', End.leg v' 0) b) := by
    refine ⟨pairs_split_perm hsm hsm' rfl rfl h.agree.1, fun f g hf hg hc => ?_⟩
    let ext : (End → ZMod 2) → End → ZMod 2 := fun k =>
      setAt (setAt k (End.leg v 0) (k (End.leg v 1) + k (End.leg v 2))) (End.leg v' 0)
        (k (End.leg v 1) + k (End.leg v 2))
    have hne : End.leg v 0 ≠ End.leg v' 0 := fun e => hvv (leg_inj.1 e).1
    have hstem : ∀ k, ext k (End.leg v 0) = k (End.leg v 1) + k (End.leg v 2) := fun k =>
      (setAt_of_ne hne).trans (setAt_self _ _ _)
    have hoff : ∀ {d : Diagram Bool} {u : List Mark}, d.HasSkeleton →
        (End.leg v 0, u, End.leg v' 0) ∈ d.strands → ∀ k,
        ∀ t ∈ d.strands.erase (End.leg v 0, u, End.leg v' 0),
          ext k t.1 = k t.1 ∧ ext k t.2.2 = k t.2.2 := by
      intro d u hd hu k t ht
      obtain ⟨hne, htm⟩ := (List.Nodup.mem_erase_iff
        (List.Nodup.of_map _ (HasSkeleton.nodup_starts hd))).1 ht
      have h1 : ∀ x, (End.leg v 0 = x ∨ End.leg v' 0 = x) → t.1 ≠ x ∧ t.2.2 ≠ x :=
        fun x hx => ⟨fun h => hne (SKTG.eq_of_at hd htm hu (Or.inl h) hx),
          fun h => hne (SKTG.eq_of_at hd htm hu (Or.inr h) hx)⟩
      obtain ⟨a1, a2⟩ := h1 _ (Or.inl rfl)
      obtain ⟨b1, b2⟩ := h1 _ (Or.inr rfl)
      exact ⟨(setAt_of_ne b1).trans (setAt_of_ne a1), (setAt_of_ne b2).trans (setAt_of_ne a2)⟩
    have hflow : ∀ k, IsFlow (otherVertices v v' a) (split (End.leg v 1) (End.leg v' 1)
        (End.leg v 2) (End.leg v' 2) v a.caps (End.leg v 0, w, End.leg v' 0) a) k →
        IsFlow (vertexSet a) a (ext k) := fun k hk => by
      have hA : k (End.leg v 1) = k (End.leg v' 1) := hk.1 (End.leg v 1, End.leg v' 1)
        ((pairs_split hsm).symm.subset List.mem_cons_self)
      have hB : k (End.leg v 2) = k (End.leg v' 2) := hk.1 (End.leg v 2, End.leg v' 2)
        ((pairs_split hsm).symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))
      refine ⟨fun p hp => ?_, fun u hu => ?_⟩
      · rcases List.mem_cons.1 ((pairs_of_mem hsm).subset hp) with rfl | hp'
        · exact (hstem k).trans (setAt_self _ _ _).symm
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp'
          show ext k z.1 = ext k z.2.2
          rw [(hoff h.valid.1 hsm k z hz).1, (hoff h.valid.1 hsm k z hz).2]
          exact hk.1 _ ((pairs_split hsm).symm.subset
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp')))
      · have hl : ∀ l : Leg, l ≠ 0 → ext k (End.leg u l) = k (End.leg u l) := fun l hl =>
          (setAt_of_ne fun e => hl (leg_inj.1 e).2).trans
            (setAt_of_ne fun e => hl (leg_inj.1 e).2)
        rw [hl 1 (by decide), hl 2 (by decide)]
        by_cases h1 : u = v
        · rw [h1, hstem, add_assoc]
          exact CharTwo.add_self_eq_zero _
        · by_cases h2 : u = v'
          · rw [h2, show ext k (End.leg v' 0) = _ from setAt_self _ _ _, ← hA, ← hB, add_assoc]
            exact CharTwo.add_self_eq_zero _
          · rw [show ext k (End.leg u 0) = k (End.leg u 0) from
              (setAt_of_ne fun e => h2 (leg_inj.1 e).1).trans
                (setAt_of_ne fun e => h1 (leg_inj.1 e).1)]
            exact hk.2 u ⟨hu, h1, h2⟩
    rw [pairing_split h.valid hsm (hstem f) (hstem g)
        (fun t ht => (hoff h.valid.1 hsm f t ht).1) (fun t ht => (hoff h.valid.1 hsm g t ht).1),
      pairing_split h.valid' hsm' (hstem f) (hstem g)
        (fun t ht => (hoff h.valid'.1 hsm' f t ht).1)
        (fun t ht => (hoff h.valid'.1 hsm' g t ht).1)]
    exact h.agree.2 _ _ (hflow f hf) (hflow g hg) fun c =>
      ((setAt_of_ne fun e => by cases e).trans (setAt_of_ne fun e => by cases e)).trans (hc c)
  obtain ⟨hn1, hn2⟩ := nodup_split (k := a.caps) (v := v) (p₁ := End.leg v 1)
    (q₁ := End.leg v' 1) (p₂ := End.leg v 2) (q₂ := End.leg v' 2) h.valid.1 hsm
    (fun e => absurd (leg_inj.1 e).2 (by decide)) (fun e => absurd (leg_inj.1 e).2 (by decide))
    (fun e => HasSkeleton.not_mem_stops h.valid.1 e (isOut_iff.1 ho1))
    (fun e => HasSkeleton.not_mem_stops h.valid.1 e (isOut_iff.1 ho2))
    (Or.inl (HasSkeleton.not_mem_stops h.valid.1 (strandFrom_isSome_iff.1 hf1)))
    (HasSkeleton.not_mem_stops h.valid.1 (strandFrom_isSome_iff.1 hf2))
  have h4 := hsplit.foldr_fuse hn1 hn2 [End.leg v' 2, End.leg v 2, End.leg v' 1, End.leg v 1]
    fun ε hε => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hε
      rcases hε with rfl | rfl | rfl | rfl <;>
        refine ⟨fun u hu l e => ?_, fun c e => by cases e⟩
      · exact hu.2.2 (leg_inj.1 e).1
      · exact hu.2.1 (leg_inj.1 e).1
      · exact hu.2.2 (leg_inj.1 e).1
      · exact hu.2.1 (leg_inj.1 e).1
  have hv : v < a.vertices.length := lt_of_leg_mem_skeletonEnds (h.valid.1.subset
    (List.mem_flatMap.2 ⟨_, hsm, List.mem_cons_self⟩))
  have hv' : v' < a.vertices.length := lt_of_leg_mem_skeletonEnds (h.valid.1.subset
    (List.mem_flatMap.2 ⟨_, hsm, List.mem_cons_of_mem _ List.mem_cons_self⟩))
  have hlen : (edgeUnzipFrom v a).vertices.length = a.vertices.length - 2 := by
    rw [spec, List.length_eraseIdx, List.length_eraseIdx]
    split_ifs <;> omega
  have hshift : ∀ u, otherVertices v v' a u → shiftDown [v, v'] u < a.vertices.length - 2 :=
    fun u hu' => by
      obtain ⟨h1, h2, h3⟩ := hu'
      rw [shiftDown_pair]
      split_ifs <;> omega
  have h5 := (h4.mapEnds (V' := fun u => u < a.vertices.length - 2)
    (End.map id (shiftDown [v, v']) id)
    (fun u hu => ⟨_, hshift u hu, fun _ => rfl⟩)
    fun _ => rfl)
  have hV : vertexSet (edgeUnzipFrom v a) = fun u => u < a.vertices.length - 2 :=
    funext fun u => by rw [vertexSet, hlen]
  rw [hV]
  have hfrom : ∀ {d : Diagram Bool} {u : List Mark},
      d.strandFrom (End.leg v 0) = some (End.leg v 0, u, End.leg v' 0) →
      (doubled v u d).1.strandFrom (End.leg v 0) =
        some (End.leg v 0, (doubled v u d).2.1, End.leg v' 0) := fun {d u} hd => by
    rw [strandFrom_doubled, hd]
    rfl
  rw [edgeUnzipFrom_of hw hu, edgeUnzipFrom_of hw' hu', edgeUnzipWith_of (hfrom hw),
    edgeUnzipWith_of (hfrom hw')]
  have ea : (doubled v w a).1.setStrands ((End.leg v 1, (doubled v w a).2.1, End.leg v' 1) ::
      (End.leg v 2, (doubled v w a).2.2, End.leg v' 2) :: (doubled v w a).1.strands.erase
        (End.leg v 0, (doubled v w a).2.1, End.leg v' 0)) =
      split (End.leg v 1) (End.leg v' 1) (End.leg v 2) (End.leg v' 2) v a.caps
        (End.leg v 0, w, End.leg v' 0) a := rfl
  have eb : (doubled v w' b).1.setStrands ((End.leg v 1, (doubled v w' b).2.1, End.leg v' 1) ::
      (End.leg v 2, (doubled v w' b).2.2, End.leg v' 2) :: (doubled v w' b).1.strands.erase
        (End.leg v 0, (doubled v w' b).2.1, End.leg v' 0)) =
      split (End.leg v 1) (End.leg v' 1) (End.leg v 2) (End.leg v' 2) v a.caps
        (End.leg v 0, w', End.leg v' 0) b := by
    rw [h.parity.2.2.1]
    rfl
  rw [ea, eb]
  exact (h5.setVertices _ _).compact

theorem agrees_discUnzipFrom {a b : Diagram Bool} (h : Linked a b) (v : ℕ) :
    Agrees (vertexSet (discUnzipFrom v a)) (discUnzipFrom v a) (discUnzipFrom v b) := by
  by_cases hu : ∃ c, DiscUnzippable v c a
  swap
  · rw [discUnzipFrom_of_not fun c hc => hu ⟨c, hc⟩, discUnzipFrom_of_not fun c hc =>
      hu ⟨c, (h.parity.discUnzippable_iff h.valid.1 h.valid'.1 v c).2 hc⟩]
    exact h.agree
  obtain ⟨c, hu⟩ := hu
  have hu' := (h.parity.discUnzippable_iff h.valid.1 h.valid'.1 v c).1 hu
  have spec := (discUnzipFrom_spec h.valid.1 hu).2.2.2.2
  obtain ⟨w', hw'⟩ := hu'.2.2
  obtain ⟨ho1, ho2, w, hw⟩ := id hu
  have hsm : (End.leg v 0, w, End.cap c) ∈ a.strands := List.mem_of_find?_eq_some hw
  have hsm' : (End.leg v 0, w', End.cap c) ∈ b.strands := List.mem_of_find?_eq_some hw'
  have hsplit : Agrees (fun u => u < a.vertices.length ∧ u ≠ v)
      (split (End.leg v 1) (End.cap c) (End.leg v 2) (End.cap a.caps) v (a.caps + 1)
        (End.leg v 0, w, End.cap c) a)
      (split (End.leg v 1) (End.cap c) (End.leg v 2) (End.cap a.caps) v (a.caps + 1)
        (End.leg v 0, w', End.cap c) b) := by
    refine ⟨pairs_split_perm hsm hsm' rfl rfl h.agree.1, fun f g hf hg hc => ?_⟩
    let ext : (End → ZMod 2) → End → ZMod 2 := fun k =>
      setAt (setAt k (End.leg v 0) (k (End.leg v 1) + k (End.leg v 2))) (End.cap c)
        (k (End.leg v 1) + k (End.leg v 2))
    have hstem : ∀ k, ext k (End.leg v 0) = k (End.leg v 1) + k (End.leg v 2) := fun k =>
      (setAt_of_ne (leg_ne_cap _ _ _)).trans (setAt_self _ _ _)
    have hoff : ∀ {d : Diagram Bool} {u : List Mark}, d.HasSkeleton →
        (End.leg v 0, u, End.cap c) ∈ d.strands → ∀ k,
        ∀ t ∈ d.strands.erase (End.leg v 0, u, End.cap c),
          ext k t.1 = k t.1 ∧ ext k t.2.2 = k t.2.2 := by
      intro d u hd hu k t ht
      obtain ⟨hne, htm⟩ := (List.Nodup.mem_erase_iff
        (List.Nodup.of_map _ (HasSkeleton.nodup_starts hd))).1 ht
      have h1 : ∀ x, (End.leg v 0 = x ∨ End.cap c = x) → t.1 ≠ x ∧ t.2.2 ≠ x :=
        fun x hx => ⟨fun h => hne (SKTG.eq_of_at hd htm hu (Or.inl h) hx),
          fun h => hne (SKTG.eq_of_at hd htm hu (Or.inr h) hx)⟩
      obtain ⟨a1, a2⟩ := h1 _ (Or.inl rfl)
      obtain ⟨b1, b2⟩ := h1 _ (Or.inr rfl)
      exact ⟨(setAt_of_ne b1).trans (setAt_of_ne a1), (setAt_of_ne b2).trans (setAt_of_ne a2)⟩
    have hflow : ∀ k, IsFlow (fun u => u < a.vertices.length ∧ u ≠ v) (split (End.leg v 1)
        (End.cap c) (End.leg v 2) (End.cap a.caps) v (a.caps + 1)
        (End.leg v 0, w, End.cap c) a) k → IsFlow (vertexSet a) a (ext k) := fun k hk => by
      refine ⟨fun p hp => ?_, fun u hu => ?_⟩
      · rcases List.mem_cons.1 ((pairs_of_mem hsm).subset hp) with rfl | hp'
        · exact (hstem k).trans (setAt_self _ _ _).symm
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp'
          show ext k z.1 = ext k z.2.2
          rw [(hoff h.valid.1 hsm k z hz).1, (hoff h.valid.1 hsm k z hz).2]
          exact hk.1 _ ((pairs_split hsm).symm.subset
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp')))
      · have hl : ∀ l : Leg, l ≠ 0 → ext k (End.leg u l) = k (End.leg u l) := fun l hl =>
          (setAt_of_ne (leg_ne_cap _ _ _)).trans (setAt_of_ne fun e => hl (leg_inj.1 e).2)
        rw [hl 1 (by decide), hl 2 (by decide)]
        by_cases h1 : u = v
        · rw [h1, hstem, add_assoc]
          exact CharTwo.add_self_eq_zero _
        · rw [show ext k (End.leg u 0) = k (End.leg u 0) from
            (setAt_of_ne (leg_ne_cap _ _ _)).trans (setAt_of_ne fun e => h1 (leg_inj.1 e).1)]
          exact hk.2 u ⟨hu, h1⟩
    rw [pairing_split h.valid hsm (hstem f) (hstem g)
        (fun t ht => (hoff h.valid.1 hsm f t ht).1) (fun t ht => (hoff h.valid.1 hsm g t ht).1),
      pairing_split h.valid' hsm' (hstem f) (hstem g)
        (fun t ht => (hoff h.valid'.1 hsm' f t ht).1)
        (fun t ht => (hoff h.valid'.1 hsm' g t ht).1)]
    refine h.agree.2 _ _ (hflow f hf) (hflow g hg) fun d => ?_
    by_cases hd : End.cap d = End.cap c
    · rw [hd, show ext g (End.cap c) = _ from setAt_self _ _ _]
      have hA : g (End.leg v 1) = g (End.cap c) := hg.1 (End.leg v 1, End.cap c)
        ((pairs_split hsm).symm.subset List.mem_cons_self)
      have hB : g (End.leg v 2) = g (End.cap a.caps) := hg.1 (End.leg v 2, End.cap a.caps)
        ((pairs_split hsm).symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))
      rw [hA, hB, hc, hc, add_zero]
    · exact ((setAt_of_ne hd).trans (setAt_of_ne fun e => by cases e)).trans (hc d)
  have k7 : End.cap a.caps ∉ a.stops := fun e =>
    cap_caps_not_mem_skeletonEnds a (h.valid.1.mem_iff.1 (mem_strandEnds_of_mem_stops e))
  obtain ⟨hn1, hn2⟩ := nodup_split (k := a.caps + 1) (v := v) (p₁ := End.leg v 1)
    (q₁ := End.cap c) (p₂ := End.leg v 2) (q₂ := End.cap a.caps) h.valid.1 hsm
    (fun e => absurd (leg_inj.1 e).2 (by decide))
    (fun e => k7 (e ▸ List.mem_map.2 ⟨_, hsm, rfl⟩))
    (fun e => HasSkeleton.not_mem_stops h.valid.1 e (isOut_iff.1 ho1))
    (fun e => HasSkeleton.not_mem_stops h.valid.1 e (isOut_iff.1 ho2)) (Or.inr rfl) k7
  have h4 := hsplit.foldr_fuse hn1 hn2 [End.leg v 2, End.leg v 1] fun ε hε => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hε
    rcases hε with rfl | rfl <;>
      exact ⟨fun u hu l e => hu.2 (leg_inj.1 e).1, fun c e => by cases e⟩
  have hv : v < a.vertices.length := lt_of_leg_mem_skeletonEnds (h.valid.1.subset
    (List.mem_flatMap.2 ⟨_, hsm, List.mem_cons_self⟩))
  have hlen : (discUnzipFrom v a).vertices.length = a.vertices.length - 1 := by
    rw [spec, List.length_eraseIdx, if_pos hv]
  have h5 := (h4.mapEnds (V' := fun u => u < a.vertices.length - 1)
    (End.map id (shiftDown [v]) id)
    (fun u hu => ⟨_, show shiftDown [v] u < a.vertices.length - 1 by
        rw [shiftDown_single]
        obtain ⟨h1, h2⟩ := hu
        split_ifs <;> omega,
      fun _ => rfl⟩)
    fun _ => rfl)
  have hfrom : ∀ {d : Diagram Bool} {u : List Mark},
      d.strandFrom (End.leg v 0) = some (End.leg v 0, u, End.cap c) →
      (doubled v u d).1.strandFrom (End.leg v 0) =
        some (End.leg v 0, (doubled v u d).2.1, End.cap c) := fun {d u} hd => by
    rw [strandFrom_doubled, hd]
    rfl
  have hV : vertexSet (discUnzipFrom v a) = fun u => u < a.vertices.length - 1 :=
    funext fun u => by rw [vertexSet, hlen]
  rw [hV, discUnzipFrom_of hw hu, discUnzipFrom_of hw' hu', discUnzipWith_of (hfrom hw),
    discUnzipWith_of (hfrom hw'), show (doubled v w' b).1.caps = a.caps from h.parity.2.2.1.symm]
  have ea : Diagram.mk (doubled v w a).1.ends (doubled v w a).1.vertices
      ((doubled v w a).1.caps + 1) ((End.leg v 1, (doubled v w a).2.1, End.cap c) ::
        (End.leg v 2, (doubled v w a).2.2, End.cap (doubled v w a).1.caps) ::
          (doubled v w a).1.strands.erase (End.leg v 0, (doubled v w a).2.1, End.cap c))
      (doubled v w a).1.loops (doubled v w a).1.chords =
      split (End.leg v 1) (End.cap c) (End.leg v 2) (End.cap a.caps) v (a.caps + 1)
        (End.leg v 0, w, End.cap c) a := rfl
  have eb : Diagram.mk (doubled v w' b).1.ends (doubled v w' b).1.vertices
      (a.caps + 1) ((End.leg v 1, (doubled v w' b).2.1, End.cap c) ::
        (End.leg v 2, (doubled v w' b).2.2, End.cap a.caps) ::
          (doubled v w' b).1.strands.erase (End.leg v 0, (doubled v w' b).2.1, End.cap c))
      (doubled v w' b).1.loops (doubled v w' b).1.chords =
      split (End.leg v 1) (End.cap c) (End.leg v 2) (End.cap a.caps) v (a.caps + 1)
        (End.leg v 0, w', End.cap c) b := rfl
  rw [ea, eb]
  exact (h5.setVertices _ _).compact

theorem Linked.edgeUnzipFrom {a b : Diagram Bool} (h : Linked a b) (v : ℕ) :
    Linked (WFoamB.edgeUnzipFrom v a) (WFoamB.edgeUnzipFrom v b) :=
  ⟨valid_edgeUnzipFrom h.valid v, valid_edgeUnzipFrom h.valid' v,
    parityEq_edgeUnzipFrom h.valid.1 h.valid'.1 h.parity v, agrees_edgeUnzipFrom h v⟩

theorem Linked.discUnzipFrom {a b : Diagram Bool} (h : Linked a b) (v : ℕ) :
    Linked (WFoamB.discUnzipFrom v a) (WFoamB.discUnzipFrom v b) :=
  ⟨valid_discUnzipFrom h.valid v, valid_discUnzipFrom h.valid' v,
    parityEq_discUnzipFrom h.valid.1 h.valid'.1 h.parity v, agrees_discUnzipFrom h v⟩

theorem Linked.unzip {a b : Diagram Bool} (h : Linked a b) (ε : End) :
    Linked (WFoamB.unzip ε a) (WFoamB.unzip ε b) := by
  rcases ε with i | ⟨v, l⟩ | c
  · exact h
  · change Linked (WFoamB.unzip (End.leg v l) a) (WFoamB.unzip (End.leg v l) b)
    by_cases hl : l = 0
    swap
    · rw [unzip_of_ne fun u e => hl (leg_inj.1 e).2, unzip_of_ne fun u e => hl (leg_inj.1 e).2]
      exact h
    subst hl
    rcases hfa : a.strandFrom (End.leg v 0) with _ | sa
    · have hfb : b.strandFrom (End.leg v 0) = none := by
        rw [← Option.not_isSome_iff_eq_none, isSome_strandFrom_eq h.agree.1, hfa]
        decide
      rcases hia : a.strandInto (End.leg v 0) with _ | ⟨x, w, e⟩
      · have hib : ∀ t, b.strandInto (End.leg v 0) = some t → False := fun t ht => by
          obtain ⟨z, hz, -⟩ := strandInto_of_pairs_perm h.agree.1.symm
            (HasSkeleton.nodup_stops h.valid.1) ht
          rw [hia] at hz
          cases hz
        rw [unzip_of_into_not_leg hfa (fun t ht => by rw [hia] at ht; cases ht),
          unzip_of_into_not_leg hfb fun t ht => (hib t ht).elim]
        exact h
      · obtain ⟨⟨x', w', e'⟩, hib, ex⟩ := strandInto_of_pairs_perm h.agree.1
          (HasSkeleton.nodup_stops h.valid'.1) hia
        obtain rfl : x' = x := ex
        rcases x' with i | ⟨v', l'⟩ | c
        · rw [unzip_of_into_not_leg hfa (fun t ht => by
              rw [hia] at ht; cases ht; intro _ _ he; cases he),
            unzip_of_into_not_leg hfb fun t ht => by
              rw [hib] at ht; cases ht; intro _ _ he; cases he]
          exact h
        · rw [show WFoamB.unzip (End.leg v 0) a = _ from unzip_of_into_leg hfa hia,
            show WFoamB.unzip (End.leg v 0) b = _ from unzip_of_into_leg hfb hib]
          split_ifs
          · exact h.edgeUnzipFrom v'
          · exact h
        · rw [unzip_of_into_not_leg hfa (fun t ht => by
              rw [hia] at ht; cases ht; intro _ _ he; cases he),
            unzip_of_into_not_leg hfb fun t ht => by
              rw [hib] at ht; cases ht; intro _ _ he; cases he]
          exact h
    · obtain ⟨sb, hfb, -⟩ :=
        strandFrom_of_pairs_perm h.agree.1 (HasSkeleton.nodup_starts h.valid'.1) hfa
      rw [unzip_of_from hfa, unzip_of_from hfb]
      exact h.edgeUnzipFrom v
  · exact h

theorem Linked.discUnzip {a b : Diagram Bool} (h : Linked a b) (ε : End) :
    Linked (WFoamB.discUnzip ε a) (WFoamB.discUnzip ε b) := by
  rcases ε with i | ⟨v, l⟩ | c
  · exact h
  · change Linked (WFoamB.discUnzip (End.leg v l) a) (WFoamB.discUnzip (End.leg v l) b)
    by_cases hl : l = 0
    swap
    · rw [discUnzip_of_ne fun u e => hl (leg_inj.1 e).2,
        discUnzip_of_ne fun u e => hl (leg_inj.1 e).2]
      exact h
    subst hl
    rcases hfa : a.strandFrom (End.leg v 0) with _ | sa
    · have hfb : b.strandFrom (End.leg v 0) = none := by
        rw [← Option.not_isSome_iff_eq_none, isSome_strandFrom_eq h.agree.1, hfa]
        decide
      rcases hia : a.strandInto (End.leg v 0) with _ | ⟨x, w, e⟩
      · have hib : ∀ t, b.strandInto (End.leg v 0) = some t → False := fun t ht => by
          obtain ⟨z, hz, -⟩ := strandInto_of_pairs_perm h.agree.1.symm
            (HasSkeleton.nodup_stops h.valid.1) ht
          rw [hia] at hz
          cases hz
        rw [discUnzip_of_into_not_cap hfa (fun t ht => by rw [hia] at ht; cases ht),
          discUnzip_of_into_not_cap hfb fun t ht => (hib t ht).elim]
        exact h
      · obtain ⟨⟨x', w', e'⟩, hib, ex⟩ := strandInto_of_pairs_perm h.agree.1
          (HasSkeleton.nodup_stops h.valid'.1) hia
        obtain rfl : x' = x := ex
        rcases x' with i | ⟨v', l'⟩ | c
        · rw [discUnzip_of_into_not_cap hfa (fun t ht => by
              rw [hia] at ht; cases ht; intro _ he; cases he),
            discUnzip_of_into_not_cap hfb fun t ht => by
              rw [hib] at ht; cases ht; intro _ he; cases he]
          exact h
        · rw [discUnzip_of_into_not_cap hfa (fun t ht => by
              rw [hia] at ht; cases ht; intro _ he; cases he),
            discUnzip_of_into_not_cap hfb fun t ht => by
              rw [hib] at ht; cases ht; intro _ he; cases he]
          exact h
        · rw [show WFoamB.discUnzip (End.leg v 0) a = _ from discUnzip_of_into_cap hfa hia,
            show WFoamB.discUnzip (End.leg v 0) b = _ from discUnzip_of_into_cap hfb hib]
          have h₁ := ((h.switchEdge (End.leg v 0)).switchEdge (End.leg v 1)).switchEdge
            (End.leg v 2)
          have hiff := h₁.parity.discUnzippable_iff h₁.valid.1 h₁.valid'.1 v c
          by_cases hc : DiscUnzippable v c (WFoamB.switchEdge (End.leg v 2)
              (WFoamB.switchEdge (End.leg v 1) (WFoamB.switchEdge (End.leg v 0) a)))
          · rw [if_pos hc, if_pos (hiff.1 hc), ← h.parity.2.2.1]
            exact ((h₁.discUnzipFrom v).switchEdge _).switchEdge _
          · rw [if_neg hc, if_neg fun hc' => hc (hiff.2 hc')]
            exact h
    · obtain ⟨sb, hfb, -⟩ :=
        strandFrom_of_pairs_perm h.agree.1 (HasSkeleton.nodup_starts h.valid'.1) hfa
      rw [discUnzip_of_from hfa, discUnzip_of_from hfb]
      exact h.discUnzipFrom v
  · exact h

theorem Linked.unzipAt {a b : Diagram Bool} (h : Linked a b) (ε : End) :
    Linked (WFoamB.unzipAt ε a) (WFoamB.unzipAt ε b) := by
  have hu := (h.unzip ε).parity.2.1
  have key : WFoamB.unzip ε a = a ↔ WFoamB.unzip ε b = b := by
    constructor <;> intro e
    · rcases unzip_eq_or_lt h.valid'.1 ε with e' | lt
      · exact e'
      · rw [e] at hu
        have := h.parity.2.1
        omega
    · rcases unzip_eq_or_lt h.valid.1 ε with e' | lt
      · exact e'
      · rw [e] at hu
        have := h.parity.2.1
        omega
  unfold WFoamB.unzipAt
  by_cases e : WFoamB.unzip ε a = a
  · rw [if_pos e, if_pos (key.1 e)]
    exact h.discUnzip ε
  · rw [if_neg e, if_neg fun e' => e (key.2 e')]
    exact h.unzip ε

theorem Linked.foamAux {a b : Diagram Bool} (h : Linked a b) (i : End ⊕ End ⊕ End) :
    Linked (WFoamB.foamAux i a) (WFoamB.foamAux i b) := by
  rcases i with ε | ε | ε
  · exact h.switchEdge ε
  · exact h.unzipAt ε
  · exact ⟨h.valid.delete ε, h.valid'.delete ε, h.parity.delete h.valid.1 h.valid'.1 ε,
      agrees_delete h ε⟩

theorem Linked.ofoamAux {a b : Diagram Bool} (h : Linked a b)
    (i : (End ⊕ End ⊕ End) ⊕ Unit) :
    Linked (WFoamB.ofoamAux i a) (WFoamB.ofoamAux i b) := by
  rcases i with i | u
  · exact h.foamAux i
  · exact h.wenjugate

/-! ### The congruences -/

/-- Congruent diagrams are equal or are linked, when the relations link and the auxiliary
operations keep linked diagrams linked. -/
theorem linked_of_cong {κ : Type} {M : Diagram σ → Diagram σ → Prop}
    {u : κ → Diagram σ → Diagram σ} (hM : ∀ a b, M a b → Linked a b)
    (hu : ∀ i a b, Linked a b → Linked (u i a) (u i b)) {d d' : Diagram σ}
    (h : Cong M u d d') : d = d' ∨ Linked d d' := by
  have hp : ∀ {a b : Diagram σ}, (a = b ∨ Linked a b) → Linked a.proper b.proper := by
    rintro a b (rfl | hab)
    · exact Linked.refl (valid_proper a)
    · rwa [proper_of_valid hab.valid, proper_of_valid hab.valid']
  refine h (fun a b => a = b ∨ Linked a b) ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    (fun a b hab => Or.inr (hM a b hab)) ?_ ?_ ?_
  · rintro a b (rfl | hab)
    · exact Or.inl rfl
    · exact Or.inr hab.symm
  · rintro a b c (rfl | hab) (rfl | hbc)
    · exact Or.inl rfl
    · exact Or.inr hbc
    · exact Or.inr hab
    · exact Or.inr (hab.trans hbc)
  · intro a a' b b' h1 h2
    exact Or.inr ((hp h1).juxt (hp h2))
  · intro ins out D a b hab
    have hl := (hp hab).rewire D
    refine Or.inr ?_
    unfold properOp
    rw [if_pos hl.valid, if_pos hl.valid']
    exact hl
  · intro i a b hab
    have hl := hu i _ _ (hp hab)
    refine Or.inr ?_
    unfold properOp
    rw [if_pos hl.valid, if_pos hl.valid']
    exact hl

theorem linked_of_wRel {d d' : Diagram Bool} (h : WRel d d') : Linked d d' :=
  ⟨(valid_of_wRel h).1, (valid_of_wRel h).2, h.parityEq, agrees_of_wRel h⟩

/-- The pairing of two flows, of which the second vanishes at the caps, is an invariant of the
classes of `wTF`. -/
theorem pairing_eq_of_mk_eq {d d' : Diagram Bool}
    (h : (Quot.mk _ d : FoamClass WRel foamAux) = Quot.mk _ d') {f g : End → ZMod 2}
    (hf : IsFlow (vertexSet d) d f) (hg : IsFlow (vertexSet d) d g)
    (hc : ∀ c, g (End.cap c) = 0) : pairing f g d = pairing f g d' := by
  rcases linked_of_cong (fun _ _ => linked_of_wRel) (fun i _ _ h => h.foamAux i)
    ((Cong.equivalence _ _).eqvGen_iff.1 (Quot.eqvGen_exact h)) with rfl | hl
  · rfl
  · exact hl.agree.2 f g hf hg hc

/-- The same for the classes of `wTFo`. -/
theorem pairing_eq_of_mk_eq_orientable {d d' : Diagram Bool}
    (h : (Quot.mk _ d : FoamClass ORel ofoamAux) = Quot.mk _ d') {f g : End → ZMod 2}
    (hf : IsFlow (vertexSet d) d f) (hg : IsFlow (vertexSet d) d g)
    (hc : ∀ c, g (End.cap c) = 0) : pairing f g d = pairing f g d' := by
  rcases linked_of_cong (fun _ _ h => linked_of_wRel (Or.inl h)) (fun i _ _ h => h.ofoamAux i)
    ((Cong.equivalence _ _).eqvGen_iff.1 (Quot.eqvGen_exact h)) with rfl | hl
  · rfl
  · exact hl.agree.2 f g hf hg hc

end FlowPairing

end WFoamB
