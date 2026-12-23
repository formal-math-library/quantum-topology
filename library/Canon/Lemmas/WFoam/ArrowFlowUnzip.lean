import Canon.Lemmas.WFoam.ArrowFlow

/-!
# Flows on foam skeleta: the unzip of an edge between two vertices

The unzip of an edge between two vertices replaces the edge by two copies and joins strands
at four legs. Joining strands at the ends of a list is treated in general
(`ArrowFlow.fuseAll_spec`): either a closed component appears, or the flows along the new
strands are the flows along the old ones that take prescribed values at the joined ends.
The weights of the terms of the unzip, added over all ways to distribute the arrow ends of
the edge between its two copies, give the weight of the diagram for the pair of functions
whose value at each stem is the sum of its values at the two other legs
(`ArrowFlow.edgeUnzip_spec`, `ArrowFlow.sum_splitWord`, `ArrowFlow.uPb_leg_zero`).

Over a field in which `2 ≠ 0`, whether an edge between two stems can be unzipped is read
off the class of the diagram (`ArrowFlow.edgeUnzippable_iff`): the sign of the edge gives
the condition on the types of the two vertices. The pair of vertices whose stems are joined
by the edge that is unzipped at a given end is chosen from the class (`ArrowFlow.kPair`),
and gives the terms of the unzip at this end (`ArrowFlow.unzip_of_kPair`). The unzip of a
capped edge and the proof that the unzip preserves the subspace on which all weights vanish
are in `ArrowFlowDisc`.

The file begins with the facts on which this rests: the types of the vertices that remain
when two are removed (`ArrowFlow.getD_eraseIdx_pair`); the weights of the two copies of the
word of an unzipped edge, added over all distributions of its arrow ends
(`ArrowFlow.sum_splitWord`), and their numbers of wens
(`ArrowFlow.wenCount_of_mem_splitWord`); the sign of an edge between two stems
(`ArrowFlow.chi_eq_neg_one_iff`); and the unzip of a valid diagram at an end of an edge
between two vertices that can be unzipped (`ArrowFlow.unzip_of_edgeUnzippable`).
-/

namespace WFoamB

open Diagram

namespace ArrowFlow

variable {K : Type*} [Field K]

/-! ### The types of the vertices that remain after two are removed -/

/-- The type of a vertex other than `v` and `v'` is found at its new number after these two
vertices are removed. -/
theorem getD_eraseIdx_pair (vs : List Bool) {v v' u : ℕ} (hvv : v ≠ v') (hu : u ≠ v)
    (hu' : u ≠ v') :
    ((vs.eraseIdx (max v v')).eraseIdx (min v v')).getD (shiftDown [v, v'] u) true =
      vs.getD u true := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eraseIdx,
    List.getElem?_eraseIdx, List.getElem?_eraseIdx, shiftDown_pair]
  congr 1
  rcases lt_or_gt_of_ne hvv with h | h
  · rw [max_eq_right h.le, min_eq_left h.le]
    by_cases h1 : v < u <;> by_cases h2 : v' < u
    · rw [if_pos h1, if_pos h2, if_neg (by omega), if_neg (by omega)]
      congr 1
      omega
    · rw [if_pos h1, if_neg h2, if_neg (by omega), if_pos (by omega)]
      congr 1
      omega
    · omega
    · rw [if_neg h1, if_neg h2, if_pos (by omega), if_pos (by omega)]
      rfl
  · rw [max_eq_left h.le, min_eq_right h.le]
    by_cases h1 : v < u <;> by_cases h2 : v' < u
    · rw [if_pos h1, if_pos h2, if_neg (by omega), if_neg (by omega)]
      congr 1
      omega
    · omega
    · rw [if_neg h1, if_pos h2, if_neg (by omega), if_pos (by omega)]
      congr 1
      omega
    · rw [if_neg h1, if_neg h2, if_pos (by omega), if_pos (by omega)]
      rfl

/-! ### The words of the two copies of an unzipped edge -/

/-- The weights of the two copies of a word, added over all ways to distribute its arrow
ends, give the weight of the word for the sums of the values. -/
theorem sum_splitWord (Φ₁ Γ₁ Φ₂ Γ₂ : K) (w : List Mark) :
    ((ArrowOp.splitWord w).map fun q => wordWt Φ₁ Γ₁ q.1 * wordWt Φ₂ Γ₂ q.2).sum =
      wordWt (Φ₁ + Φ₂) (Γ₁ + Γ₂) w := by
  induction w generalizing Φ₁ Φ₂ with
  | nil => simp [ArrowOp.splitWord]
  | cons x t ih =>
    rcases mark_cases x with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
    · have hx : Mark.over c ≠ Mark.wen := Sum.inl_ne_inr
      unfold ArrowOp.splitWord
      rw [if_neg hx, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map,
        wordWt_over, ← ih, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        wordWt_over]
      ring
    · have hx : Mark.under c ≠ Mark.wen := Sum.inl_ne_inr
      unfold ArrowOp.splitWord
      rw [if_neg hx, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map,
        wordWt_under, ← ih, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        wordWt_under]
      ring
    · unfold ArrowOp.splitWord
      rw [if_pos rfl, List.map_map, wordWt_wen, neg_add, ← ih]
      rfl

/-- In every distribution of the arrow ends of a word, both copies carry all the wens of the
word. -/
theorem wenCount_of_mem_splitWord {w : List Mark} {q : List Mark × List Mark}
    (hq : q ∈ ArrowOp.splitWord w) : wenCount q.1 = wenCount w ∧ wenCount q.2 = wenCount w := by
  induction w generalizing q with
  | nil =>
    unfold ArrowOp.splitWord at hq
    rw [List.mem_singleton] at hq
    subst hq
    exact ⟨rfl, rfl⟩
  | cons x t ih =>
    unfold ArrowOp.splitWord at hq
    rcases mark_cases x with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
    · have hx : Mark.over c ≠ Mark.wen := Sum.inl_ne_inr
      rw [if_neg hx] at hq
      obtain ⟨p, hp, hq⟩ := List.mem_flatMap.1 hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · simp only [wenCount_over]
        exact ih hp
      · simp only [wenCount_over]
        exact ih hp
    · have hx : Mark.under c ≠ Mark.wen := Sum.inl_ne_inr
      rw [if_neg hx] at hq
      obtain ⟨p, hp, hq⟩ := List.mem_flatMap.1 hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · simp only [wenCount_under]
        exact ih hp
      · simp only [wenCount_under]
        exact ih hp
    · rw [if_pos rfl] at hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      simp only [wenCount_wen, (ih hp).1, (ih hp).2, and_self]

/-! ### The sign of an edge between two stems -/

/-- Outside characteristic two, the sign of an edge between the stems of two vertices is
`-1` exactly when the edge satisfies the condition on the types of the vertices and the
parity of the wens under which it can be unzipped. -/
theorem chi_eq_neg_one_iff (h2 : (2 : K) ≠ 0) (vs : List Bool) (v v' : ℕ) (w : List Mark) :
    chi K vs (End.leg v 0, w, End.leg v' 0) = -1 ↔
      ((vs.getD v true = vs.getD v' true) ↔ wenCount w % 2 = 1) := by
  have h1 : (1 : K) ≠ -1 := by
    intro h
    apply h2
    linear_combination h
  unfold chi
  simp only [tau_leg]
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (wenCount w) with hp | hp <;> rw [hp] <;>
    cases vs.getD v true <;> cases vs.getD v' true <;> simp [h1]

/-! ### The caps of a diagram -/

/-- Reversing an edge keeps the number of caps. -/
theorem caps_switch {σ : Type} (flip : σ → σ) (ε : End) (d : Diagram σ) :
    (d.switch flip ε).caps = d.caps := by
  unfold Diagram.switch
  split <;> rfl

/-- A cap among the ends of the skeleton of a diagram has a number below the number of caps. -/
theorem lt_of_cap_mem_skeletonEnds {σ : Type} {d : Diagram σ} {c : ℕ}
    (h : End.cap c ∈ d.skeletonEnds) : c < d.caps := by
  unfold skeletonEnds at h
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨k, -, hk⟩ := List.mem_map.1 h
      exact absurd hk Sum.inl_ne_inr
    · obtain ⟨a, -, h⟩ := List.mem_flatMap.1 h
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with h | h | h <;> exact absurd h.symm (leg_ne_cap _ _ _)
  · obtain ⟨k, hk, hk'⟩ := List.mem_map.1 h
    have : k = c := Sum.inr.inj (Sum.inr.inj hk')
    exact this ▸ List.mem_range.1 hk

/-! ### The terms of the unzip of an edge between two vertices -/

/-- The unzip, from the stem of the first vertex, of an edge between two vertices that can be
unzipped. -/
theorem unzipFrom_of_edgeUnzippable {d : Diagram Unit} {a b : ℕ} (hu : EdgeUnzippable a b d)
    {w : List Mark} (hs : d.strandFrom (End.leg a 0) = some (End.leg a 0, w, End.leg b 0)) :
    ArrowOp.unzipFrom a d =
      (ArrowOp.splitWord w).map fun q => (1, edgeUnzipWith a b q.1 q.2 d) := by
  unfold ArrowOp.unzipFrom
  rw [hs]
  change (if (0 : Leg) = 0 ∧ EdgeUnzippable a b d then _ else _) = _
  rw [if_pos ⟨rfl, hu⟩]

/-- The unzip of an edge between the stems of two vertices that can be unzipped, at either
of its ends. -/
theorem unzip_of_edgeUnzippable {d : Diagram Unit} (hd : d.Valid) {a b : ℕ}
    (hu : EdgeUnzippable a b d) {ε : End} (hε : ε = End.leg a 0 ∨ ε = End.leg b 0)
    {w : List Mark} (hs : d.strandFrom (End.leg a 0) = some (End.leg a 0, w, End.leg b 0)) :
    ArrowOp.unzip ε d = (ArrowOp.splitWord w).map fun q => (1, edgeUnzipWith a b q.1 q.2 d) := by
  obtain ⟨hm, -⟩ := strandFrom_some hs
  rcases hε with rfl | rfl
  · change (if (0 : Leg) = 0 then
      (match d.strandFrom (End.leg a 0), d.strandInto (End.leg a 0) with
      | some _, _ => ArrowOp.unzipFrom a d
      | none, some (End.leg v' l', _, _) =>
        if l' = 0 then ArrowOp.unzipFrom v' d else [(1, d)]
      | none, some (End.cap c, _, _) =>
        if DiscUnzippable a c
            (((d.switch id (End.leg a 0)).switch id (End.leg a 1)).switch id (End.leg a 2)) then
          (ArrowOp.unzipFrom a
            (((d.switch id (End.leg a 0)).switch id (End.leg a 1)).switch id
              (End.leg a 2))).map
            fun t => (t.1, (t.2.switch id (End.cap c)).switch id (End.cap d.caps))
        else [(1, d)]
      | _, _ => [(1, d)]) else [(1, d)]) = _
    rw [if_pos rfl, hs]
    exact unzipFrom_of_edgeUnzippable hu hs
  · have hfrom : d.strandFrom (End.leg b 0) = none := by
      cases h : d.strandFrom (End.leg b 0) with
      | none => rfl
      | some x =>
        obtain ⟨hx, hx1⟩ := strandFrom_some h
        exact absurd hx1 (start_ne_stop_of_valid hd hx hm)
    have hinto : d.strandInto (End.leg b 0) = some (End.leg a 0, w, End.leg b 0) :=
      strandInto_eq_some (sep2_of_valid hd) hm rfl
    change (if (0 : Leg) = 0 then
      (match d.strandFrom (End.leg b 0), d.strandInto (End.leg b 0) with
      | some _, _ => ArrowOp.unzipFrom b d
      | none, some (End.leg v' l', _, _) =>
        if l' = 0 then ArrowOp.unzipFrom v' d else [(1, d)]
      | none, some (End.cap c, _, _) =>
        if DiscUnzippable b c
            (((d.switch id (End.leg b 0)).switch id (End.leg b 1)).switch id (End.leg b 2)) then
          (ArrowOp.unzipFrom b
            (((d.switch id (End.leg b 0)).switch id (End.leg b 1)).switch id
              (End.leg b 2))).map
            fun t => (t.1, (t.2.switch id (End.cap c)).switch id (End.cap d.caps))
        else [(1, d)]
      | _, _ => [(1, d)]) else [(1, d)]) = _
    rw [if_pos rfl, hfrom, hinto]
    change (if (0 : Leg) = 0 then ArrowOp.unzipFrom a d else [(1, d)]) = _
    rw [if_pos rfl]
    exact unzipFrom_of_edgeUnzippable hu hs

/-! ### Joining strands at several ends -/

open Classical in
/-- The keys of the strand that stops at the end `ε` and of the strand that starts there, read
off the keys of the strands. -/
noncomputable def kstep (ε : End) (M : Multiset (End × K × End)) :
    Option ((End × K × End) × (End × K × End)) :=
  if h : ∃ p : (End × K × End) × (End × K × End),
      p.1 ∈ M ∧ p.2 ∈ M ∧ p.1.2.2 = ε ∧ p.2.1 = ε then
    some (Classical.choose h) else none

/-- For strands with different starts and different stops, the keys read off at `ε` are the keys
of the strand that stops at `ε` and of the strand that starts there. -/
theorem kstep_eq {vs : List Bool} {L : List Strand} (hsep : Sep2 L) {x y : Strand} {ε : End}
    (hx : x ∈ L) (hxε : x.2.2 = ε) (hy : y ∈ L) (hyε : y.1 = ε) :
    kstep ε ((L.map (key K vs) : List _) : Multiset (End × K × End)) =
      some (key K vs x, key K vs y) := by
  unfold kstep
  have h : ∃ p : (End × K × End) × (End × K × End),
      p.1 ∈ ((L.map (key K vs) : List _) : Multiset (End × K × End)) ∧
      p.2 ∈ ((L.map (key K vs) : List _) : Multiset (End × K × End)) ∧
      p.1.2.2 = ε ∧ p.2.1 = ε :=
    ⟨(key K vs x, key K vs y), Multiset.mem_coe.2 (List.mem_map.2 ⟨x, hx, rfl⟩),
      Multiset.mem_coe.2 (List.mem_map.2 ⟨y, hy, rfl⟩), hxε, hyε⟩
  rw [dif_pos h]
  obtain ⟨h1, h2, h3, h4⟩ := Classical.choose_spec h
  obtain ⟨x', hx', e1⟩ := List.mem_map.1 (Multiset.mem_coe.1 h1)
  obtain ⟨y', hy', e2⟩ := List.mem_map.1 (Multiset.mem_coe.1 h2)
  have hxx : x' = x := by
    refine hsep.eq_of_stop hx' hx ?_
    rw [← e1] at h3
    exact h3.trans hxε.symm
  have hyy : y' = y := by
    refine hsep.eq_of_start hy' hy ?_
    rw [← e2] at h4
    exact h4.trans hyε.symm
  rw [hxx] at e1
  rw [hyy] at e2
  rw [e1, e2]

open Classical in
/-- The keys of the strands after joining at the ends of a list, one after the other, read
off the keys of the strands; `none` when a closed component appears. -/
noncomputable def kfuseAll :
    List End → Multiset (End × K × End) → Option (Multiset (End × K × End))
  | [], M => some M
  | ε :: es, M =>
    match kstep ε M with
    | some p =>
      if p.1.1 = ε then none else kfuseAll es (kmerge p.1 p.2 ::ₘ (M.erase p.1).erase p.2)
    | none => none

open Classical in
/-- The pair of functions on the ends that induces `θ` after joining at the ends of a list:
at each of these ends, the value that the flow along the strand that stops there
prescribes. -/
noncomputable def pbAll :
    List End → Multiset (End × K × End) → (End → K × K) → End → K × K
  | [], _, θ => θ
  | ε :: es, M, θ =>
    match kstep ε M with
    | some p =>
      Function.update (pbAll es (kmerge p.1 p.2 ::ₘ (M.erase p.1).erase p.2) θ) ε
        (p.1.2.1 * (pbAll es (kmerge p.1 p.2 ::ₘ (M.erase p.1).erase p.2) θ p.1.1).1,
          (pbAll es (kmerge p.1 p.2 ::ₘ (M.erase p.1).erase p.2) θ p.1.1).2)
    | none => θ

/-- Joining the strands at an end does not remove closed components. -/
theorem loops_fuse_ne_nil {σ : Type} (ε : End) {d : Diagram σ} (h : d.loops ≠ []) :
    (fuse ε d).loops ≠ [] := by
  unfold fuse
  split
  · split_ifs
    · exact List.cons_ne_nil _ _
    · exact h
  · exact h
  · exact h

/-- Joining the strands at the ends of a list does not remove closed components. -/
theorem loops_foldl_fuse_ne_nil {σ : Type} (es : List End) :
    ∀ {d : Diagram σ}, d.loops ≠ [] → (es.foldl (fun d ε => fuse ε d) d).loops ≠ [] := by
  induction es with
  | nil => exact fun h => h
  | cons ε es ih => exact fun h => ih (loops_fuse_ne_nil ε h)

open Classical in
/-- Joining two different strands `x` and `y` of a list at the end `ε`: the keys, the starts
and the stops of the new list. -/
theorem fuse_step (vs : List Bool) {L : List Strand} (hsep : Sep2 L) {x y : Strand} {ε : End}
    (hx : x ∈ L) (hxε : x.2.2 = ε) (hy : y ∈ L) (hyε : y.1 = ε) (hne : x ≠ y) :
    Sep2 ((x.1, x.2.1 ++ y.2.1, y.2.2) :: (L.erase x).erase y) ∧
      ((((x.1, x.2.1 ++ y.2.1, y.2.2) :: (L.erase x).erase y).map (key K vs) : List _) :
        Multiset (End × K × End)) = kmerge (key K vs x) (key K vs y) ::ₘ
          (((L.map (key K vs) : List _) : Multiset (End × K × End)).erase (key K vs x)).erase
            (key K vs y) ∧
      (∀ e, e ∈ ((x.1, x.2.1 ++ y.2.1, y.2.2) :: (L.erase x).erase y).map (fun s => s.2.2) ↔
        e ∈ L.map (fun s => s.2.2) ∧ e ≠ ε) ∧
      ∀ e, e ∈ ((x.1, x.2.1 ++ y.2.1, y.2.2) :: (L.erase x).erase y).map (fun s => s.1) ↔
        e ∈ L.map (fun s => s.1) ∧ e ≠ ε := by
  have hperm := perm_cons_cons_erase hx hy hne
  have hsep' := (Sep2.perm hperm).1 hsep
  obtain ⟨hx1, hy2, hrest⟩ := sep2_cons_cons hsep' hxε hyε
  obtain ⟨s1, s2⟩ := hsep'
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at s1 s2
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [List.map_cons, List.nodup_cons]
    exact ⟨s1.1.2, s1.2.2⟩
  · simp only [List.map_cons, List.nodup_cons]
    exact ⟨s2.2.1, s2.2.2⟩
  · have hk : ((L.map (key K vs) : List _) : Multiset (End × K × End)) =
        key K vs x ::ₘ key K vs y ::ₘ
          ((((L.erase x).erase y).map (key K vs) : List _) : Multiset (End × K × End)) := by
      rw [Multiset.cons_coe, Multiset.cons_coe, Multiset.coe_eq_coe]
      exact hperm.map _
    rw [hk, Multiset.erase_cons_head, Multiset.erase_cons_head, List.map_cons,
      ← Multiset.cons_coe]
    congr 1
    unfold key kmerge
    rw [chi_merge (K := K) vs (hxε.trans hyε.symm)]
  · intro e
    rw [(hperm.map _).mem_iff]
    simp only [List.map_cons, List.mem_cons, hxε]
    constructor
    · rintro (h | h)
      · exact ⟨Or.inr (Or.inl h), fun h' => hy2 (h.symm.trans h')⟩
      · refine ⟨Or.inr (Or.inr h), fun h' => ?_⟩
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
        exact (hrest s hs).2 h'
    · rintro ⟨h | h | h, h'⟩
      · exact absurd h h'
      · exact Or.inl h
      · exact Or.inr h
  · intro e
    rw [(hperm.map _).mem_iff]
    simp only [List.map_cons, List.mem_cons, hyε]
    constructor
    · rintro (h | h)
      · exact ⟨Or.inl h, fun h' => hx1 (h.symm.trans h')⟩
      · refine ⟨Or.inr (Or.inr h), fun h' => ?_⟩
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
        exact (hrest s hs).1 h'
    · rintro ⟨h | h | h, h'⟩
      · exact Or.inl h
      · exact absurd h h'
      · exact Or.inr h

/-- Joining at the ends of a list gives `none` if the strand that stops at the first end also
starts there. -/
theorem kfuseAll_cons_loop {ε : End} {es : List End} {M : Multiset (End × K × End)}
    {p : (End × K × End) × (End × K × End)} (hk : kstep ε M = some p) (h : p.1.1 = ε) :
    kfuseAll (ε :: es) M = none := by
  simp only [kfuseAll, hk, if_pos h]

open Classical in
/-- Joining at the ends of a list: the keys of the two strands at the first end are replaced by
the key of the joined strand, and the joining continues at the other ends. -/
theorem kfuseAll_cons {ε : End} {es : List End} {M : Multiset (End × K × End)}
    {p : (End × K × End) × (End × K × End)} (hk : kstep ε M = some p) (h : p.1.1 ≠ ε) :
    kfuseAll (ε :: es) M = kfuseAll es (kmerge p.1 p.2 ::ₘ (M.erase p.1).erase p.2) := by
  simp only [kfuseAll, hk, if_neg h]

open Classical in
/-- The pair of functions for joining at the ends of a list: at the first end, the value that the
flow along the strand that stops there prescribes; elsewhere, the pair of functions for joining at
the other ends. -/
theorem pbAll_cons {ε : End} {es : List End} {M : Multiset (End × K × End)}
    {p : (End × K × End) × (End × K × End)} (hk : kstep ε M = some p) (θ : End → K × K) :
    pbAll (ε :: es) M θ =
      Function.update (pbAll es (kmerge p.1 p.2 ::ₘ (M.erase p.1).erase p.2) θ) ε
        (p.1.2.1 * (pbAll es (kmerge p.1 p.2 ::ₘ (M.erase p.1).erase p.2) θ p.1.1).1,
          (pbAll es (kmerge p.1 p.2 ::ₘ (M.erase p.1).erase p.2) θ p.1.1).2) := by
  simp only [pbAll, hk]

open Classical in
/-- Joining the strands of a diagram at the ends of a list, one after the other, each end
being both a stop and a start: either a closed component appears, or the closed components
are the old ones, the keys of the new strands are given by the keys of the old ones, no
strand starts or stops at the listed ends any more, and a pair of functions is a flow along
the new strands exactly when its pullback is a flow along the old ones, with the same
weight; the pullback is a flow along every old strand that stops at a listed end. -/
theorem fuseAll_spec (vs : List Bool) : ∀ (es : List End) (D : Diagram Unit),
    Sep2 D.strands → es.Nodup → (∀ ε ∈ es, ε ∈ D.stops ∧ ε ∈ D.starts) →
    (kfuseAll es ((D.strands.map (key K vs) : List _) : Multiset (End × K × End)) = none →
      (es.foldl (fun d ε => fuse ε d) D).loops ≠ []) ∧
    ∀ M', kfuseAll es ((D.strands.map (key K vs) : List _) : Multiset (End × K × End)) =
        some M' →
      (es.foldl (fun d ε => fuse ε d) D).loops = D.loops ∧
      (((es.foldl (fun d ε => fuse ε d) D).strands.map (key K vs) : List _) :
        Multiset (End × K × End)) = M' ∧
      (∀ e, e ∈ (es.foldl (fun d ε => fuse ε d) D).stops ↔ e ∈ D.stops ∧ e ∉ es) ∧
      (∀ e, e ∈ (es.foldl (fun d ε => fuse ε d) D).starts ↔ e ∈ D.starts ∧ e ∉ es) ∧
      ∀ θ : End → K × K,
        (SFlow θ vs (es.foldl (fun d ε => fuse ε d) D).strands ↔
          SFlow (pbAll es ((D.strands.map (key K vs) : List _) : Multiset (End × K × End)) θ)
            vs D.strands) ∧
        SWt θ vs (es.foldl (fun d ε => fuse ε d) D).strands =
          SWt (pbAll es ((D.strands.map (key K vs) : List _) : Multiset (End × K × End)) θ)
            vs D.strands ∧
        (∀ e ∉ es,
          pbAll es ((D.strands.map (key K vs) : List _) : Multiset (End × K × End)) θ e = θ e) ∧
        ∀ s ∈ D.strands, s.2.2 ∈ es →
          (pbAll es ((D.strands.map (key K vs) : List _) : Multiset (End × K × End)) θ s.2.2).1 =
            chi K vs s *
              (pbAll es ((D.strands.map (key K vs) : List _) : Multiset (End × K × End)) θ s.1).1 ∧
          (pbAll es ((D.strands.map (key K vs) : List _) : Multiset (End × K × End)) θ s.2.2).2 =
            (pbAll es ((D.strands.map (key K vs) : List _) : Multiset (End × K × End)) θ
              s.1).2 := by
  intro es
  induction es with
  | nil =>
    intro D _ _ _
    refine ⟨fun h => (Option.some_ne_none _ h).elim, fun M' hM' => ?_⟩
    have hM : ((D.strands.map (key K vs) : List _) : Multiset (End × K × End)) = M' :=
      Option.some.inj hM'
    refine ⟨rfl, hM, fun e => ⟨fun h => ⟨h, List.not_mem_nil⟩, fun h => h.1⟩,
      fun e => ⟨fun h => ⟨h, List.not_mem_nil⟩, fun h => h.1⟩, fun θ => ⟨Iff.rfl, rfl,
        fun e _ => rfl, fun s _ hs => absurd hs List.not_mem_nil⟩⟩
  | cons ε es ih =>
    intro D hsep hnd hmem
    obtain ⟨x, hx, hxε⟩ := List.mem_map.1 (hmem ε List.mem_cons_self).1
    obtain ⟨y, hy, hyε⟩ := List.mem_map.1 (hmem ε List.mem_cons_self).2
    have hk := kstep_eq (K := K) (vs := vs) hsep hx hxε hy hyε
    rw [List.foldl_cons]
    by_cases hx1 : x.1 = ε
    · have hloop : (fuse ε D).loops ≠ [] := by
        rw [fuse_of_eq hsep hx hxε hx1]
        exact List.cons_ne_nil _ _
      have hnone := kfuseAll_cons_loop (es := es) hk hx1
      exact ⟨fun _ => loops_foldl_fuse_ne_nil es hloop, fun M' hM' => by
        rw [hnone] at hM'; cases hM'⟩
    · have hne : x ≠ y := fun h => hx1 (by rw [h]; exact hyε)
      have hfuse := fuse_of_ne hsep hx hxε hy hyε hne
      have hperm := perm_cons_cons_erase hx hy hne
      obtain ⟨hx1', hy2, hrest⟩ := sep2_cons_cons ((Sep2.perm hperm).1 hsep) hxε hyε
      obtain ⟨hsep₁, hkeys₁, hstops₁, hstarts₁⟩ := fuse_step (K := K) vs hsep hx hxε hy hyε hne
      have hcons := kfuseAll_cons (es := es) hk hx1
      have hpb := pbAll_cons (es := es) hk
      rw [hcons]
      rw [hfuse]
      have hD₁ : (D.setStrands ((x.1, x.2.1 ++ y.2.1, y.2.2) ::
          (D.strands.erase x).erase y)).strands =
          (x.1, x.2.1 ++ y.2.1, y.2.2) :: (D.strands.erase x).erase y := rfl
      have hmem₁ : ∀ ε' ∈ es, ε' ∈ (D.setStrands ((x.1, x.2.1 ++ y.2.1, y.2.2) ::
          (D.strands.erase x).erase y)).stops ∧ ε' ∈ (D.setStrands ((x.1, x.2.1 ++ y.2.1, y.2.2) ::
          (D.strands.erase x).erase y)).starts := by
        intro ε' hε'
        have hne' : ε' ≠ ε := fun h => (List.nodup_cons.1 hnd).1 (h ▸ hε')
        exact ⟨(hstops₁ ε').2 ⟨(hmem ε' (List.mem_cons_of_mem _ hε')).1, hne'⟩,
          (hstarts₁ ε').2 ⟨(hmem ε' (List.mem_cons_of_mem _ hε')).2, hne'⟩⟩
      obtain ⟨ih1, ih2⟩ := ih (D.setStrands ((x.1, x.2.1 ++ y.2.1, y.2.2) ::
          (D.strands.erase x).erase y)) hsep₁ (List.nodup_cons.1 hnd).2 hmem₁
      rw [hD₁, hkeys₁] at ih1 ih2
      refine ⟨ih1, fun M' hM' => ?_⟩
      obtain ⟨j1, j2, j3, j4, j5⟩ := ih2 M' hM'
      refine ⟨j1, j2, fun e => ?_, fun e => ?_, fun θ => ?_⟩
      · rw [j3 e, List.mem_cons, not_or]
        exact ⟨fun h => ⟨((hstops₁ e).1 h.1).1, ((hstops₁ e).1 h.1).2, h.2⟩,
          fun h => ⟨(hstops₁ e).2 ⟨h.1, h.2.1⟩, h.2.2⟩⟩
      · rw [j4 e, List.mem_cons, not_or]
        exact ⟨fun h => ⟨((hstarts₁ e).1 h.1).1, ((hstarts₁ e).1 h.1).2, h.2⟩,
          fun h => ⟨(hstarts₁ e).2 ⟨h.1, h.2.1⟩, h.2.2⟩⟩
      · obtain ⟨t1, t2, t3, t4⟩ := j5 θ
        rw [hpb θ]
        set θ₁ := pbAll es (kmerge (key K vs x) (key K vs y) ::ₘ
          (((D.strands.map (key K vs) : List _) : Multiset (End × K × End)).erase
            (key K vs x)).erase (key K vs y)) θ with hθ₁
        have hfs := sflow_fuse θ₁ vs hxε hyε hx1' hy2 hrest
        have hval : ((key K vs x, key K vs y).1.2.1 * (θ₁ (key K vs x, key K vs y).1.1).1,
            (θ₁ (key K vs x, key K vs y).1.1).2) = (chi K vs x * (θ₁ x.1).1, (θ₁ x.1).2) := rfl
        rw [hval]
        have hupd : ∀ e, e ≠ ε →
            Function.update θ₁ ε (chi K vs x * (θ₁ x.1).1, (θ₁ x.1).2) e = θ₁ e :=
          fun e he => Function.update_of_ne he _ _
        have hself : Function.update θ₁ ε (chi K vs x * (θ₁ x.1).1, (θ₁ x.1).2) ε =
            (chi K vs x * (θ₁ x.1).1, (θ₁ x.1).2) := Function.update_self _ _ _
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [t1, hfs.1, ← SFlow.perm hperm]
        · rw [t2, hfs.2, ← SWt.perm _ _ hperm]
        · intro e he
          rw [List.mem_cons, not_or] at he
          rw [hupd e he.1]
          exact t3 e he.2
        · intro s hs hs2
          rcases List.mem_cons.1 (hperm.mem_iff.1 hs) with rfl | hs'
          · rw [hxε, hself, hupd _ hx1']
            exact ⟨rfl, rfl⟩
          · rcases List.mem_cons.1 hs' with rfl | hs''
            · have hy2es : s.2.2 ∈ es := by
                rcases List.mem_cons.1 hs2 with h | h
                · exact absurd h hy2
                · exact h
              have hm := t4 (x.1, x.2.1 ++ s.2.1, s.2.2) List.mem_cons_self hy2es
              rw [chi_merge (K := K) vs (hxε.trans hyε.symm)] at hm
              rw [hupd _ hy2, hyε, hself]
              exact ⟨by rw [hm.1]; ring, hm.2⟩
            · have hs2es : s.2.2 ∈ es := by
                rcases List.mem_cons.1 hs2 with h | h
                · exact absurd h (hrest s hs'').2
                · exact h
              rw [hupd _ (hrest s hs'').1, hupd _ (hrest s hs'').2]
              exact t4 s (List.mem_cons_of_mem _ hs'') hs2es

/-! ### The sign of an edge between two vertices -/

/-- The sign of a strand between two vertices whose types and number of wens satisfy the
condition for an unzip. -/
theorem chi_of_parity (vs : List Bool) {v v' : ℕ} {w : List Mark} (l l' : Leg)
    (h : (vs.getD v true = vs.getD v' true) ↔ wenCount w % 2 = 1) :
    chi K vs (End.leg v l, w, End.leg v' l') = -1 := by
  unfold chi
  simp only [tau_leg]
  rcases Nat.even_or_odd (wenCount w) with he | ho
  · have hne : ¬ wenCount w % 2 = 1 := by
      rw [Nat.even_iff] at he
      omega
    have hb := mt h.1 hne
    rw [he.neg_one_pow]
    cases h1 : vs.getD v true <;> cases h2 : vs.getD v' true
    · rw [h1, h2] at hb
      exact absurd rfl hb
    · simp
    · simp
    · rw [h1, h2] at hb
      exact absurd rfl hb
  · have hb := h.2 (Nat.odd_iff.1 ho)
    rw [ho.neg_one_pow, ← hb]
    cases h1 : vs.getD v true <;> simp

/-! ### The unzip of an edge between two vertices -/

/-- In a valid diagram no strand stops at an end where a strand starts. -/
theorem not_mem_stops_of_mem_starts {σ : Type} {d : Diagram σ} (hd : d.Valid) {e : End}
    (h : e ∈ d.starts) : e ∉ d.stops := by
  intro h'
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
  obtain ⟨s', hs', he⟩ := List.mem_map.1 h'
  exact start_ne_stop_of_valid hd hs hs' he.symm

/-- The starts of the strands of a valid diagram other than `S` are the starts other than the
start of `S`. -/
theorem mem_starts_erase {σ : Type} {d : Diagram σ} (hd : d.Valid) {S : Strand}
    (hS : S ∈ d.strands) {e : End} :
    e ∈ (d.strands.erase S).map (fun s => s.1) ↔ e ∈ d.starts ∧ e ≠ S.1 := by
  have hp := (List.perm_cons_erase hS).map (fun s : Strand => s.1)
  constructor
  · intro h
    refine ⟨hp.mem_iff.2 (List.mem_cons_of_mem _ h), ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
    exact ((ends_erase_of_valid hd hS).2 t ht).1
  · rintro ⟨h, hne⟩
    rcases List.mem_cons.1 (hp.mem_iff.1 h) with h' | h'
    · exact absurd h' hne
    · exact h'

/-- The stops of the strands of a valid diagram other than `S` are the stops other than the stop
of `S`. -/
theorem mem_stops_erase {σ : Type} {d : Diagram σ} (hd : d.Valid) {S : Strand}
    (hS : S ∈ d.strands) {e : End} :
    e ∈ (d.strands.erase S).map (fun s => s.2.2) ↔ e ∈ d.stops ∧ e ≠ S.2.2 := by
  have hp := (List.perm_cons_erase hS).map (fun s : Strand => s.2.2)
  constructor
  · intro h
    refine ⟨hp.mem_iff.2 (List.mem_cons_of_mem _ h), ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
    exact ((ends_erase_of_valid hd hS).2 t ht).2.2.2
  · rintro ⟨h, hne⟩
    rcases List.mem_cons.1 (hp.mem_iff.1 h) with h' | h'
    · exact absurd h' hne
    · exact h'

/-- The renumbering after the removal of two of the first `n` numbers sends the others to the
first `n - 2` numbers. -/
theorem shiftDown_pair_lt {n v v' u : ℕ} (hv : v < n) (hv' : v' < n) (hvv : v ≠ v') (hu : u < n)
    (huv : u ≠ v) (huv' : u ≠ v') : shiftDown [v, v'] u < n - 2 := by
  rw [shiftDown_pair]
  split_ifs <;> omega

/-- The renumbering after the removal of two numbers is injective on the other numbers. -/
theorem shiftDown_pair_inj {v v' a b : ℕ} (hvv : v ≠ v')
    (h : shiftDown [v, v'] a = shiftDown [v, v'] b) (ha : a ≠ v) (ha' : a ≠ v') (hb : b ≠ v)
    (hb' : b ≠ v') : a = b := by
  revert h
  rw [shiftDown_pair, shiftDown_pair]
  split_ifs <;> intro h <;> omega

/-- Each of the first `n - 2` numbers is the new number of one of the first `n` numbers, after the
removal of two of them. -/
theorem exists_shiftDown_pair {n v v' u' : ℕ} (hv : v < n) (hv' : v' < n) (hvv : v ≠ v')
    (hu' : u' < n - 2) : ∃ u, u < n ∧ u ≠ v ∧ u ≠ v' ∧ shiftDown [v, v'] u = u' := by
  have h := (map_shiftDown_pair_perm hv hv' hvv).mem_iff.2 (List.mem_range.2 hu')
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h
  obtain ⟨h1, h2, h3⟩ := mem_erase_erase_range.1 hu
  exact ⟨u, h3, h2, h1, rfl⟩

section Unzip

variable (v v' : ℕ)

/-- The ends at which the strands are joined in the unzip of the edge from the stem of the
vertex `v` to the stem of the vertex `v'`. -/
def uEs : List End := [End.leg v 1, End.leg v' 1, End.leg v 2, End.leg v' 2]

/-- The renumbering of the vertices after the removal of `v` and `v'`. -/
def uRho : End → End := End.map id (shiftDown [v, v']) id

open Classical in
/-- The keys of the strands after the edge between the stems is replaced by its two
copies, from the keys of the strands. -/
noncomputable def uM0 (M : Multiset (End × K × End)) : Multiset (End × K × End) :=
  (End.leg v 1, -1, End.leg v' 1) ::ₘ (End.leg v 2, -1, End.leg v' 2) ::ₘ
    M.erase (End.leg v 0, -1, End.leg v' 0)

/-- The pair of functions on the ends of a diagram that induces `θ` on its unzip: the values
at the inner and outer legs of the two vertices are those that the flow prescribes, and the
value at a stem is the sum of the values at the other two legs. -/
noncomputable def uPb (M : Multiset (End × K × End)) (θ : End → K × K) : End → K × K :=
  Function.update (Function.update (pbAll (uEs v v') (uM0 v v' M) (θ ∘ uRho v v')) (End.leg v 0)
      (pbAll (uEs v v') (uM0 v v' M) (θ ∘ uRho v v') (End.leg v 1) +
        pbAll (uEs v v') (uM0 v v' M) (θ ∘ uRho v v') (End.leg v 2)))
    (End.leg v' 0)
    (pbAll (uEs v v') (uM0 v v' M) (θ ∘ uRho v v') (End.leg v' 1) +
      pbAll (uEs v v') (uM0 v v' M) (θ ∘ uRho v v') (End.leg v' 2))

variable {v v'}

/-- The renumbering of the vertices after the removal of `v` and `v'` keeps the sign at every end
that is not a leg of one of these two vertices. -/
theorem tau_uRho (vs : List Bool) (hvv : v ≠ v') {e : End}
    (he : ∀ l : Leg, e ≠ End.leg v l ∧ e ≠ End.leg v' l) :
    tau K ((vs.eraseIdx (max v v')).eraseIdx (min v v')) (uRho v v' e) = tau K vs e := by
  rcases e with i | ⟨u, l⟩ | c
  · rfl
  · have hu : u ≠ v := fun h => (he l).1 (by rw [h]; rfl)
    have hu' : u ≠ v' := fun h => (he l).2 (by rw [h]; rfl)
    change tau K _ (End.leg (shiftDown [v, v'] u) l) = tau K vs (End.leg u l)
    rw [tau_leg, tau_leg, getD_eraseIdx_pair vs hvv hu hu']
  · rfl

/-- Removing two different vertices lowers the number of vertices by two. -/
theorem length_eraseIdx_pair (vs : List Bool) (hv : v < vs.length) (hv' : v' < vs.length)
    (hvv : v ≠ v') :
    ((vs.eraseIdx (max v v')).eraseIdx (min v v')).length = vs.length - 2 := by
  rw [List.length_eraseIdx, List.length_eraseIdx]
  have h1 : max v v' < vs.length := max_lt hv hv'
  have h2 : min v v' < max v v' := by
    rcases Nat.lt_or_gt_of_ne hvv with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]
      exact h
    · rw [min_eq_right h.le, max_eq_left h.le]
      exact h
  rw [if_pos h1, if_pos (by omega)]
  omega

/-- The weight of a valid diagram, with the factor of one of its strands taken out. -/
theorem Vc_strand {d : Diagram Unit} {S : Strand} (hS : S ∈ d.strands) (θ : End → K × K) :
    Vc θ d = wordWt ((θ S.1).1 * tau K d.vertices S.1) (θ S.1).2 S.2.1 *
      (open Classical in if d.Valid ∧ CapL θ d.caps ∧ d.loops = [] ∧
          KirL θ d.vertices.length d.strands ∧ SFlow θ d.vertices d.strands then
        SWt θ d.vertices (d.strands.erase S) else 0) := by
  unfold Vc
  split_ifs
  · rw [SWt.perm _ _ (List.perm_cons_erase hS), swt_cons]
  · rw [mul_zero]

open Classical in
/-- The unzip of an edge between two vertices of a valid diagram, the marks of the edge being
distributed between its two copies: either a closed component appears, or the class of the
result is given by the class of the diagram, and the weight of the result is the product of
the weights of the two copies with the weight of the rest of the diagram, for the pullback
of the pair of functions. -/
theorem edgeUnzip_spec {d : Diagram Unit} (hd : d.Valid) (hu : EdgeUnzippable v v' d)
    {w : List Mark} (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0))
    {wi wo : List Mark} (hwi : wenCount wi = wenCount w) (hwo : wenCount wo = wenCount w)
    (ht : (edgeUnzipWith v v' wi wo d).Valid) {M : Multiset (End × K × End)}
    (hM : ((d.strands.map (key K d.vertices) : List _) : Multiset (End × K × End)) = M) :
    (kfuseAll (uEs v v') (uM0 v v' M) = none → (edgeUnzipWith v v' wi wo d).loops ≠ []) ∧
    ∀ M', kfuseAll (uEs v v') (uM0 v v' M) = some M' →
      cls K (edgeUnzipWith v v' wi wo d) =
        (d.ends, d.vertices.length - 2, d.caps, M'.map (kmap (uRho v v'))) ∧
      ∀ θ : End → K × K, Vc θ (edgeUnzipWith v v' wi wo d) =
        wordWt ((uPb v v' M θ (End.leg v 1)).1 * tau K d.vertices (End.leg v 1))
            (uPb v v' M θ (End.leg v 1)).2 wi *
          wordWt ((uPb v v' M θ (End.leg v 2)).1 * tau K d.vertices (End.leg v 2))
            (uPb v v' M θ (End.leg v 2)).2 wo *
          (if d.Valid ∧ CapL (uPb v v' M θ) d.caps ∧ d.loops = [] ∧
              KirL (uPb v v' M θ) d.vertices.length d.strands ∧
              SFlow (uPb v v' M θ) d.vertices d.strands then
            SWt (uPb v v' M θ) d.vertices (d.strands.erase (End.leg v 0, w, End.leg v' 0))
          else 0) := by
  obtain ⟨hvv, ho1, ho2, hf1, hf2, w', hs', hpar⟩ := hu
  have hw' : w = w' := by
    rw [hs] at hs'
    exact congrArg (fun s : Strand => s.2.1) (Option.some.inj hs')
  subst hw'
  have hvv' : v' ≠ v := Ne.symm hvv
  have hsm : (End.leg v 0, w, End.leg v' 0) ∈ d.strands := (strandFrom_some hs).1
  set R := d.strands.erase (End.leg v 0, w, End.leg v' 0) with hR
  set vs' := (d.vertices.eraseIdx (max v v')).eraseIdx (min v v') with hvs'
  set D₀ := d.setStrands
    ((End.leg v 1, wi, End.leg v' 1) :: (End.leg v 2, wo, End.leg v' 2) :: R) with hD₀def
  have hsep := sep2_of_valid hd
  have m1 : End.leg v 1 ∈ d.stops := isOut_iff.1 ho1
  have m2 : End.leg v 2 ∈ d.stops := isOut_iff.1 ho2
  have m3 : End.leg v' 1 ∈ d.starts := strandFrom_isSome_iff.1 hf1
  have m4 : End.leg v' 2 ∈ d.starts := strandFrom_isSome_iff.1 hf2
  have m5 : End.leg v 0 ∈ d.starts := List.mem_map.2 ⟨_, hsm, rfl⟩
  have m6 : End.leg v' 0 ∈ d.stops := List.mem_map.2 ⟨_, hsm, rfl⟩
  have hvV : v < d.vertices.length :=
    lt_of_leg_mem_skeletonEnds ((hd.1.mem_iff).1 (mem_strandEnds_of_mem_starts m5))
  have hvV' : v' < d.vertices.length :=
    lt_of_leg_mem_skeletonEnds ((hd.1.mem_iff).1 (mem_strandEnds_of_mem_stops m6))
  have n1 : End.leg v 1 ∉ d.starts := fun h => not_mem_stops_of_mem_starts hd h m1
  have n2 : End.leg v 2 ∉ d.starts := fun h => not_mem_stops_of_mem_starts hd h m2
  have n3 : End.leg v' 1 ∉ d.stops := not_mem_stops_of_mem_starts hd m3
  have n4 : End.leg v' 2 ∉ d.stops := not_mem_stops_of_mem_starts hd m4
  have n5 : End.leg v 0 ∉ d.stops := not_mem_stops_of_mem_starts hd m5
  have n6 : End.leg v' 0 ∉ d.starts := fun h => not_mem_stops_of_mem_starts hd h m6
  have hRs : ∀ e, e ∈ R.map (fun s => s.1) ↔ e ∈ d.starts ∧ e ≠ End.leg v 0 :=
    fun e => mem_starts_erase hd hsm
  have hRt : ∀ e, e ∈ R.map (fun s => s.2.2) ↔ e ∈ d.stops ∧ e ≠ End.leg v' 0 :=
    fun e => mem_stops_erase hd hsm
  have hRe : ∀ t ∈ R, t.1 ≠ End.leg v 0 ∧ t.1 ≠ End.leg v' 0 ∧ t.2.2 ≠ End.leg v 0 ∧
      t.2.2 ≠ End.leg v' 0 := (ends_erase_of_valid hd hsm).2
  have l12 : ∀ a : ℕ, End.leg a 1 ≠ End.leg a 2 := fun a h => absurd (leg_inj.1 h).2 (by decide)
  have l10 : ∀ a : ℕ, End.leg a 1 ≠ End.leg a 0 := fun a h => absurd (leg_inj.1 h).2 (by decide)
  have l20 : ∀ a : ℕ, End.leg a 2 ≠ End.leg a 0 := fun a h => absurd (leg_inj.1 h).2 (by decide)
  have lvv : ∀ l l' : Leg, End.leg v l ≠ End.leg v' l' := fun l l' h => hvv (leg_inj.1 h).1
  have lvv' : ∀ l l' : Leg, End.leg v' l ≠ End.leg v l' := fun l l' h => hvv' (leg_inj.1 h).1
  have F1 : Sep2 ((End.leg v 1, wi, End.leg v' 1) :: (End.leg v 2, wo, End.leg v' 2) :: R) := by
    constructor
    · simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨l12 v, fun h => n1 ((hRs _).1 h).1⟩, fun h => n2 ((hRs _).1 h).1,
        hsep.1.sublist ((List.erase_sublist).map _)⟩
    · simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨l12 v', fun h => n3 ((hRt _).1 h).1⟩, fun h => n4 ((hRt _).1 h).1,
        hsep.2.sublist ((List.erase_sublist).map _)⟩
  have F2 : (uEs v v').Nodup := by
    simp only [uEs, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨lvv 1 1, l12 v, lvv 1 2⟩, ⟨lvv' 1 2, l12 v'⟩, lvv 2 2⟩
  have hst₀ : D₀.stops = End.leg v' 1 :: End.leg v' 2 :: R.map (fun s => s.2.2) := rfl
  have hsr₀ : D₀.starts = End.leg v 1 :: End.leg v 2 :: R.map (fun s => s.1) := rfl
  have F3 : ∀ ε ∈ uEs v v', ε ∈ D₀.stops ∧ ε ∈ D₀.starts := by
    intro ε hε
    simp only [uEs, List.mem_cons, List.not_mem_nil, or_false] at hε
    rw [hst₀, hsr₀]
    rcases hε with rfl | rfl | rfl | rfl
    · exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((hRt _).2 ⟨m1, lvv 1 0⟩)),
        List.mem_cons_self⟩
    · exact ⟨List.mem_cons_self,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((hRs _).2 ⟨m3, lvv' 1 0⟩))⟩
    · exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((hRt _).2 ⟨m2, lvv 2 0⟩)),
        List.mem_cons_of_mem _ List.mem_cons_self⟩
    · exact ⟨List.mem_cons_of_mem _ List.mem_cons_self,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((hRs _).2 ⟨m4, lvv' 2 0⟩))⟩
  have hchiS : chi K d.vertices (End.leg v 0, w, End.leg v' 0) = -1 :=
    chi_of_parity d.vertices 0 0 hpar
  have hchi1 : chi K d.vertices (End.leg v 1, wi, End.leg v' 1) = -1 :=
    chi_of_parity d.vertices 1 1 (by rw [hwi]; exact hpar)
  have hchi2 : chi K d.vertices (End.leg v 2, wo, End.leg v' 2) = -1 :=
    chi_of_parity d.vertices 2 2 (by rw [hwo]; exact hpar)
  have F4 : ((((End.leg v 1, wi, End.leg v' 1) :: (End.leg v 2, wo, End.leg v' 2) :: R).map
      (key K d.vertices) : List _) :
      Multiset (End × K × End)) = uM0 v v' M := by
    have kS : key K d.vertices (End.leg v 0, w, End.leg v' 0) =
        (End.leg v 0, -1, End.leg v' 0) := by
      unfold key
      rw [hchiS]
    have k1 : key K d.vertices (End.leg v 1, wi, End.leg v' 1) =
        (End.leg v 1, -1, End.leg v' 1) := by
      unfold key
      rw [hchi1]
    have k2 : key K d.vertices (End.leg v 2, wo, End.leg v' 2) =
        (End.leg v 2, -1, End.leg v' 2) := by
      unfold key
      rw [hchi2]
    unfold uM0
    rw [← hM, ← kS, ← keys_erase hsm, List.map_cons, List.map_cons, k1, k2]
    rfl
  obtain ⟨G1, G2⟩ := fuseAll_spec (K := K) d.vertices (uEs v v') D₀ F1 F2 F3
  have hD₀ : D₀.strands =
      (End.leg v 1, wi, End.leg v' 1) :: (End.leg v 2, wo, End.leg v' 2) :: R := rfl
  rw [hD₀, F4] at G1 G2
  have hE : edgeUnzipWith v v' wi wo d =
      (((uEs v v').foldl (fun d ε => fuse ε d) D₀).mapEnds (uRho v v')).setVertices vs' := by
    unfold edgeUnzipWith
    rw [hs]
    rfl
  have hE1 : ((uEs v v').foldl (fun d ε => fuse ε d) D₀).ends = d.ends := by
    change (fuse _ (fuse _ (fuse _ (fuse _ D₀)))).ends = _
    rw [ends_fuse, ends_fuse, ends_fuse, ends_fuse]
    rfl
  have hC1 : ((uEs v v').foldl (fun d ε => fuse ε d) D₀).caps = d.caps := by
    change (fuse _ (fuse _ (fuse _ (fuse _ D₀)))).caps = _
    rw [caps_fuse, caps_fuse, caps_fuse, caps_fuse]
    rfl
  rw [hE] at ht ⊢
  rw [hst₀, hsr₀] at G2
  have hl₀ : D₀.loops = d.loops := rfl
  rw [hl₀] at G2
  generalize (uEs v v').foldl (fun d ε => fuse ε d) D₀ = D' at G1 G2 hE1 hC1 ht ⊢
  refine ⟨fun hnone => G1 hnone, fun M' hM' => ?_⟩
  obtain ⟨j1, j2, j3, j4, j5⟩ := G2 M' hM'
  have hoffs : ∀ e ∈ D'.starts, ∀ l : Leg, e ≠ End.leg v l ∧ e ≠ End.leg v' l := by
    intro e he l
    obtain ⟨h1, h2⟩ := (j4 e).1 he
    simp only [uEs, List.mem_cons, List.not_mem_nil, or_false, not_or] at h2
    obtain ⟨a1, a2, a3, a4⟩ := h2
    have h3 : e ∈ R.map (fun s => s.1) := by
      rcases List.mem_cons.1 h1 with h | h
      · exact absurd h a1
      · rcases List.mem_cons.1 h with h | h
        · exact absurd h a3
        · exact h
    obtain ⟨b1, b2⟩ := (hRs e).1 h3
    have b3 : e ≠ End.leg v' 0 := fun h => n6 (h ▸ b1)
    constructor
    · fin_cases l
      · exact b2
      · exact a1
      · exact a3
    · fin_cases l
      · exact b3
      · exact a2
      · exact a4
  have hofft : ∀ e ∈ D'.stops, ∀ l : Leg, e ≠ End.leg v l ∧ e ≠ End.leg v' l := by
    intro e he l
    obtain ⟨h1, h2⟩ := (j3 e).1 he
    simp only [uEs, List.mem_cons, List.not_mem_nil, or_false, not_or] at h2
    obtain ⟨a1, a2, a3, a4⟩ := h2
    have h3 : e ∈ R.map (fun s => s.2.2) := by
      rcases List.mem_cons.1 h1 with h | h
      · exact absurd h a2
      · rcases List.mem_cons.1 h with h | h
        · exact absurd h a4
        · exact h
    obtain ⟨b1, b2⟩ := (hRt e).1 h3
    have b3 : e ≠ End.leg v 0 := fun h => n5 (h ▸ b1)
    constructor
    · fin_cases l
      · exact b3
      · exact a1
      · exact a3
    · fin_cases l
      · exact b2
      · exact a2
      · exact a4
  have htau : ∀ s ∈ D'.strands,
      tau K vs' (uRho v v' s.1) = tau K d.vertices s.1 ∧
        tau K vs' (uRho v v' s.2.2) = tau K d.vertices s.2.2 :=
    fun s hs => ⟨tau_uRho d.vertices hvv (hoffs _ (List.mem_map.2 ⟨s, hs, rfl⟩)),
      tau_uRho d.vertices hvv (hofft _ (List.mem_map.2 ⟨s, hs, rfl⟩))⟩
  constructor
  · refine Prod.ext hE1 (Prod.ext (length_eraseIdx_pair d.vertices hvV hvV' hvv)
      (Prod.ext hC1 ?_))
    change (((D'.strands.map (smap (uRho v v'))).map (key K vs') : List _) :
      Multiset (End × K × End)) = _
    rw [← j2, Multiset.map_coe, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun s hs => ?_
    exact key_smap (htau s hs).1 (htau s hs).2
  · intro θ
    obtain ⟨t1, t2, t3, t4⟩ := j5 (θ ∘ uRho v v')
    have h0a : uPb v v' M θ (End.leg v' 0) =
        pbAll (uEs v v') (uM0 v v' M) (θ ∘ uRho v v') (End.leg v' 1) +
          pbAll (uEs v v') (uM0 v v' M) (θ ∘ uRho v v') (End.leg v' 2) :=
      Function.update_self _ _ _
    have h0b : uPb v v' M θ (End.leg v 0) =
        pbAll (uEs v v') (uM0 v v' M) (θ ∘ uRho v v') (End.leg v 1) +
          pbAll (uEs v v') (uM0 v v' M) (θ ∘ uRho v v') (End.leg v 2) := by
      unfold uPb
      rw [Function.update_of_ne (lvv 0 0)]
      exact Function.update_self _ _ _
    have h0c : ∀ e, e ≠ End.leg v 0 → e ≠ End.leg v' 0 →
        uPb v v' M θ e = pbAll (uEs v v') (uM0 v v' M) (θ ∘ uRho v v') e := by
      intro e h1 h2
      unfold uPb
      rw [Function.update_of_ne h2, Function.update_of_ne h1]
    generalize uPb v v' M θ = θ₀ at h0a h0b h0c ⊢
    generalize pbAll (uEs v v') (uM0 v v' M) (θ ∘ uRho v v') = θ' at t1 t2 t3 t4 h0a h0b h0c
    have fN1 := t4 (End.leg v 1, wi, End.leg v' 1) List.mem_cons_self (by simp [uEs])
    have fN2 := t4 (End.leg v 2, wo, End.leg v' 2) (List.mem_cons_of_mem _ List.mem_cons_self)
      (by simp [uEs])
    have fN1' : (θ' (End.leg v' 1)).1 = -1 * (θ' (End.leg v 1)).1 ∧
        (θ' (End.leg v' 1)).2 = (θ' (End.leg v 1)).2 := by
      have := fN1
      rw [hchi1] at this
      exact this
    have fN2' : (θ' (End.leg v' 2)).1 = -1 * (θ' (End.leg v 2)).1 ∧
        (θ' (End.leg v' 2)).2 = (θ' (End.leg v 2)).2 := by
      have := fN2
      rw [hchi2] at this
      exact this
    have hfl : SFlow θ vs' (D'.strands.map (smap (uRho v v'))) ↔
        SFlow θ₀ d.vertices d.strands := by
      rw [sflow_map htau, t1, sflow_cons, sflow_cons, SFlow.perm (List.perm_cons_erase hsm),
        sflow_cons]
      have hR' : SFlow θ' d.vertices R ↔ SFlow θ₀ d.vertices R :=
        sflow_congr fun s hs => ⟨(h0c _ (hRe s hs).1 (hRe s hs).2.1).symm,
          (h0c _ (hRe s hs).2.2.1 (hRe s hs).2.2.2).symm⟩
      rw [hR']
      have hS0 : (θ₀ (End.leg v' 0)).1 = chi K d.vertices (End.leg v 0, w, End.leg v' 0) *
          (θ₀ (End.leg v 0)).1 ∧
          (θ₀ (End.leg v' 0)).2 = (θ₀ (End.leg v 0)).2 := by
        rw [h0a, h0b, hchiS]
        simp only [Prod.fst_add, Prod.snd_add]
        rw [fN1'.1, fN1'.2, fN2'.1, fN2'.2]
        exact ⟨by ring, rfl⟩
      exact ⟨fun h => ⟨hS0, h.2.2⟩, fun h => ⟨fN1, fN2, h.2⟩⟩
    have hwt : SWt θ vs' (D'.strands.map (smap (uRho v v'))) =
        wordWt ((θ₀ (End.leg v 1)).1 * tau K d.vertices (End.leg v 1)) (θ₀ (End.leg v 1)).2 wi *
          wordWt ((θ₀ (End.leg v 2)).1 * tau K d.vertices (End.leg v 2)) (θ₀ (End.leg v 2)).2 wo *
            SWt θ₀ d.vertices R := by
      rw [swt_map (fun s hs => (htau s hs).1), t2, swt_cons, swt_cons,
        h0c (End.leg v 1) (l10 v) (lvv 1 0), h0c (End.leg v 2) (l20 v) (lvv 2 0),
        swt_congr (θ := θ₀) (θ' := θ') (fun s hs => h0c _ (hRe s hs).1 (hRe s hs).2.1), mul_assoc]
    have n5' : End.leg v 0 ∉ d.strands.map (fun s => s.2.2) := n5
    have m1' : End.leg v 1 ∈ d.strands.map (fun s => s.2.2) := m1
    have m2' : End.leg v 2 ∈ d.strands.map (fun s => s.2.2) := m2
    have m6' : End.leg v' 0 ∈ d.strands.map (fun s => s.2.2) := m6
    have n3' : End.leg v' 1 ∉ d.strands.map (fun s => s.2.2) := n3
    have n4' : End.leg v' 2 ∉ d.strands.map (fun s => s.2.2) := n4
    have kv : KirAt θ₀ d.strands v := by
      unfold KirAt
      rw [Fin.sum_univ_three, if_neg n5', if_pos m1', if_pos m2', h0b,
        h0c (End.leg v 1) (l10 v) (lvv 1 0), h0c (End.leg v 2) (l20 v) (lvv 2 0)]
      simp only [neg_smul, one_smul]
      abel
    have kv' : KirAt θ₀ d.strands v' := by
      unfold KirAt
      rw [Fin.sum_univ_three, if_pos m6', if_neg n3', if_neg n4', h0a,
        h0c (End.leg v' 1) (lvv' 1 0) (l10 v'), h0c (End.leg v' 2) (lvv' 2 0) (l20 v')]
      simp only [neg_smul, one_smul]
      abel
    have hkir : ∀ u, u ≠ v → u ≠ v' →
        (KirAt θ (D'.strands.map (smap (uRho v v'))) (shiftDown [v, v'] u) ↔
          KirAt θ₀ d.strands u) := by
      intro u huv huv'
      refine kirAt_congr fun l => ⟨?_, ?_⟩
      · rw [stops_smap]
        constructor
        · intro h
          obtain ⟨e, he, hρ⟩ := List.mem_map.1 h
          have hoff := hofft e he
          rcases e with i | ⟨u'', l''⟩ | c
          · cases hρ
          · have hρ' : End.leg (shiftDown [v, v'] u'') l'' = End.leg (shiftDown [v, v'] u) l := hρ
            obtain ⟨e1, e2⟩ := leg_inj.1 hρ'
            have hu'' : u'' = u := shiftDown_pair_inj hvv e1
              (fun h => (hoff l'').1 (by rw [h]; rfl)) (fun h => (hoff l'').2 (by rw [h]; rfl))
              huv huv'
            subst hu''
            subst e2
            have h4 : End.leg u'' l'' ∈
                End.leg v' 1 :: End.leg v' 2 :: R.map (fun s => s.2.2) := ((j3 _).1 he).1
            rcases List.mem_cons.1 h4 with h | h
            · exact absurd (leg_inj.1 h).1 huv'
            · rcases List.mem_cons.1 h with h | h
              · exact absurd (leg_inj.1 h).1 huv'
              · exact ((hRt _).1 h).1
          · cases hρ
        · intro h
          refine List.mem_map.2 ⟨End.leg u l, (j3 _).2 ⟨?_, ?_⟩, rfl⟩
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              ((hRt _).2 ⟨h, fun h' => huv' (leg_inj.1 h').1⟩))
          · simp only [uEs, List.mem_cons, List.not_mem_nil, or_false, not_or]
            exact ⟨fun h' => huv (leg_inj.1 h').1, fun h' => huv' (leg_inj.1 h').1,
              fun h' => huv (leg_inj.1 h').1, fun h' => huv' (leg_inj.1 h').1⟩
      · change θ (uRho v v' (End.leg u l)) = θ₀ (End.leg u l)
        have hne : End.leg u l ∉ uEs v v' := by
          simp only [uEs, List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨fun h' => huv (leg_inj.1 h').1, fun h' => huv' (leg_inj.1 h').1,
            fun h' => huv (leg_inj.1 h').1, fun h' => huv' (leg_inj.1 h').1⟩
        rw [h0c _ (fun h => huv (leg_inj.1 h).1) (fun h => huv' (leg_inj.1 h).1), t3 _ hne]
        rfl
    have hkl : KirL θ vs'.length (D'.strands.map (smap (uRho v v'))) ↔
        KirL θ₀ d.vertices.length d.strands := by
      rw [length_eraseIdx_pair d.vertices hvV hvV' hvv]
      constructor
      · intro H u hu
        by_cases huv : u = v
        · rw [huv]
          exact kv
        by_cases huv' : u = v'
        · rw [huv']
          exact kv'
        exact (hkir u huv huv').1 (H _ (shiftDown_pair_lt hvV hvV' hvv hu huv huv'))
      · intro H u' hu'
        obtain ⟨u, hu, huv, huv', rfl⟩ := exists_shiftDown_pair hvV hvV' hvv hu'
        exact (hkir u huv huv').2 (H u hu)
    have hcond : (((D'.mapEnds (uRho v v')).setVertices vs').Valid ∧
        CapL θ ((D'.mapEnds (uRho v v')).setVertices vs').caps ∧
        ((D'.mapEnds (uRho v v')).setVertices vs').loops = [] ∧
        KirL θ ((D'.mapEnds (uRho v v')).setVertices vs').vertices.length
          ((D'.mapEnds (uRho v v')).setVertices vs').strands ∧
        SFlow θ ((D'.mapEnds (uRho v v')).setVertices vs').vertices
          ((D'.mapEnds (uRho v v')).setVertices vs').strands) ↔
        (d.Valid ∧ CapL θ₀ d.caps ∧ d.loops = [] ∧ KirL θ₀ d.vertices.length d.strands ∧
          SFlow θ₀ d.vertices d.strands) := by
      refine and_congr (iff_of_true ht hd) (and_congr ?_ (and_congr ?_ (and_congr hkl hfl)))
      · change CapL θ D'.caps ↔ _
        rw [hC1]
        refine capL_congr fun c _ => ?_
        have hne : End.cap c ∉ uEs v v' := by
          simp only [uEs, List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨(leg_ne_cap _ _ _).symm, (leg_ne_cap _ _ _).symm, (leg_ne_cap _ _ _).symm,
            (leg_ne_cap _ _ _).symm⟩
        rw [h0c _ (leg_ne_cap _ _ _).symm (leg_ne_cap _ _ _).symm, t3 _ hne]
        rfl
      · change D'.loops = [] ↔ _
        rw [j1]
    unfold Vc
    by_cases hc : d.Valid ∧ CapL θ₀ d.caps ∧ d.loops = [] ∧ KirL θ₀ d.vertices.length d.strands ∧
        SFlow θ₀ d.vertices d.strands
    · rw [if_pos (hcond.2 hc), if_pos hc]
      exact hwt
    · rw [if_neg (fun h => hc (hcond.1 h)), if_neg hc, mul_zero]

end Unzip

/-! ### The unzip of an edge between two vertices, class by class -/

section UnzipMem

/-- The value of the pair of functions of the unzip at the stem of `v` is the sum of its values at
the other two legs of `v`. -/
theorem uPb_leg_zero {v v' : ℕ} (hvv : v ≠ v') (M : Multiset (End × K × End))
    (θ : End → K × K) :
    uPb v v' M θ (End.leg v 0) = uPb v v' M θ (End.leg v 1) + uPb v v' M θ (End.leg v 2) := by
  have l0 : ∀ l : Leg, End.leg v l ≠ End.leg v' 0 := fun l h => hvv (leg_inj.1 h).1
  have l10 : End.leg v 1 ≠ End.leg v 0 := fun h => absurd (leg_inj.1 h).2 (by decide)
  have l20 : End.leg v 2 ≠ End.leg v 0 := fun h => absurd (leg_inj.1 h).2 (by decide)
  unfold uPb
  rw [Function.update_of_ne (l0 0), Function.update_self, Function.update_of_ne (l0 1),
    Function.update_of_ne l10, Function.update_of_ne (l0 2), Function.update_of_ne l20]

/-- The condition for the unzip of the edge from the stem of the vertex `a` to the stem of
the vertex `b`, read off the keys of the strands. -/
def kUnz (a b : ℕ) (M : Multiset (End × K × End)) : Prop :=
  a ≠ b ∧ (∃ k ∈ M, k.2.2 = End.leg a 1) ∧ (∃ k ∈ M, k.2.2 = End.leg a 2) ∧
    (∃ k ∈ M, k.1 = End.leg b 1) ∧ (∃ k ∈ M, k.1 = End.leg b 2) ∧
    (End.leg a 0, (-1 : K), End.leg b 0) ∈ M

/-- Outside characteristic two, whether an edge between two stems of a valid diagram can be
unzipped is seen by the keys of the strands. -/
theorem edgeUnzippable_iff (h2 : (2 : K) ≠ 0) {d : Diagram Unit} (hd : d.Valid) (a b : ℕ) :
    EdgeUnzippable a b d ↔
      kUnz a b ((d.strands.map (key K d.vertices) : List _) : Multiset (End × K × End)) := by
  have hsep := sep2_of_valid hd
  have hstop : ∀ e : End, (∃ k ∈ ((d.strands.map (key K d.vertices) : List _) :
      Multiset (End × K × End)), k.2.2 = e) ↔ e ∈ d.stops := by
    intro e
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hk)
      exact List.mem_map.2 ⟨s, hs, rfl⟩
    · intro h
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
      exact ⟨_, Multiset.mem_coe.2 (List.mem_map.2 ⟨s, hs, rfl⟩), rfl⟩
  have hstart : ∀ e : End, (∃ k ∈ ((d.strands.map (key K d.vertices) : List _) :
      Multiset (End × K × End)), k.1 = e) ↔ e ∈ d.starts := by
    intro e
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hk)
      exact List.mem_map.2 ⟨s, hs, rfl⟩
    · intro h
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
      exact ⟨_, Multiset.mem_coe.2 (List.mem_map.2 ⟨s, hs, rfl⟩), rfl⟩
  unfold EdgeUnzippable kUnz
  rw [hstop, hstop, hstart, hstart, isOut_iff, isOut_iff, strandFrom_isSome_iff,
    strandFrom_isSome_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl ?_))))
  constructor
  · rintro ⟨w, hw, hpar⟩
    refine Multiset.mem_coe.2 (List.mem_map.2 ⟨_, (strandFrom_some hw).1, ?_⟩)
    unfold key
    rw [chi_of_parity d.vertices 0 0 hpar]
  · intro h
    obtain ⟨s, hs, hk⟩ := List.mem_map.1 (Multiset.mem_coe.1 h)
    obtain ⟨s1, w, s2⟩ := s
    have e1 : s1 = End.leg a 0 := congrArg (fun k : End × K × End => k.1) hk
    have e2 : s2 = End.leg b 0 := congrArg (fun k : End × K × End => k.2.2) hk
    have e3 : chi K d.vertices (s1, w, s2) = -1 := congrArg (fun k : End × K × End => k.2.1) hk
    subst e1 e2
    exact ⟨w, strandFrom_eq_some hsep hs rfl, (chi_eq_neg_one_iff h2 d.vertices a b w).1 e3⟩

open Classical in
/-- The pair of vertices whose stems are joined by the edge that is unzipped at the end
`ε`, if any, read off the keys of the strands. -/
noncomputable def kPair (ε : End) (M : Multiset (End × K × End)) : Option (ℕ × ℕ) :=
  if h : ∃ p : ℕ × ℕ, (ε = End.leg p.1 0 ∨ ε = End.leg p.2 0) ∧ kUnz p.1 p.2 M then
    some (Classical.choose h) else none

/-- The pair of vertices read off at the end `ε` satisfies the condition for the unzip, and `ε` is
the stem of one of them. -/
theorem kPair_some {ε : End} {M : Multiset (End × K × End)} {p : ℕ × ℕ}
    (h : kPair ε M = some p) : (ε = End.leg p.1 0 ∨ ε = End.leg p.2 0) ∧ kUnz p.1 p.2 M := by
  unfold kPair at h
  split_ifs at h with h'
  have := Classical.choose_spec h'
  rwa [Option.some.inj h] at this

/-- If no pair of vertices is read off at the end `ε`, no pair with `ε` as a stem satisfies the
condition for the unzip. -/
theorem kPair_none {ε : End} {M : Multiset (End × K × End)} (h : kPair ε M = none) (a b : ℕ)
    (hε : ε = End.leg a 0 ∨ ε = End.leg b 0) : ¬ kUnz a b M := by
  unfold kPair at h
  split_ifs at h with h'
  exact fun hk => h' ⟨(a, b), hε, hk⟩

/-- The terms of the unzip of a valid diagram at an end where an edge between two stems is
unzipped. -/
theorem unzip_of_kPair (h2 : (2 : K) ≠ 0) {d : Diagram Unit} (hd : d.Valid) {ε : End}
    {p : ℕ × ℕ}
    (hp : kPair ε ((d.strands.map (key K d.vertices) : List _) : Multiset (End × K × End)) =
      some p) :
    EdgeUnzippable p.1 p.2 d ∧ ∃ w,
      d.strandFrom (End.leg p.1 0) = some (End.leg p.1 0, w, End.leg p.2 0) ∧
      ArrowOp.unzip ε d =
        (ArrowOp.splitWord w).map fun q => (1, edgeUnzipWith p.1 p.2 q.1 q.2 d) := by
  obtain ⟨hε, hk⟩ := kPair_some hp
  have hu := (edgeUnzippable_iff h2 hd p.1 p.2).2 hk
  obtain ⟨w, hw, -⟩ := hu.2.2.2.2.2
  exact ⟨hu, w, hw, unzip_of_edgeUnzippable hd hu hε hw⟩

end UnzipMem

end ArrowFlow

end WFoamB
