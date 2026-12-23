/-
The corners at the ends of a slid path.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SlidTurns
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.SlidChord

/-!
# The corners of a slide

A path of the spine runs beside the chord of a chorded disc as two arcs, and at their meeting
point the spine has a third edge and turns from the second arc back to the first.  Then the chord,
taken from the start of the first arc to the end of the second, makes with the two arcs the turns
of a slide, at all three corners in one sense.

## Main results

* `map_val_of_isChain`, `isChain_of_map_val`: darts head to tail as the pairs of their vertices.
* `IsChordedDisc.exists_corners`: **the chord and the corners.**
-/

noncomputable section

namespace ShortProofs.TuraevViroExtended

open PreAbstractSimplicialComplex DiscMoves CombinatorialMapB

variable {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}

/-- Darts head to tail are the pairs of their vertices. -/
theorem map_val_of_isChain : ∀ {A : List K.Dart} (hA : A ≠ []),
    A.IsChain (fun x y => x.1.2 = y.1.1) →
      A.map Subtype.val = pairs (A.map (fun x => x.1.1) ++ [(A.getLast hA).1.2])
  | [x], _, _ => by simp [pairs_cons_cons, pairs_singleton]
  | x :: y :: A, _, h => by
    rw [List.isChain_cons_cons] at h
    have := map_val_of_isChain (A := y :: A) (by simp) h.2
    simp only [List.map_cons, List.cons_append, pairs_cons_cons, List.getLast_cons_cons] at this ⊢
    rw [this, ← h.1]

/-- Darts over the pairs of a list run head to tail through its members. -/
theorem isChain_of_map_val : ∀ {A : List K.Dart} {L : List (Fin n)} (hA : A ≠ []),
    A.map Subtype.val = pairs L →
      A.IsChain (fun x y => x.1.2 = y.1.1) ∧
        A.map (fun x => x.1.1) ++ [(A.getLast hA).1.2] = L
  | _, [], hA, h => absurd (List.map_eq_nil_iff.1 h) hA
  | _, [_], hA, h => absurd (List.map_eq_nil_iff.1 (h.trans (pairs_singleton _))) hA
  | [], _ :: _ :: _, hA, _ => absurd rfl hA
  | [x], a :: b :: L, _, h => by
    rw [pairs_cons_cons] at h
    obtain ⟨hx, hL⟩ := List.cons.inj h
    cases L with
    | nil => simp [hx]
    | cons c L => simp [pairs_cons_cons] at hL
  | x :: y :: A, a :: b :: L, _, h => by
    rw [pairs_cons_cons] at h
    obtain ⟨hx, hL⟩ := List.cons.inj h
    obtain ⟨hc, hv⟩ := isChain_of_map_val (A := y :: A) (L := b :: L) (by simp) hL
    have hb : y.1.1 = b := (List.cons.inj hv).1
    refine ⟨List.isChain_cons_cons.2 ⟨by rw [hx, hb], hc⟩, ?_⟩
    simp only [List.map_cons, List.cons_append, List.getLast_cons_cons] at hv ⊢
    rw [hv, hx]

variable {ι : Type} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  (S : _root_.TuraevViro.DiscClosure K P v) {U : Type*} [DecidableEq U] {π : U → Fin n}
  {W : List U} {I J : U} {u u' zs : List U} {D₁ D₂ : Finset (Finset U)}

/-- **The chord and the corners.**  The arcs `AP` and `AQ` run beside the chord, and at the point
where they meet the old spine has a third edge and goes from `AQ` on to `AP` backwards. -/
theorem IsChordedDisc.exists_corners (h : IsChordedDisc K π W I J u u' zs D₁ D₂)
    {AP AQ : List K.Dart} (hP : AP ≠ []) (hQ : AQ ≠ [])
    (hchain : (AP ++ AQ).IsChain fun x y => S.toMap.vert (S.toMap.flip x) = S.toMap.vert y)
    (hverts : (AP ++ AQ).map S.toMap.vert ++ [S.toMap.vert (S.toMap.flip (AQ.getLast hQ))] =
        (I :: u ++ [J]).map π ∨
      (AP ++ AQ).map S.toMap.vert ++ [S.toMap.vert (S.toMap.flip (AQ.getLast hQ))] =
        ((I :: u ++ [J]).map π).reverse)
    (hrun : ((I :: u ++ [J]).map π).Nodup)
    (hturn : IsNextIn S.toMap (pairEdges K (sides (W.map π))) (AQ.head hQ)
      (S.toMap.flip (AP.getLast hP)))
    (hthird : ∃ d, S.toMap.vert d = S.toMap.vert (AQ.head hQ) ∧
      S.toMap.edge d ∈ pairEdges K (sides (W.map π)) ∧ d ≠ AQ.head hQ ∧
      d ≠ S.toMap.flip (AP.getLast hP)) :
    ∃ (CH : List K.Dart) (hL : CH ≠ []),
      (∀ x, S.toMap.edge x ∈ chordEdges K π W I J zs ↔
        S.toMap.edge x ∈ pairEdges K (sides (W.map π)) ∨ x ∈ CH ∨ S.toMap.flip x ∈ CH) ∧
      pairEdges K (sides (W.map π)) ⊆ chordEdges K π W I J zs ∧
      CH.IsChain (fun x y => S.toMap.vert (S.toMap.flip x) = S.toMap.vert y) ∧
      (CH.map S.toMap.vert ++ [S.toMap.vert (S.toMap.flip (CH.getLast hL))] =
          (I :: zs ++ [J]).map π ∨
        CH.map S.toMap.vert ++ [S.toMap.vert (S.toMap.flip (CH.getLast hL))] =
          ((I :: zs ++ [J]).map π).reverse) ∧
      (CH.map S.toMap.vert ++ [S.toMap.vert (S.toMap.flip (CH.getLast hL))]).Nodup ∧
      S.toMap.vert (CH.head hL) = S.toMap.vert (AP.head hP) ∧
      S.toMap.vert (S.toMap.flip (CH.getLast hL)) =
        S.toMap.vert (S.toMap.flip (AQ.getLast hQ)) ∧
      S.toMap.vert (CH.head hL) ≠ S.toMap.vert (S.toMap.flip (CH.getLast hL)) ∧
      (∀ x ∈ CH.tail, ¬OnSpine S.toMap (pairEdges K (sides (W.map π))) (S.toMap.vert x)) ∧
      (∀ x ∈ CH, S.toMap.edge x ∉ pairEdges K (sides (W.map π))) ∧
      (∀ x ∈ CH, S.toMap.face x ∈ Set.range Sum.inl ∧
        S.toMap.face (S.toMap.flip x) ∈ Set.range Sum.inl) ∧
      IsNextIn S.toMap (chordEdges K π W I J zs) (AP.head hP) (CH.head hL) ∧
      IsNextIn S.toMap (chordEdges K π W I J zs) (AQ.head hQ) (S.toMap.flip (AP.getLast hP)) ∧
      IsNextIn S.toMap (chordEdges K π W I J zs) (S.toMap.flip (CH.getLast hL))
        (S.toMap.flip (AQ.getLast hQ)) := by
  set R := (I :: u ++ [J]).map π with hR
  set C := (I :: zs ++ [J]).map π with hC
  have hne : AP ++ AQ ≠ [] := by simp [hP]
  have hA := map_val_of_isChain hne hchain
  rw [List.getLast_append_of_ne_nil _ hQ] at hA
  change _ = pairs ((AP ++ AQ).map S.toMap.vert ++
    [S.toMap.vert (S.toMap.flip (AQ.getLast hQ))]) at hA
  set Z := (AP ++ AQ).map S.toMap.vert ++ [S.toMap.vert (S.toMap.flip (AQ.getLast hQ))] with hZ
  have hZnd : Z.Nodup := by
    rcases hverts with e | e <;> rw [e]
    exacts [hrun, List.nodup_reverse.2 hrun]
  -- the chord
  have hsteps : ∀ {L}, L = C ∨ L = C.reverse →
      ∀ p ∈ pairs L, p.1 ≠ p.2 ∧ {p.1, p.2} ∈ K.faces := fun {L} hL p hp => by
    rcases hL with rfl | rfl
    · exact h.step_map (List.mem_append_right _ hp)
    · have := h.step_map (List.mem_append_right _ ((mem_pairs_reverse _).1 hp))
      exact ⟨this.1.symm, Finset.pair_comm p.2 p.1 ▸ this.2⟩
  obtain ⟨L, hL₂, hfwd⟩ : ∃ L, (L = C ∨ L = C.reverse) ∧
      ((Z = R ∧ L = C) ∨ (Z = R.reverse ∧ L = C.reverse)) := by
    rcases hverts with e | e
    exacts [⟨_, Or.inl rfl, Or.inl ⟨e, rfl⟩⟩, ⟨_, Or.inr rfl, Or.inr ⟨e, rfl⟩⟩]
  obtain ⟨CH, hCH⟩ : ∃ CH : List K.Dart, CH.map Subtype.val = pairs L :=
    ⟨(pairs L).pmap (fun p hp => (⟨p, hp⟩ : K.Dart)) (hsteps hL₂), by simp [List.map_pmap]⟩
  have hCne : CH ≠ [] := fun e => by
    have hlen : L.length = zs.length + 2 := by rcases hL₂ with rfl | rfl <;> simp [hC]
    rw [e, List.map_nil] at hCH
    match L, hlen with
    | [], hl => simp at hl
    | [_], hl => simp at hl
    | a :: b :: L, _ => simp [pairs_cons_cons] at hCH
  obtain ⟨hCchain, hCverts⟩ := isChain_of_map_val hCne hCH
  change CH.map S.toMap.vert ++ [S.toMap.vert (S.toMap.flip (CH.getLast hCne))] = L at hCverts
  have hLnd : L.Nodup := by
    rcases hL₂ with rfl | rfl
    exacts [h.nodup_chord, List.nodup_reverse.2 h.nodup_chord]
  have hCmem : ∀ x : K.Dart, x ∈ CH ↔ x.1 ∈ pairs L := fun x => by
    rw [← hCH, List.mem_map]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, e⟩ => Subtype.ext e ▸ hy⟩
  -- the ends
  have hhead : ∀ {l : List (Fin n)} {A : List K.Dart} (hA : A ≠ []) {e : Fin n},
      A.map S.toMap.vert ++ [e] = l → l.head? = some (S.toMap.vert (A.head hA)) ∧
        l.getLast? = some e := fun {l A} hA {e} el => by
    subst el
    refine ⟨?_, List.getLast?_concat⟩
    obtain ⟨a, A, rfl⟩ := List.exists_cons_of_ne_nil hA
    rfl
  have hRe : R.head? = some (π I) ∧ R.getLast? = some (π J) := ⟨rfl, by
    rw [hR, List.getLast?_map, List.getLast?_concat]; rfl⟩
  have hCe : C.head? = some (π I) ∧ C.getLast? = some (π J) := ⟨rfl, by
    rw [hC, List.getLast?_map, List.getLast?_concat]; rfl⟩
  obtain ⟨hZh, hZl⟩ := hhead hne hZ.symm
  obtain ⟨hLh, hLl⟩ := hhead hCne hCverts
  rw [List.head_append_of_ne_nil hP] at hZh
  have hstart : S.toMap.vert (CH.head hCne) = S.toMap.vert (AP.head hP) ∧
      S.toMap.vert (S.toMap.flip (CH.getLast hCne)) =
        S.toMap.vert (S.toMap.flip (AQ.getLast hQ)) := by
    rcases hfwd with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁] at hZh hZl <;> rw [e₂] at hLh hLl
    · exact ⟨Option.some.inj (hLh.symm.trans (hCe.1.trans (hRe.1.symm.trans hZh))),
        Option.some.inj (hLl.symm.trans (hCe.2.trans (hRe.2.symm.trans hZl)))⟩
    · rw [List.head?_reverse] at hLh hZh
      rw [List.getLast?_reverse] at hLl hZl
      exact ⟨Option.some.inj (hLh.symm.trans (hCe.2.trans (hRe.2.symm.trans hZh))),
        Option.some.inj (hLl.symm.trans (hCe.1.trans (hRe.1.symm.trans hZl)))⟩
  -- the chord is new
  have hoff : ∀ x ∈ CH, S.toMap.edge x ∉ pairEdges K (sides (W.map π)) := fun x hx he => by
    have hp : x.1 ∈ pairs C ∨ x.1.swap ∈ pairs C := by
      rcases hL₂ with rfl | rfl
      exacts [Or.inl ((hCmem x).1 hx), Or.inr ((mem_pairs_reverse _).1 ((hCmem x).1 hx))]
    obtain ⟨m₁, m₂⟩ : x.1.1 ∈ W.map π ∧ x.1.2 ∈ W.map π := (edge_mem_pairEdges.1 he).elim
      mem_of_mem_sides fun e => (mem_of_mem_sides e).symm
    rcases hp with hp | hp
    exacts [(h.chord_notMem hp).elim (fun e => e m₁) fun e => e m₂,
      (h.chord_notMem hp).elim (fun e => e m₂) fun e => e m₁]
  have hsub : pairEdges K (sides (W.map π)) ⊆ chordEdges K π W I J zs := by
    rw [chordEdges, pairEdges_append]
    exact Set.subset_union_left
  -- the sense
  obtain ⟨σ, hσ⟩ := h.exists_sense S
  have corner : ∀ (e f : K.Dart) (p q : U × U), p ∈ sides (I :: u ++ J :: zs.reverse) →
      q ∈ sides (I :: u ++ J :: zs.reverse) → p.2 = q.1 → f.1.swap = (π p.1, π p.2) →
      e.1 = (π q.1, π q.2) →
        cond σ (IsNextIn S.toMap (chordEdges K π W I J zs) e f)
          (IsNextIn S.toMap (chordEdges K π W I J zs) f e) := by
    intro e f p q hp hq hpq hf he
    have := hσ _ (Or.inl rfl) p.1 p.2 q.2 hp (by rw [hpq]; exact hq) (S.toMap.flip f) e hf
      (by rw [hpq]; exact he)
    rwa [S.toMap.flip_flip] at this
  have hinjR : ∀ {a b}, a ∈ I :: u ++ [J] → b ∈ I :: u ++ [J] → π a = π b → a = b :=
    fun ha hb e => List.inj_on_of_nodup_map hrun ha hb e
  have hinjC : ∀ {a b}, a ∈ I :: zs ++ [J] → b ∈ I :: zs ++ [J] → π a = π b → a = b :=
    fun ha hb e => List.inj_on_of_nodup_map h.nodup_chord ha hb e
  have hrunside : ∀ {x : Fin n × Fin n}, x ∈ pairs R → ∃ q ∈ sides (I :: u ++ J :: zs.reverse),
      (q.1 ∈ I :: u ++ [J] ∧ q.2 ∈ I :: u ++ [J]) ∧ x = (π q.1, π q.2) := fun {x} hx => by
    rw [hR, pairs_map, List.mem_map] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    exact ⟨q, by rw [sides_glue]; exact List.mem_append_left _ hq, mem_of_mem_pairs hq, rfl⟩
  have hchordside : ∀ {x : Fin n × Fin n}, x ∈ pairs C →
      ∃ q ∈ sides (I :: u ++ J :: zs.reverse),
        (q.1 ∈ I :: zs ++ [J] ∧ q.2 ∈ I :: zs ++ [J]) ∧ x.swap = (π q.1, π q.2) := fun {x} hx => by
    rw [hC, pairs_map, List.mem_map] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    refine ⟨q.swap, ?_, (mem_of_mem_pairs hq).symm, rfl⟩
    rw [sides_glue, List.mem_append,
      show J :: zs.reverse ++ [I] = (I :: zs ++ [J]).reverse by simp, mem_pairs_reverse]
    exact Or.inr (by simpa using hq)
  have hI : I ∈ I :: u ++ [J] ∧ I ∈ I :: zs ++ [J] ∧ J ∈ I :: u ++ [J] ∧ J ∈ I :: zs ++ [J] :=
    ⟨List.mem_cons_self, List.mem_cons_self, by simp, by simp⟩
  have hjoin : (AP.getLast hP).1.2 = (AQ.head hQ).1.1 := (List.isChain_append.1 hchain).2.2 _
    (List.getLast?_eq_some_getLast hP) _ (List.head?_eq_some_head hQ)
  have hinA : ∀ {x : K.Dart}, x ∈ AP ++ AQ → x.1 ∈ pairs Z := fun hx =>
    hA ▸ List.mem_map_of_mem hx
  have hmem₁ := hinA (List.mem_append_left AQ (List.head_mem hP))
  have hmem₂ := hinA (List.mem_append_left AQ (List.getLast_mem hP))
  have hmem₃ := hinA (List.mem_append_right AP (List.head_mem hQ))
  have hmem₄ := hinA (List.mem_append_right AP (List.getLast_mem hQ))
  have hmem₅ := (hCmem _).1 (List.head_mem hCne)
  have hmem₆ := (hCmem _).1 (List.getLast_mem hCne)
  -- the meeting point has no new edge
  have hmeet : IsNextIn S.toMap (chordEdges K π W I J zs) (AQ.head hQ)
      (S.toMap.flip (AP.getLast hP)) := by
    refine hturn.extend fun z hz hzΓ => ?_
    rw [chordEdges, pairEdges_append] at hzΓ
    refine hzΓ.resolve_right fun hzC => ?_
    have hm : z.1.1 ∈ C := (edge_mem_pairEdges.1 hzC).elim (fun e => (mem_of_mem_pairs e).1)
      fun e => (mem_of_mem_pairs e).2
    have hz' : z.1.1 = S.toMap.vert (AQ.head hQ) := hz
    have hnd := hZnd
    rw [hZ, List.map_append, List.append_assoc, List.nodup_append] at hnd
    have hne₁ : z.1.1 ≠ S.toMap.vert (AP.head hP) := fun e =>
      hnd.2.2 _ (List.mem_map_of_mem (List.head_mem hP)) _
        (List.mem_append_left _ (List.mem_map_of_mem (List.head_mem hQ))) (e.symm.trans hz')
    have hne₂ : z.1.1 ≠ S.toMap.vert (S.toMap.flip (AQ.getLast hQ)) := fun e =>
      (List.nodup_append.1 hnd.2.1).2.2 _ (List.mem_map_of_mem (List.head_mem hQ)) _
        List.mem_cons_self (hz'.symm.trans e)
    obtain ⟨a, ha, e⟩ := List.mem_map.1 hm
    have hends : π I = S.toMap.vert (AP.head hP) ∧
          π J = S.toMap.vert (S.toMap.flip (AQ.getLast hQ)) ∨
        π J = S.toMap.vert (AP.head hP) ∧
          π I = S.toMap.vert (S.toMap.flip (AQ.getLast hQ)) := by
      rcases hfwd with ⟨e₁, -⟩ | ⟨e₁, -⟩ <;> rw [e₁] at hZh hZl
      · exact Or.inl ⟨Option.some.inj (hRe.1.symm.trans hZh),
          Option.some.inj (hRe.2.symm.trans hZl)⟩
      · rw [List.head?_reverse] at hZh
        rw [List.getLast?_reverse] at hZl
        exact Or.inr ⟨Option.some.inj (hRe.2.symm.trans hZh),
          Option.some.inj (hRe.1.symm.trans hZl)⟩
    have hzW : z.1.1 ∈ W.map π := by
      rw [hz']
      obtain ⟨d, hd, hdΓ, -⟩ := hthird
      exact hd ▸ (edge_mem_pairEdges.1 hdΓ).elim (fun e => (mem_of_mem_sides e).1)
        fun e => (mem_of_mem_sides e).2
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at ha
    rcases ha with rfl | ha | rfl
    · rcases hends with ⟨e', -⟩ | ⟨-, e'⟩
      exacts [hne₁ (e.symm.trans e'), hne₂ (e.symm.trans e')]
    · exact h.notMem_image_rim ha (e ▸ hzW)
    · rcases hends with ⟨-, e'⟩ | ⟨e', -⟩
      exacts [hne₂ (e.symm.trans e'), hne₁ (e.symm.trans e')]
  have hnot : ¬IsNextIn S.toMap (chordEdges K π W I J zs) (S.toMap.flip (AP.getLast hP))
      (AQ.head hQ) := fun h' => by
    obtain ⟨d, hd, hdΓ, h₁, h₂⟩ := hthird
    exact (hmeet.eq_or_eq h' (hsub hdΓ) hd).elim h₁ h₂
  refine ⟨CH, hCne, fun x => ?_, hsub, hCchain, ?_, hCverts ▸ hLnd, hstart.1, hstart.2,
    fun e => ?_, fun x hx => ?_, hoff,
    fun x hx => ⟨h.face_mem S (hoff x hx),
      h.face_mem S (show S.toMap.edge (S.toMap.flip x) ∉ _ by
        rw [S.toMap.edge_flip_eq]; exact hoff x hx)⟩, ?_⟩
  · rw [chordEdges_eq_union hL₂, Set.mem_union,
      show S.toMap.edge x = x.edge from rfl, edge_mem_pairEdges (ps := pairs L), hCmem, hCmem]
    rfl
  · rw [hCverts]
    exact hL₂
  · exact (List.nodup_append.1 (hCverts ▸ hLnd)).2.2 _ (List.mem_map_of_mem (List.head_mem hCne))
      _ List.mem_cons_self e
  · rintro ⟨d, hd, hdΓ⟩
    have hd' : d.1.1 = x.1.1 := hd
    have hxW : x.1.1 ∈ W.map π := hd' ▸ (edge_mem_pairEdges.1 hdΓ).elim
      (fun e => (mem_of_mem_sides e).1) fun e => (mem_of_mem_sides e).2
    have hxt : x.1.1 ∈ L.tail.dropLast := by
      rw [← hCverts, List.tail_append_of_ne_nil (by simpa using hCne), List.dropLast_concat,
        ← List.map_tail]
      exact List.mem_map_of_mem hx
    have hmid : x.1.1 ∈ zs.map π := by
      rcases hL₂ with rfl | rfl <;> simpa [hC, List.dropLast_concat] using hxt
    obtain ⟨a, ha, e⟩ := List.mem_map.1 hmid
    exact h.notMem_image_rim ha (e.symm ▸ hxW)
  · rcases hfwd with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁] at hmem₁ hmem₂ hmem₃ hmem₄ hZh hZl <;>
      rw [e₂] at hmem₅ hmem₆ hLh hLl
    · obtain ⟨q₁, s₁, ⟨m₁, -⟩, v₁⟩ := hrunside hmem₁
      obtain ⟨q₂, s₂, ⟨-, m₂⟩, v₂⟩ := hrunside hmem₂
      obtain ⟨q₃, s₃, ⟨m₃, -⟩, v₃⟩ := hrunside hmem₃
      obtain ⟨q₄, s₄, ⟨-, m₄⟩, v₄⟩ := hrunside hmem₄
      obtain ⟨q₅, s₅, ⟨-, m₅⟩, v₅⟩ := hchordside hmem₅
      obtain ⟨q₆, s₆, ⟨m₆, -⟩, v₆⟩ := hchordside hmem₆
      have e₁' : q₁.1 = I := hinjR m₁ hI.1 ((congrArg Prod.fst v₁).symm.trans
        (Option.some.inj (hZh.symm.trans hRe.1)))
      have e₅' : q₅.2 = I := hinjC m₅ hI.2.1 ((congrArg Prod.snd v₅).symm.trans
        (Option.some.inj (hLh.symm.trans hCe.1)))
      have e₄' : q₄.2 = J := hinjR m₄ hI.2.2.1 ((congrArg Prod.snd v₄).symm.trans
        (Option.some.inj (hZl.symm.trans hRe.2)))
      have e₆' : q₆.1 = J := hinjC m₆ hI.2.2.2 ((congrArg Prod.fst v₆).symm.trans
        (Option.some.inj (hLl.symm.trans hCe.2)))
      have cm := corner (AQ.head hQ) (S.toMap.flip (AP.getLast hP)) q₂ q₃ s₂ s₃
        (hinjR m₂ m₃ (((congrArg Prod.snd v₂).symm.trans hjoin).trans (congrArg Prod.fst v₃)))
        v₂ v₃
      cases σ
      · exact absurd cm hnot
      exact ⟨corner (AP.head hP) (CH.head hCne) q₅ q₁ s₅ s₁ (e₅'.trans e₁'.symm) v₅ v₁, hmeet,
        corner (S.toMap.flip (CH.getLast hCne)) (S.toMap.flip (AQ.getLast hQ)) q₄ q₆ s₄ s₆
          (e₄'.trans e₆'.symm) v₄ v₆⟩
    · rw [mem_pairs_reverse] at hmem₁ hmem₂ hmem₃ hmem₄ hmem₅ hmem₆
      rw [List.head?_reverse] at hZh hLh
      rw [List.getLast?_reverse] at hZl hLl
      obtain ⟨q₁, s₁, ⟨-, m₁⟩, v₁⟩ := hrunside hmem₁
      obtain ⟨q₂, s₂, ⟨m₂, -⟩, v₂⟩ := hrunside hmem₂
      obtain ⟨q₃, s₃, ⟨-, m₃⟩, v₃⟩ := hrunside hmem₃
      obtain ⟨q₄, s₄, ⟨m₄, -⟩, v₄⟩ := hrunside hmem₄
      obtain ⟨q₅, s₅, ⟨m₅, -⟩, v₅⟩ := hchordside hmem₅
      obtain ⟨q₆, s₆, ⟨-, m₆⟩, v₆⟩ := hchordside hmem₆
      rw [Prod.swap_swap] at v₅ v₆
      have e₁' : q₁.2 = J := hinjR m₁ hI.2.2.1 ((congrArg Prod.snd v₁).symm.trans
        (Option.some.inj (hZh.symm.trans hRe.2)))
      have e₅' : q₅.1 = J := hinjC m₅ hI.2.2.2 ((congrArg Prod.fst v₅).symm.trans
        (Option.some.inj (hLh.symm.trans hCe.2)))
      have e₄' : q₄.1 = I := hinjR m₄ hI.1 ((congrArg Prod.fst v₄).symm.trans
        (Option.some.inj (hZl.symm.trans hRe.1)))
      have e₆' : q₆.2 = I := hinjC m₆ hI.2.1 ((congrArg Prod.snd v₆).symm.trans
        (Option.some.inj (hLl.symm.trans hCe.1)))
      have cm := corner (S.toMap.flip (AP.getLast hP)) (AQ.head hQ) q₃ q₂ s₃ s₂
        (hinjR m₃ m₂ (((congrArg Prod.snd v₃).symm.trans hjoin.symm).trans
          (congrArg Prod.fst v₂))) v₃ v₂
      cases σ
      swap
      · exact absurd cm hnot
      exact ⟨corner (CH.head hCne) (AP.head hP) q₁ q₅ s₁ s₅ (e₁'.trans e₅'.symm) v₁ v₅, hmeet,
        corner (S.toMap.flip (AQ.getLast hQ)) (S.toMap.flip (CH.getLast hCne)) q₆ q₄ s₆ s₄
          (e₆'.trans e₄'.symm) v₆ v₄⟩

end ShortProofs.TuraevViroExtended
