import Canon.Lemmas.WFoam.SKTG.Isotopy.Glue
import Canon.Lemmas.WFoam.SKTG.Isotopy.UnzipMoves
import Canon.Lemmas.WFoam.SKTG.Isotopy.UnzipRelisted

/-!
# Pieces slid around a vertex, and the unzip

A piece of an edge that crosses a leg of a vertex next to it can be slid across the vertex, on to
the next leg and back: it then crosses one of the legs twice, and the second Reidemeister move
removes these two crossings. So, for the unzip, a slide from one leg follows from those from the
leg before it.

## Main results

* `WFoamB.SKTG.isotopic_unzipFrom_of_next`.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram ChordRel

variable {s : ℕ → Bool} {d e e' : Diagram Bool} {v v' : ℕ}

/-- A dressed diagram that is dressed again. -/
theorem dress_dress {F F' : Mark → List Mark} {g g' : End → List Mark} (cs cs' : List Bool)
    (h : ∀ ε, ∀ z ∈ g ε, (F' z).reverse = F' z) :
    (d.dress F g cs).dress F' g' cs' =
      d.dress (fun z => (F z).flatMap F') (fun ε => g' ε ++ (g ε).flatMap F') cs' := by
  have h' : ∀ ε, (g ε).reverse.flatMap F' = ((g ε).flatMap F').reverse := fun ε => by
    rw [List.reverse_flatMap]
    exact List.flatMap_congr fun z hz => (h ε z (List.mem_reverse.1 hz)).symm
  unfold dress
  simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, List.map_map]
  congr 1
  · refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply, List.flatMap_append, List.reverse_append, List.flatMap_assoc,
      h', List.append_assoc]
  · exact List.map_congr_left fun w _ => List.flatMap_assoc

/-- The mark nearest to an end, taken away and put there again. -/
theorem dress_of_nextTo (hE : e.HasSkeleton) (hm : e.marks.Nodup) {x : Mark} {ε : End}
    (h : NextTo x ε e) : e.dress (fun z => if z = x then [] else [z])
      (fun ε' => if ε' = ε then [x] else []) e.chords = e := by
  obtain ⟨t, ht, h⟩ := h
  have hself : ∀ {w : List Mark}, x ∉ w → w.flatMap (fun z => if z = x then [] else [z]) = w := by
    intro w hw
    conv_rhs => rw [← List.flatMap_singleton' w]
    exact List.flatMap_congr fun z hz => if_neg (c := z = x) fun h => hw (h ▸ hz)
  have hm' : (e.strands.flatMap (fun t => t.2.1) ++ e.loops.flatten).Nodup := by
    have h : e.marks = e.strands.flatMap (fun t => t.2.1) ++ e.loops.flatten := by
      unfold marks words
      rw [List.flatten_append, List.flatMap_def]
    rwa [← h]
  obtain ⟨h1, h2, h3⟩ := List.nodup_append.1 hm'
  have hxt : x ∈ t.2.1 := by
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · exact List.mem_of_mem_head? h
    · exact List.mem_of_mem_getLast? h
  have ht' : t.1 ≠ t.2.2 := fun h => by
    have := (List.nodup_flatMap.1 (HasSkeleton.nodup_strandEnds hE)).1 t ht
    simp [h] at this
  conv_rhs => rw [← mk_eta e]
  unfold dress
  congr 1
  · refine (List.map_congr_left fun r hr => ?_).trans (List.map_id _)
    by_cases hrt : r = t
    · subst hrt
      have hn : r.2.1.Nodup := (List.nodup_flatMap.1 h1).1 r hr
      rcases h with ⟨ha, hx⟩ | ⟨ha, hx⟩
      · obtain ⟨w, hw⟩ : ∃ w, r.2.1 = x :: w := by
          cases hc : r.2.1 with
          | nil => simp [hc] at hxt
          | cons y w => exact ⟨w, by simp [hc] at hx; rw [hx]⟩
        rw [hw] at hn
        have h4 : r.2.2 ≠ ε := fun h => ht' (ha.trans h.symm)
        dsimp only
        rw [if_pos ha, if_neg h4, hw, List.flatMap_cons, if_pos rfl,
          hself (List.nodup_cons.1 hn).1]
        exact Prod.ext rfl (Prod.ext (by simp [hw]) rfl)
      · obtain ⟨w, hw⟩ : ∃ w, r.2.1 = w ++ [x] := by
          rcases List.eq_nil_or_concat r.2.1 with hc | ⟨w, y, hc⟩
          · simp [hc] at hxt
          · exact ⟨w, by simp [hc] at hx; rw [hc, hx, List.concat_eq_append]⟩
        rw [hw] at hn
        have h4 : r.1 ≠ ε := fun h => ht' (h.trans ha.symm)
        have h5 : x ∉ w := fun h => by
          have := (List.nodup_append.1 hn).2.2 x h x (by simp)
          exact this rfl
        dsimp only
        rw [if_neg h4, if_pos ha, hw, List.flatMap_append, hself h5]
        exact Prod.ext rfl (Prod.ext (by simp [hw]) rfl)
    · have hε : t.1 = ε ∨ t.2.2 = ε := h.imp And.left And.left
      have h4 : ∀ {e'}, (r.1 = e' ∨ r.2.2 = e') → e' ≠ ε := fun h e =>
        hrt (eq_of_at hE hr ht (e ▸ h) hε)
      have h5 : x ∉ r.2.1 := fun h => by
        have : Std.Symm (Function.onFun (List.Disjoint (α := Mark)) fun t : Strand => t.2.1) :=
          ⟨fun _ _ h => h.symm⟩
        exact (List.nodup_flatMap.1 h1).2.forall hr ht hrt h hxt
      dsimp only
      rw [if_neg (h4 (Or.inl rfl)), if_neg (h4 (Or.inr rfl)), hself h5]
      exact Prod.ext rfl (Prod.ext (by simp) rfl)
  · refine (List.map_congr_left fun w hw => ?_).trans (List.map_id _)
    exact hself fun h =>
      h3 x (List.mem_flatMap.2 ⟨t, ht, hxt⟩) x (List.mem_flatten.2 ⟨w, hw, h⟩) rfl

/-- Removing crossings is dressing. -/
theorem without_eq_dress (cs : List ℕ) (d : Diagram Bool) : without cs d =
    d.dress (fun z => if ∀ c ∈ cs, z.chord ≠ some c then [z] else []) (fun _ => []) d.chords := by
  have hf : ∀ w : List Mark, w.filter (fun x => decide (∀ c ∈ cs, x.chord ≠ some c)) =
      w.flatMap fun z => if ∀ c ∈ cs, z.chord ≠ some c then [z] else [] := fun w => by
    induction w with
    | nil => rfl
    | cons x w ih =>
      rw [List.flatMap_cons, ← ih, List.filter_cons]
      simp only [decide_eq_true_eq]
      split_ifs <;> rfl
  simp [without, reword, dress, hf]

/-- A piece that crosses the leg `l + 2` of a vertex next to it, where it has come from the leg `l`,
slid on across the vertex, crosses the leg `l + 1` twice; without these two crossings it is where it
has been. -/
theorem without_slid_slid (he : IsDiagram e) {up q : Bool} {u : ℕ} {l : Leg} {c c₁ c₂ a b : ℕ}
    (h₁ : c₁ ∉ names e) (h₂ : c₂ ∉ names e) (hb : b ∉ names e)
    (hn : [c₁, c₂, a, b].Nodup) (hnext : NextTo (legMark up c) (End.leg u l) e)
    {f : ℕ → ℕ} (hf : f a = c) (hf' : ∀ k ∈ names e, f k = k) :
    (without [c₁, b] (slid up u (l + 2) c₂ a b (!q) (slid up u l c c₁ c₂ q e))).relabel f e.chords =
      e := by
  have hE : ∀ {d : Diagram Bool}, d.strandEnds.Nodup → ∀ t ∈ d.strands, t.1 ≠ t.2.2 :=
    fun h t ht => by
      have := (List.nodup_flatMap.1 h).1 t ht
      simpa using this
  have hE₀ := HasSkeleton.nodup_strandEnds he.1.1
  have e1 := slid_eq_dress (up := up) (v := u) (l := l) (c := c) (c₁ := c₁) (c₂ := c₂) (q := q)
    (hE hE₀)
  obtain ⟨B, hB⟩ : ∃ B : Mark → List Mark, B = fun z => List.flatMap (fun z =>
      List.flatMap (fun z => [Mark.map f z]) (if ∀ c ∈ [c₁, b], z.chord ≠ some c then [z] else []))
        (slidMark up c₂ a b (!q) z) := ⟨_, rfl⟩
  have hch : ∀ k, (legMark up k).chord = some k ∧ (pieceMark up k).chord = some k := fun k =>
    ⟨chord_legMark up k, chord_pieceMark up k⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6, -⟩ := hn
  have b1 : B (legMark up c₂) = [] := by simp [hB, slidMark]
  have b2 : B (pieceMark up c₂) = [pieceMark up c] := by
    have h : pieceMark up c₂ ≠ legMark up c₂ := (legMark_ne_pieceMark _ _ _).symm
    cases q <;> simp [hB, slidMark, pair, h, hch, Ne.symm n2, n6, map_pieceMark, hf]
  have b3 : B (legMark up c₁) = [] := by
    simp [hB, slidMark, hch, legMark_inj, legMark_ne_pieceMark, n1]
  have b4 : B (pieceMark up c₁) = [] := by
    simp [hB, slidMark, hch, pieceMark_inj, (legMark_ne_pieceMark _ _ _).symm, n1]
  have b5 : ∀ z ∈ e.marks, B z = [z] := fun z hz => by
    have hz' : ∀ k, k ∉ names e → z.chord ≠ some k := fun k hk h =>
      hk (mem_names hz h)
    have h3 : z ≠ legMark up c₂ := fun h => hz' _ h₂ (h ▸ (hch _).1)
    have h4 : z ≠ pieceMark up c₂ := fun h => hz' _ h₂ (h ▸ (hch _).2)
    have h5 : z.map f = z := by
      rcases mark_cases hz with ⟨k, hk, rfl | rfl⟩ | rfl
      · exact congrArg Mark.over (hf' k hk)
      · exact congrArg Mark.under (hf' k hk)
      · rfl
    simp [hB, slidMark, h3, h4, hz' _ h₁, hz' _ hb, h5]
  rw [e1, slid_eq_dress (hE (by rw [strandEnds_dress]; exact hE₀)), without_eq_dress,
    relabel_eq_dress, dress_dress, dress_dress, dress_dress]
  · rw [← hB]
    refine (dress_congr _ (fun z hz => ?_) fun ε => ?_).trans
      (dress_of_nextTo he.1.1 he.nodup_marks hnext)
    · unfold slidMark
      by_cases h1 : z = legMark up c
      · rw [if_pos h1, if_pos h1]
        rfl
      rw [if_neg h1, if_neg h1]
      by_cases h2 : z = pieceMark up c
      · rw [if_pos h2, h2]
        cases q <;> simp [pair, b2, b4]
      · rw [if_neg h2, List.flatMap_singleton, b5 z hz]
    · rcases ε with i | ⟨w, k⟩ | i
      · rfl
      · change atVertex 0 (fun _ => []) (End.leg w k) ++ [] ++
          List.flatMap _ (atVertex u _ (End.leg w k)) ++
          List.flatMap _ (atVertex u _ (End.leg w k)) = if End.leg w k = End.leg u l then _ else _
        rw [atVertex_nil, atVertex_leg, atVertex_leg]
        by_cases hw : w = u
        · subst hw
          have h3 : ∀ l k : Leg, k = l ∧ k = l + 2 + 1 ∧ k ≠ l + 1 ∧ k ≠ l + 2 ∨
              k = l + 1 ∧ k ≠ l + 2 + 1 ∧ k = l + 2 + 2 ∧ k ≠ l ∨
                k = l + 2 ∧ k ≠ l + 2 + 1 ∧ k ≠ l + 2 + 2 ∧ k ≠ l + 1 ∧ k ≠ l := by decide
          have h4 : End.leg w k = End.leg w l ↔ k = l :=
            ⟨fun h => (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2, fun h => h ▸ rfl⟩
          simp only [if_true, h4]
          rcases h3 l k with ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4, k5⟩
          · rw [if_pos k2, if_neg k3, if_neg k4, if_pos k1]
            simp [hch, Ne.symm n2, n6, map_legMark, hf]
          · rw [if_neg k2, if_pos k3, if_pos k1, if_neg k4]
            simp [b3, hch]
          · rw [if_neg k2, if_neg k3, if_neg k4, if_pos k1, if_neg k5]
            simp [b1]
        · have : End.leg w k ≠ End.leg u l := fun h =>
            hw (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1
          simp [hw, this]
      · rfl
  · have key : ∀ ε, ∀ z ∈ atVertex u (fun k => if k = l + 1 then [legMark up c₁] else
        if k = l + 2 then [legMark up c₂] else []) ε, (B z).reverse = B z := by
      rintro (i | ⟨w, k⟩ | i) z hz
      · cases hz
      · change z ∈ (if w = u then _ else _) at hz
        split_ifs at hz <;> simp only [List.mem_singleton, List.not_mem_nil] at hz
        · rw [hz, b3]
          rfl
        · rw [hz, b1]
          rfl
      · cases hz
    simpa only [hB] using key
  · intro ε z _
    split_ifs <;> rfl
  · exact fun _ _ h => absurd h List.not_mem_nil

/-- The two crossings with the leg `l + 1` are consecutive on the leg and on the piece. -/
theorem adjacent_slid_slid (he : IsDiagram e) {up q : Bool} {u : ℕ} {l : Leg} {c c₁ c₂ a b : ℕ}
    (hn : c₁ ≠ c₂) (hul : u < e.vertices.length) (hc : c ∈ names e) (x : Bool → ℕ → Mark)
    (hx : x = legMark ∨ x = pieceMark) :
    Adjacent (x up c₁) (x up b) (slid up u (l + 2) c₂ a b (!q) (slid up u l c c₁ c₂ q e)) := by
  have hE : ∀ {d : Diagram Bool}, d.strandEnds.Nodup → ∀ t ∈ d.strands, t.1 ≠ t.2.2 :=
    fun h t ht => by
      have := (List.nodup_flatMap.1 h).1 t ht
      simpa using this
  have hE₀ := HasSkeleton.nodup_strandEnds he.1.1
  have e1 := slid_eq_dress (up := up) (v := u) (l := l) (c := c) (c₁ := c₁) (c₂ := c₂) (q := q)
    (hE hE₀)
  rw [e1, slid_eq_dress (hE (by rw [strandEnds_dress]; exact hE₀)), dress_dress]
  · have hk : ∀ l : Leg, l + 1 ≠ l + 2 + 1 ∧ l + 1 = l + 2 + 2 := by decide
    rcases hx with rfl | rfl
    · refine (adjacent_dress_end _ _ (ε := End.leg u (l + 1)) (t := []) ?_ ?_).symm
      · exact he.1.1.mem_iff.2 (mem_skeletonEnds_leg hul _)
      · simp [slidMark, atVertex_leg, hk l, legMark_inj, legMark_ne_pieceMark, hn]
    · have h1 : ∀ k k', pieceMark up k ≠ legMark up k' := fun k k' =>
        (legMark_ne_pieceMark _ _ _).symm
      have hz : pieceMark up c ∈ e.marks := by
        have := he.1.mem_marks (lt_of_mem_names he.1 hc)
        cases up
        exacts [this.2, this.1]
      cases q
      · refine Or.inr (before_dress_mark _ _ hz (u := [pieceMark up a]) (v := []) ?_)
        simp [slidMark, pair, h1, pieceMark_inj, hn]
      · refine Or.inl (before_dress_mark _ _ hz (u := []) (v := [pieceMark up a]) ?_)
        simp [slidMark, pair, h1, pieceMark_inj, hn]
  · rintro (i | ⟨w, k⟩ | i) z hz
    · cases hz
    · change z ∈ (if w = u then _ else _) at hz
      split_ifs at hz <;> simp only [List.mem_singleton, List.not_mem_nil] at hz
      · simp [slidMark, hz, legMark_inj, legMark_ne_pieceMark, hn]
      · simp [slidMark, hz]
    · cases hz

/-- A slide from a leg of a vertex is, for the unzip, a slide from the leg before it. -/
theorem isotopic_unzipFrom_of_next {up : Bool} {u c : ℕ} {l : Leg}
    (H : ∀ {e : Diagram Bool} {up : Bool} {c : ℕ}, IsDiagram e → UnzipAt v v' e →
      u < e.vertices.length → c < e.chords.length →
        NextTo (legMark up c) (End.leg u (l + 2)) e →
          Isotopic (unzipFrom v e) (unzipFrom v (slide up u (l + 2) c e)))
    (he : IsDiagram e) (hu : UnzipAt v v' e) (hul : u < e.vertices.length)
    (hc : c < e.chords.length) (hn : NextTo (legMark up c) (End.leg u l) e) :
    Isotopic (unzipFrom v e) (unzipFrom v (slide up u l c e)) := by
  set n := e.chords.length with hn'
  obtain ⟨away, haway⟩ : ∃ away : Leg → Bool, ∀ k, away k = (e.strandFrom (End.leg u k)).isSome :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = if away l != away (l + 1) then sgn e c else !sgn e c := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂⟩ : ∃ s₂, s₂ = if away l != away (l + 2) then sgn e c else !sgn e c := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ → Bool, s = fun k => if k = n then s₁ else if k = n + 1 then s₂ else
    if k = n + 2 then sgn e c else if k = n + 3 then !s₁ else sgn e k := ⟨_, rfl⟩
  have t1 : s n = s₁ := by simp [hs]
  have t2 : s (n + 1) = s₂ := by simp [hs]
  have t3 : s (n + 2) = sgn e c := by simp [hs]
  have t4 : s (n + 3) = !s₁ := by simp [hs]
  have t5 : ∀ k < n, s k = sgn e k := fun k hk => by
    rw [hs]
    dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hcn : c ∈ names e := Or.inl (he.1.mem_marks hc).1
  have hfar : ∀ k, n ≤ k → k ∉ names e := fun k hk h => by
    have := lt_of_mem_names he.1 h
    omega
  have h₀ : Numbers id s e e := (numbers_self he.1).congr rfl fun k hk =>
    t5 k (lt_of_mem_names he.1 hk)
  have hE : ∀ t ∈ e.strands, t.1 ≠ t.2.2 := fun t ht => by
    have := (List.nodup_flatMap.1 (HasSkeleton.nodup_strandEnds he.1.1)).1 t ht
    simpa using this
  -- the first slide
  obtain ⟨q, hq⟩ : ∃ q, q = ((s c == away l) == up) := ⟨_, rfl⟩
  obtain ⟨f₁, -, -, hr₁, hf₁⟩ := h₀.exists_slide (up := up) (c₁ := n) (c₂ := n + 1) (q := q) he hul
    hn (hfar _ le_rfl) (hfar _ (Nat.le_succ n)) (Nat.lt_succ_self n).ne haway
    (by rw [t1, t5 c hc, hs₁]) (by rw [t2, t5 c hc, hs₂]) hq
  have he₁ := he.slide hr₁
  have hd₁ := slid_eq_dress (up := up) (v := u) (l := l) (c := c) (c₁ := n) (c₂ := n + 1) (q := q)
    hE
  have hn₁ : ∀ k, n + 2 ≤ k → k ∉ names (slid up u l c n (n + 1) q e) := fun k hk h => by
    rcases names_slid h with h | h | h
    · omega
    · omega
    · exact hfar k (by omega) h.1
  have hnext₁ : NextTo (legMark up (n + 1)) (End.leg u (l + 2)) (slid up u l c n (n + 1) q e) := by
    rw [hd₁]
    refine nextTo_dress _ _ (he.1.1.mem_iff.2 (mem_skeletonEnds_leg hul _)) (t := []) ?_
    have : ∀ l : Leg, l + 2 ≠ l + 1 := by decide
    simp [atVertex_leg, this l]
  -- the second slide
  obtain ⟨l₁, l₂⟩ : l + 2 + 1 = l ∧ l + 2 + 2 = l + 1 :=
    (by decide : ∀ l : Leg, l + 2 + 1 = l ∧ l + 2 + 2 = l + 1) l
  obtain ⟨f₂, hc₂, hnext₂, hr₂, hf₂⟩ := hf₁.exists_slide (up := up) (c₁ := n + 2) (c₂ := n + 3)
    (q := !q) (away := away) he₁ (by rw [hd₁]; exact hul) hnext₁ (hn₁ _ le_rfl)
    (hn₁ _ (Nat.le_succ _)) (Nat.lt_succ_self _).ne
    (fun k => by rw [hd₁, haway, isSome_strandFrom_dress])
    (by
      rw [t3, t2, hs₂, l₁]
      cases away l <;> cases away (l + 2) <;> cases sgn e c <;> rfl)
    (by
      rw [t4, t2, hs₁, hs₂, l₂]
      cases away l <;> cases away (l + 1) <;> cases away (l + 2) <;> cases sgn e c <;> rfl)
    (by
      rw [hq, t5 c hc, t2, hs₂]
      cases away l <;> cases away (l + 2) <;> cases sgn e c <;> cases up <;> rfl)
  have he₂ := he₁.slide hr₂
  -- the two crossings that disappear
  have hne : n ≠ n + 1 := (Nat.lt_succ_self n).ne
  have k₁ := adjacent_slid_slid (a := n + 2) (b := n + 3) (q := q) (l := l) (up := up) he hne hul
    hcn legMark (Or.inl rfl)
  have k₂ := adjacent_slid_slid (a := n + 2) (b := n + 3) (q := q) (l := l) (up := up) he hne hul
    hcn pieceMark (Or.inr rfl)
  set d₂ := slid up u (l + 2) (n + 1) (n + 2) (n + 3) (!q) (slid up u l c n (n + 1) q e) with hd₂
  have k₃ : Adjacent (Mark.over n) (Mark.over (n + 3)) d₂ ∧
      Adjacent (Mark.under n) (Mark.under (n + 3)) d₂ := by
    cases up
    exacts [⟨k₁, k₂⟩, ⟨k₂, k₁⟩]
  have m₁ : n ∈ names d₂ ∧ n + 3 ∈ names d₂ := by
    rcases k₃.1 with h | h
    · exact ⟨Or.inl (mem_of_before h).1, Or.inl (mem_of_before h).2⟩
    · exact ⟨Or.inl (mem_of_before h).2, Or.inl (mem_of_before h).1⟩
  obtain ⟨f₃, hf₃⟩ := hf₂.without (cs := [n, n + 3]) (by simp [m₁])
  have hr₃ : MoveR2 (slide up u (l + 2) (f₁ (n + 1)) (slide up u l (id c) e))
      ((slide up u (l + 2) (f₁ (n + 1)) (slide up u l (id c) e)).removeChords
        ([n, n + 3].map f₂)) :=
    ⟨f₂ n, List.mem_range.2 (hf₂.lt m₁.1), f₂ (n + 3), List.mem_range.2 (hf₂.lt m₁.2),
      by rw [hf₂.sgn_eq _ m₁.1, hf₂.sgn_eq _ m₁.2, t1, t4]; cases s₁ <;> decide,
      k₃.1.imp hf₂.before hf₂.before, k₃.2.imp hf₂.before hf₂.before, rfl⟩
  have he₃ := he₂.moveR2 hr₃
  -- without them the diagram is the first one
  have hnm : ∀ k ∈ names (without [n, n + 3] d₂), k = n + 2 ∨ k < n ∧ k ≠ c := fun k hk => by
    rw [mem_names_without] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    rcases names_slid hk.1 with h | h | ⟨h, h'⟩
    · exact Or.inl h
    · exact absurd h hk.2.2
    · rcases names_slid h with h | h | ⟨h, h''⟩
      · exact absurd h hk.2.1
      · exact absurd h h'
      · exact Or.inr ⟨lt_of_mem_names he.1 h, h''⟩
  have hf : Numbers (fun k => if k = n + 2 then c else k) s (without [n, n + 3] d₂) e := by
    have hlt : ∀ k < n, (if k = n + 2 then c else k) = k := fun k hk => if_neg (by omega)
    refine ⟨he.1, ?_, fun i hi j hj hij => ?_, fun k hk => ?_⟩
    · exact without_slid_slid he (hfar _ le_rfl) (hfar _ (Nat.le_succ n))
        (hfar _ (Nat.le_add_right n 3)) (by simp) hn (if_pos rfl)
        fun k hk => hlt k (lt_of_mem_names he.1 hk)
    · rcases hnm i hi with rfl | ⟨h1, h2⟩ <;> rcases hnm j hj with rfl | ⟨h3, h4⟩
      · rfl
      · rw [if_pos rfl, hlt j h3] at hij
        exact absurd hij.symm h4
      · rw [if_pos rfl, hlt i h1] at hij
        exact absurd hij h2
      · rwa [hlt i h1, hlt j h3] at hij
    · rcases hnm k hk with rfl | ⟨h1, -⟩
      · rw [if_pos rfl, t3]
      · rw [hlt k h1, t5 k h1]
  have g₁ := (Move.unzipAt_iff ⟨he, he₁, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hr₁))))⟩ v v').2 hu
  have g₂ := (Move.unzipAt_iff ⟨he₁, he₂, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hr₂))))⟩ v v').2 g₁
  have g₃ := (Move.unzipAt_iff ⟨he₂, he₃, Or.inr (Or.inr (Or.inr (Or.inl hr₃)))⟩ v v').2 g₂
  exact ((isotopic_unzipFrom_of_numbers he he₃ hf hf₃ hu g₃ (he.unzipFrom v)).trans _ _ _
    (isotopic_unzipFrom_of_moveR2 he₂ he₃ hr₃ g₂ g₃ (he₂.unzipFrom v)).symm).trans _ _ _
      (H he₁ g₁ hul hc₂ hnext₂).symm

end WFoamB.SKTG
