import Canon.Lemmas.WFoam.SKTG.Plane.Plain
import Canon.Lemmas.WFoam.SKTG.Plane.Rules

/-!
# Planar diagrams glued together

A planar diagram with two ends, inserted into an edge or a closed component of a planar diagram,
gives a planar diagram: a flow on the result restricts to both parts, and the heights for the two
restrictions agree up to a constant.

## Main results

* `WFoamB.SKTG.planar_of_cutsAt`.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram Function

variable {α β : Type} {ι : α → α} {F : Mark → Bool → α} {T T' S : Diagram Bool}

/-- Values on the marks of a juxtaposition, from those on the marks of its two parts, the first of
which has `n` chords. -/
def joinMark (n : ℕ) (A B : Mark → β) : Mark → β
  | Mark.over c => if c < n then A (Mark.over c) else B (Mark.over (c - n))
  | Mark.under c => if c < n then A (Mark.under c) else B (Mark.under (c - n))
  | Mark.wen => A Mark.wen

/-- Values at the ends of a diagram glued from two parts, the first of which has `n` vertices: the
legs of each part keep their values, and tangle ends and caps are read off from the first part. The
second part is one without caps, whose tangle ends are glued or treated separately. -/
def joinEnd (n : ℕ) (A B : End → β) : End → β
  | End.leg v l => if v < n then A (End.leg v l) else B (End.leg (v - n) l)
  | End.tangle i => A (End.tangle i)
  | End.cap c => A (End.cap c)

theorem follows_juxt {E₀ E₁ : End → α} : Follows ι F E₀ E₁ (juxt T S) ↔ Follows ι F E₀ E₁ T ∧
    Follows ι (fun x => F (x.map (· + T.chords.length)))
      (fun e => E₀ (e.map (· + T.ends) (· + T.vertices.length) (· + T.caps)))
      (fun e => E₁ (e.map (· + T.ends) (· + T.vertices.length) (· + T.caps))) S := by
  simp only [Follows, juxt, strands_mk, loops_mk, List.mem_append, or_imp, forall_and,
    List.forall_mem_map, runs_map]
  tauto

/-- The tangle ends of a diagram are numbered below their number. -/
theorem ne_tangle_of_mem (hT : T.HasSkeleton) (i : ℕ) : ∀ e ∈ T.strandEnds,
    e ≠ End.tangle (T.ends + i) := fun e he => by
  rcases mem_skeletonEnds_cases (hT.subset he) with ⟨k, hk, rfl⟩ | ⟨v, -, l, rfl⟩ | ⟨c, -, rfl⟩
  · exact fun h => by have := Sum.inl.inj h; omega
  · exact Sum.inr_ne_inl
  · exact Sum.inr_ne_inl

section Join

variable {e : Diagram Bool} {R : Rule α} {E ES : End → α}

theorem sgn_of_chords_eq (hch : e.chords = T.chords ++ S.chords) :
    (∀ c < T.chords.length, sgn e c = sgn T c) ∧ ∀ c, sgn e (c + T.chords.length) = sgn S c := by
  refine ⟨fun c hc => ?_, fun c => ?_⟩
  · rw [sgn, hch, List.getD_append _ _ _ _ hc, sgn]
  · rw [sgn, hch, List.getD_append_right _ _ _ _ (Nat.le_add_left ..), Nat.add_sub_cancel, sgn]

/-- Values that obey a rule on a diagram glued from two parts obey it on the first part. -/
theorem Obeys.left (h : Obeys R F E e) (hch : e.chords = T.chords ++ S.chords)
    (hve : e.vertices = T.vertices ++ S.vertices) (hf : Follows R.opp F E E T) : Obeys R F E T :=
  ⟨hf, fun c hc => (sgn_of_chords_eq hch).1 c hc ▸ h.crossing c (by simp [hch]; omega),
    fun v hv => h.vertex v (by simp [hve]; omega)⟩

/-- Values that obey a rule on a diagram glued from two parts obey it on the second part. -/
theorem Obeys.right (h : Obeys R F E e) (hch : e.chords = T.chords ++ S.chords)
    (hve : e.vertices = T.vertices ++ S.vertices)
    (hE : ∀ v l, ES (End.leg v l) = E (End.leg (v + T.vertices.length) l))
    (hf : Follows R.opp (fun m => F (m.map (· + T.chords.length))) ES ES S) :
    Obeys R (fun m => F (m.map (· + T.chords.length))) ES S :=
  ⟨hf, fun c hc => (sgn_of_chords_eq hch).2 c ▸ h.crossing (c + T.chords.length)
    (by simp [hch]; omega), fun v hv => by
      rw [hE, hE, hE]
      exact h.vertex (v + T.vertices.length) (by simp [hve]; omega)⟩

/-- The heights for the two parts of a glued diagram are heights for the whole once they follow its
edges and are right at its tangle ends. -/
theorem IsLift.join {F : Mark → Bool → ℚ} {E ES : End → ℚ} {FT FS : Mark → Bool → ℚ × ℚ}
    {ET ES' E' : End → ℚ × ℚ} (hT : IsLift F E FT ET T)
    (hS : IsLift (fun m => F (m.map (· + T.chords.length))) ES FS ES' S)
    (hch : e.chords = T.chords ++ S.chords) (hve : e.vertices = T.vertices ++ S.vertices)
    (hE : ∀ v l, ES (End.leg v l) = E (End.leg (v + T.vertices.length) l))
    (h₁ : ∀ v < T.vertices.length, ∀ l, E' (End.leg v l) = ET (End.leg v l))
    (h₂ : ∀ v l, E' (End.leg (v + T.vertices.length) l) = ES' (End.leg v l))
    (hf : Follows Prod.swap (joinMark T.chords.length FT FS) E' E' e)
    (ht : ∀ i < e.ends, (E' (End.tangle i)).1 - (E' (End.tangle i)).2 = E (End.tangle i))
    (he : e.ends = 2 → E' (End.tangle 1) = (E' (End.tangle 0)).swap) :
    IsLift F E (joinMark T.chords.length FT FS) E' e := by
  have hc : ∀ c < T.chords.length, joinMark T.chords.length FT FS (Mark.over c) = FT (Mark.over c) ∧
      joinMark T.chords.length FT FS (Mark.under c) = FT (Mark.under c) := fun c hc =>
    ⟨if_pos hc, if_pos hc⟩
  have hc' : ∀ c, joinMark T.chords.length FT FS (Mark.over (c + T.chords.length)) =
      FS (Mark.over c) ∧ joinMark T.chords.length FT FS (Mark.under (c + T.chords.length)) =
        FS (Mark.under c) := fun c => by simp [joinMark]
  have hs := sgn_of_chords_eq hch
  have hcl : e.chords.length = T.chords.length + S.chords.length := by rw [hch, List.length_append]
  have hvl : e.vertices.length = T.vertices.length + S.vertices.length := by
    rw [hve, List.length_append]
  refine ⟨⟨hf, fun c h => ?_, fun v h => ?_⟩, fun c h => ?_, fun v h => ?_, ht, he⟩
  · rcases Nat.lt_or_ge c T.chords.length with h' | h'
    · rw [(hc c h').1, (hc c h').2, hs.1 c h']
      exact hT.crossing c h'
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' h'
      rw [(hc' c).1, (hc' c).2, hs.2]
      exact hS.crossing c (by omega)
  · rcases Nat.lt_or_ge v T.vertices.length with h' | h'
    · rw [h₁ v h', h₁ v h', h₁ v h']
      exact hT.vertex v h'
    · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' h'
      rw [h₂, h₂, h₂]
      exact hS.vertex v (by omega)
  · rcases Nat.lt_or_ge c T.chords.length with h' | h'
    · rw [(hc c h').1, (hc c h').2]
      exact hT.mark c h'
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' h'
      rw [(hc' c).1, (hc' c).2]
      exact hS.mark c (by omega)
  · rcases Nat.lt_or_ge v T.vertices.length with h' | h'
    · simp only [h₁ v h']
      exact hT.leg v h'
    · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' h'
      simp only [h₂, ← hE]
      exact hS.leg v (by omega)

theorem joinMark_eq_left {n : ℕ} {A B : Mark → β} (hT : T.Valid) (hn : T.chords.length = n) :
    ∀ m ∈ T.marks, joinMark n A B m = A m := fun m hm => by
  rcases hT.mark_lt hm with rfl | ⟨c, hc, rfl | rfl⟩
  exacts [rfl, if_pos (hn ▸ hc), if_pos (hn ▸ hc)]

theorem joinMark_eq_right {n : ℕ} {A B : Mark → β} (hS : Mark.wen ∉ S.marks) :
    ∀ m ∈ S.marks, joinMark n A B (m.map (· + n)) = B m := fun m hm => by
  rcases m with (c | c) | ⟨⟩
  · exact (if_neg (Nat.le_add_left n c).not_gt).trans (congrArg (fun k => B (Mark.over k))
      (Nat.add_sub_cancel ..))
  · exact (if_neg (Nat.le_add_left n c).not_gt).trans (congrArg (fun k => B (Mark.under k))
      (Nat.add_sub_cancel ..))
  · exact absurd hm hS

theorem joinEnd_eq_left {n : ℕ} {A B : End → β} (hT : T.HasSkeleton) (hn : T.vertices.length = n) :
    ∀ e ∈ T.strandEnds, joinEnd n A B e = A e := fun e he => by
  rcases mem_skeletonEnds_cases (hT.subset he) with ⟨k, -, rfl⟩ | ⟨v, hv, l, rfl⟩ | ⟨c, -, rfl⟩
  exacts [rfl, if_pos (hn ▸ hv), rfl]

theorem joinEnd_leg {n : ℕ} {A B : End → β} (v : ℕ) (l : Leg) :
    joinEnd n A B (End.leg (v + n) l) = B (End.leg v l) := by simp [joinEnd]

end Join

/-- The diagram `T'` is the diagram `T` with an edge or a closed component cut open: it stops at the
new end `x` and starts again at the new end `y`. Values that follow `T'` and fit together at the cut
follow `T`, and the heights for a flow on `T` are heights on `T'` that fit together at the cut. -/
structure CutsAt (x y : End) (T T' : Diagram Bool) : Prop where
  ends : T'.ends = T.ends
  vertices : T'.vertices = T.vertices
  caps : T'.caps = T.caps
  chords : T'.chords = T.chords
  starts : T'.starts.Perm (y :: T.starts)
  stops : T'.stops.Perm (x :: T.stops)
  marks : T'.marks ⊆ T.marks
  join : ∀ {F : Mark → Bool → ℚ} {E p}, Follows flowRule.opp F (update E y p)
    (update E x (flowRule.opp p)) T' → Follows flowRule.opp F E E T
  lift : ∀ {F E F' E' p}, IsLift F E F' E' T →
    Follows flowRule.opp F (update E y p) (update E x (flowRule.opp p)) T' →
      ∃ p' : ℚ × ℚ, p'.1 - p'.2 = p ∧
        Follows sideRule.opp F' (update E' y p') (update E' x (sideRule.opp p')) T'

/-- The ends at a cut of a juxtaposition. -/
theorem CutsAt.juxt_facts (hT : T.Valid) (hS : S.Valid) {i j : ℕ} (hi : End.tangle i ∈ S.starts)
    (hj : End.tangle j ∈ S.stops)
    (h : CutsAt (End.tangle (T.ends + i)) (End.tangle (T.ends + j)) T T') :
    ((juxt T' S).starts.Nodup ∧ (juxt T' S).stops.Nodup) ∧
      ∀ e ∈ [End.tangle (T.ends + j), End.tangle (T.ends + i)],
        e ∈ (juxt T' S).starts ∧ e ∈ (juxt T' S).stops := by
  set x := End.tangle (T.ends + i)
  set y := End.tangle (T.ends + j)
  have hV : (juxt T S).Valid := Valid.juxt hT hS
  have hst : (juxt T S).starts = T.starts ++ S.starts.map
      (End.map (· + T.ends) (· + T.vertices.length) (· + T.caps)) := by
    simp [Diagram.starts, juxt, Function.comp_def]
  have hsp : (juxt T S).stops = T.stops ++ S.stops.map
      (End.map (· + T.ends) (· + T.vertices.length) (· + T.caps)) := by
    simp [Diagram.stops, juxt, Function.comp_def]
  have hx0 : x ∈ (juxt T S).starts := by
    rw [hst]
    exact List.mem_append_right _ (List.mem_map.2 ⟨_, hi, congrArg End.tangle (Nat.add_comm ..)⟩)
  have hy1 : y ∈ (juxt T S).stops := by
    rw [hsp]
    exact List.mem_append_right _ (List.mem_map.2 ⟨_, hj, congrArg End.tangle (Nat.add_comm ..)⟩)
  have hJ0 : (juxt T' S).starts.Perm (y :: (juxt T S).starts) := by
    rw [hst, ← List.cons_append]
    refine (List.Perm.of_eq ?_).trans (h.starts.append_right _)
    simp [Diagram.starts, juxt, Function.comp_def, h.ends, h.vertices, h.caps]
  have hJ1 : (juxt T' S).stops.Perm (x :: (juxt T S).stops) := by
    rw [hsp, ← List.cons_append]
    refine (List.Perm.of_eq ?_).trans (h.stops.append_right _)
    simp [Diagram.stops, juxt, Function.comp_def, h.ends, h.vertices, h.caps]
  refine ⟨⟨hJ0.nodup_iff.2 (List.nodup_cons.2 ⟨fun e => HasSkeleton.not_mem_stops hV.1 e hy1,
    HasSkeleton.nodup_starts hV.1⟩), hJ1.nodup_iff.2 (List.nodup_cons.2
      ⟨HasSkeleton.not_mem_stops hV.1 hx0, HasSkeleton.nodup_stops hV.1⟩)⟩, fun e he => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rw [hJ0.mem_iff, hJ1.mem_iff]
  rcases he with rfl | rfl
  exacts [⟨List.mem_cons_self, List.mem_cons_of_mem _ hy1⟩,
    ⟨List.mem_cons_of_mem _ hx0, List.mem_cons_self⟩]

/-- Values follow the diagram glued into a cut exactly when they follow both parts, for suitable
values at the cut. -/
theorem follows_glue (hι : Involutive ι) {E : End → α} (hT : T.Valid) (hS : S.Valid) {i j : ℕ}
    (hij : i ≠ j) (hi : End.tangle i ∈ S.starts) (hj : End.tangle j ∈ S.stops)
    (h : CutsAt (End.tangle (T.ends + i)) (End.tangle (T.ends + j)) T T') :
    Follows ι F E E ((fuse (End.tangle (T.ends + j)) (fuse (End.tangle (T.ends + i))
      (juxt T' S))).setEnds T.ends) ↔ ∃ p q : α,
        Follows ι F (update E (End.tangle (T.ends + j)) q)
          (update E (End.tangle (T.ends + i)) (ι p)) T' ∧
        Follows ι (fun m => F (m.map (· + T.chords.length)))
          (update (fun e => E (e.map (· + T.ends) (· + T.vertices.length) (· + T.caps)))
            (End.tangle i) p)
          (update (fun e => E (e.map (· + T.ends) (· + T.vertices.length) (· + T.caps)))
            (End.tangle j) (ι q)) S := by
  obtain ⟨⟨hn0, hn1⟩, hmem⟩ := h.juxt_facts hT hS hi hj
  set x := End.tangle (T.ends + i)
  set y := End.tangle (T.ends + j)
  have hxy : y ≠ x := fun e => hij (Nat.add_left_cancel (Sum.inl.inj e)).symm
  have hsx : End.map (· + T.ends) (· + T.vertices.length) (· + T.caps) (End.tangle i) = x :=
    congrArg End.tangle (Nat.add_comm ..)
  have hsy : End.map (· + T.ends) (· + T.vertices.length) (· + T.caps) (End.tangle j) = y :=
    congrArg End.tangle (Nat.add_comm ..)
  have hTe : ∀ e ∈ T.strandEnds, e ≠ x ∧ e ≠ y := fun e he =>
    ⟨ne_tangle_of_mem hT.1 i e he, ne_tangle_of_mem hT.1 j e he⟩
  have hS0 : ∀ e ∈ S.starts, e ≠ End.tangle j := fun e he h =>
    HasSkeleton.not_mem_stops hS.1 he (h ▸ hj)
  have hS1 : ∀ e ∈ S.stops, e ≠ End.tangle i := fun e he h =>
    HasSkeleton.not_mem_stops hS.1 hi (h ▸ he)
  have hinj := End.map_injective (fun _ _ h => Nat.add_right_cancel h : (· + T.ends).Injective)
    (fun _ _ h => Nat.add_right_cancel h : (· + T.vertices.length).Injective)
    (fun _ _ h => Nat.add_right_cancel h : (· + T.caps).Injective)
  refine (follows_foldr_fuse (εs := [y, x]) hι (by simpa using hxy) hn0 hn1 hmem).trans ?_
  have key : ∀ M : End → α, Follows ι F (fun e => if e ∈ [y, x] then M e else E e)
        (fun e => if e ∈ [y, x] then ι (M e) else E e) (juxt T' S) ↔
      Follows ι F (update E y (M y)) (update E x (ι (M x))) T' ∧
      Follows ι (fun m => F (m.map (· + T.chords.length)))
        (update (fun e => E (e.map (· + T.ends) (· + T.vertices.length) (· + T.caps)))
          (End.tangle i) (M x))
        (update (fun e => E (e.map (· + T.ends) (· + T.vertices.length) (· + T.caps)))
          (End.tangle j) (ι (M y))) S := fun M => by
    rw [follows_juxt, h.chords, h.ends, h.vertices, h.caps]
    refine and_congr (follows_congr (fun _ _ => rfl) (fun e he => ?_) fun e he => ?_)
      (follows_congr (fun _ _ => rfl) (fun e he => ?_) fun e he => ?_)
    · rcases List.mem_cons.1 (h.starts.subset he) with rfl | he
      · simp
      · have := hTe e (mem_strandEnds_of_mem_starts he)
        simp [this.1, this.2]
    · rcases List.mem_cons.1 (h.stops.subset he) with rfl | he
      · simp
      · have := hTe e (mem_strandEnds_of_mem_stops he)
        simp [this.1, this.2]
    · have h2 : e.map (· + T.ends) (· + T.vertices.length) (· + T.caps) ≠ y := fun h =>
        hS0 e he (hinj (h.trans hsy.symm))
      by_cases he' : e = End.tangle i
      · subst he'
        simp [hsx]
      · have h3 : e.map (· + T.ends) (· + T.vertices.length) (· + T.caps) ≠ x := fun h =>
          he' (hinj (h.trans hsx.symm))
        simp [h2, h3, he']
    · have h2 : e.map (· + T.ends) (· + T.vertices.length) (· + T.caps) ≠ x := fun h =>
        hS1 e he (hinj (h.trans hsx.symm))
      by_cases he' : e = End.tangle j
      · subst he'
        simp [hsy]
      · have h3 : e.map (· + T.ends) (· + T.vertices.length) (· + T.caps) ≠ y := fun h =>
          he' (hinj (h.trans hsy.symm))
        simp [h2, h3, he']
  simp only [key]
  exact ⟨fun ⟨M, h⟩ => ⟨M x, M y, h⟩, fun ⟨p, q, h⟩ => ⟨update (fun _ => q) x p, by
    simpa [hxy] using h⟩⟩

/-- A planar diagram with two ends glued into a cut of a planar diagram gives a planar diagram. -/
theorem planar_of_cutsAt (hT : IsDiagram T) (hS : IsDiagram S) {i j : ℕ}
    (hij : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) (hS2 : S.ends = 2) (hi : End.tangle i ∈ S.starts)
    (hj : End.tangle j ∈ S.stops)
    (h : CutsAt (End.tangle (T.ends + i)) (End.tangle (T.ends + j)) T T')
    (he : IsPlain ((fuse (End.tangle (T.ends + j)) (fuse (End.tangle (T.ends + i))
      (juxt T' S))).setEnds T.ends)) :
    Planar ((fuse (End.tangle (T.ends + j)) (fuse (End.tangle (T.ends + i))
      (juxt T' S))).setEnds T.ends) := by
  rw [planar_iff_exists_isLift he.valid he.caps he.wen he.ends]
  intro F E hF
  have hfol := fun {α : Type} {ι : α → α} (hι : Involutive ι) {F : Mark → Bool → α} {E : End → α} =>
    follows_glue (F := F) (E := E) hι hT.1 hS.1 (by omega) hi hj h
  set x := End.tangle (T.ends + i)
  set y := End.tangle (T.ends + j)
  have hTe : ∀ e ∈ T.strandEnds, e ≠ x ∧ e ≠ y := fun e he =>
    ⟨ne_tangle_of_mem hT.1.1 i e he, ne_tangle_of_mem hT.1.1 j e he⟩
  have hS0 : ∀ e ∈ S.starts, e ≠ End.tangle j := fun e he h =>
    HasSkeleton.not_mem_stops hS.1.1 he (h ▸ hj)
  have hS1 : ∀ e ∈ S.stops, e ≠ End.tangle i := fun e he h =>
    HasSkeleton.not_mem_stops hS.1.1 hi (h ▸ he)
  set e := (fuse y (fuse x (juxt T' S))).setEnds T.ends with hedef
  have hch : e.chords = T.chords ++ S.chords := by
    show (fuse y (fuse x (juxt T' S))).chords = _
    rw [chords_fuse, chords_fuse, chords_juxt, h.chords]
  have hve : e.vertices = T.vertices ++ S.vertices := by
    show (fuse y (fuse x (juxt T' S))).vertices = _
    rw [vertices_fuse, vertices_fuse]
    exact congrArg (· ++ S.vertices) h.vertices
  obtain ⟨p, q, hTf, hSf⟩ := (hfol neg_involutive).1 hF.follows
  -- the flow on the inserted part
  let ES : End → ℚ := update (update (fun e => E (e.map (· + T.ends) (· + T.vertices.length)
    (· + T.caps))) (End.tangle i) p) (End.tangle j) (-q)
  have hijne : (End.tangle i : End) ≠ End.tangle j := fun e => by
    have := Sum.inl.inj e
    omega
  have hSo : Obeys flowRule (fun m => F (m.map (· + T.chords.length))) ES S := by
    refine hF.right hch hve (fun _ _ => rfl)
      ((follows_congr (fun _ _ => rfl) (fun e he => ?_) fun e he => ?_).1 hSf)
    · simp [ES, hS0 e he]
    · by_cases h : e = End.tangle j
      · simp [ES, h]
      · simp [ES, h, hS1 e he]
  obtain rfl : p = q := by
    have h0 := hSo.sum_ends hS.1 hS.2.1 hS.2.2.1
    have h1 : ES (End.tangle i) = p := by simp [ES, hijne]
    have h2 : ES (End.tangle j) = -q := by simp [ES]
    rw [hS2] at h0
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [List.range_succ, h1, h2] at h0 <;> linarith
  have hTo : Obeys flowRule F E T := hF.left hch hve (h.join hTf)
  -- the heights on the two parts agree at the cut, up to a constant
  obtain ⟨FT, ET, hLT⟩ := (planar_iff_exists_isLift hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1).1
    hT.2.2.2.2 F E hTo
  obtain ⟨FS, ES', hLS⟩ := (planar_iff_exists_isLift hS.1 hS.2.1 hS.2.2.1 hS.2.2.2.1).1
    hS.2.2.2.2 _ ES hSo
  obtain ⟨p', hp', hTf'⟩ := h.lift hLT hTf
  replace hLS := hLS.add_const (p'.1 - (ES' (End.tangle i)).1)
  have hpi : ES' (End.tangle i) + (p'.1 - (ES' (End.tangle i)).1, p'.1 - (ES' (End.tangle i)).1) =
      p' := by
    have h1 : ES (End.tangle i) = p := by simp [ES, hijne]
    have h2 := hLS.tangle i (by omega)
    rw [h1, ← hp'] at h2
    exact Prod.ext (by simp) (by simp at h2 ⊢; linarith)
  generalize p'.1 - (ES' (End.tangle i)).1 = k at hLS hpi
  generalize (fun m i => FS m i + (k, k)) = FS at hLS
  obtain ⟨ES₁, hES₁⟩ : ∃ E, E = fun e => ES' e + (k, k) := ⟨_, rfl⟩
  rw [← hES₁] at hLS
  replace hpi : ES₁ (End.tangle i) = p' := by rw [hES₁]; exact hpi
  have hpj : ES₁ (End.tangle j) = p'.swap := by
    have := hLS.ends hS2
    rw [← hpi]
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact this
    · rw [this, Prod.swap_swap]
  have hSe : ∀ e ∈ S.strandEnds, e = End.tangle i ∨ e = End.tangle j ∨ ∃ v l, e = End.leg v l :=
    fun e he => by
      rcases mem_skeletonEnds_cases (hS.1.1.subset he) with ⟨k, hk, rfl⟩ |
        ⟨v, -, l, rfl⟩ | ⟨c, hc, rfl⟩
      · rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hS2] at hk <;> interval_cases k <;> simp
      · exact Or.inr (Or.inr ⟨v, l, rfl⟩)
      · rw [hS.2.1] at hc
        omega
  have hkT := joinEnd_eq_left (A := ET) (B := ES₁) hT.1.1 rfl
  refine ⟨_, joinEnd T.vertices.length ET ES₁, hLT.join hLS hch hve (fun _ _ => rfl)
    (fun v hv l => if_pos hv) joinEnd_leg ?_ (fun i hi => hLT.tangle i hi) fun h2 => hLT.ends h2⟩
  refine (hfol Prod.swap_swap).2 ⟨p', p', (follows_congr
    (fun m hm => (joinMark_eq_left hT.1 rfl m (h.marks hm)).symm) (fun e he => ?_) fun e he => ?_).1
      hTf', (follows_congr (fun m hm => (joinMark_eq_right hS.2.2.1 m hm).symm) (fun e he => ?_)
      fun e he => ?_).1 hLS.follows⟩
  · rcases List.mem_cons.1 (h.starts.subset he) with rfl | he
    · simp
    · have he' := mem_strandEnds_of_mem_starts he
      simp [(hTe e he').2, hkT e he']
  · rcases List.mem_cons.1 (h.stops.subset he) with rfl | he
    · simp [sideRule]
    · have he' := mem_strandEnds_of_mem_stops he
      simp [(hTe e he').1, hkT e he']
  · obtain rfl | rfl | ⟨v, l, rfl⟩ := hSe e (mem_strandEnds_of_mem_starts he)
    · simp [hpi]
    · exact absurd rfl (hS0 _ he)
    · exact (joinEnd_leg v l).symm
  · obtain rfl | rfl | ⟨v, l, rfl⟩ := hSe e (mem_strandEnds_of_mem_stops he)
    · exact absurd rfl (hS1 _ he)
    · simp [hpj]
    · exact (joinEnd_leg v l).symm

end WFoamB.SKTG
