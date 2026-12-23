import Canon.Lemmas.WFoam.Symbol.Closed

/-!
# Every valid diagram is glued from crossings, vertices, caps and wens

A property of diagrams that is closed under gluing
(`WFoamB.Diagram.ClosedUnderGluing`) holds for every valid diagram without wens, and for every
valid diagram when it holds for the wen
(`WFoamB.Diagram.ClosedUnderGluing.of_valid`). The proof cuts the edges and the closed
components until every edge is *atomic*: an edge between two tangle ends with at most one mark,
or a bare edge between a tangle end and a vertex or a cap
(`WFoamB.Diagram.ClosedUnderGluing.of_atomic`); the last crossing, the last vertex, the last cap
or any remaining edge is then split off.
-/

namespace WFoamB

/-- The number `0` for a tangle end and `1` for an end at a vertex or at a cap. -/
def End.fixedCount : End → ℕ
  | End.tangle _ => 0
  | _ => 1

/-- An end of count `0` is a tangle end. -/
theorem End.exists_tangle {ε : End} (h : ε.fixedCount = 0) : ∃ i, ε = End.tangle i := by
  rcases ε with i | ⟨v, l⟩ | c
  · exact ⟨i, rfl⟩
  · exact absurd h Nat.one_ne_zero
  · exact absurd h Nat.one_ne_zero

/-- The count of an end is at most `1`. -/
theorem End.fixedCount_le (ε : End) : ε.fixedCount ≤ 1 := by
  rcases ε with i | ⟨v, l⟩ | c
  · exact Nat.zero_le 1
  · exact le_rfl
  · exact le_rfl

namespace Diagram

variable {σ : Type}

/-- An edge is atomic when it runs between two tangle ends and carries at most one mark, or
runs between a tangle end and a vertex or a cap and carries no mark. -/
def IsAtomicEdge (s : Strand) : Prop :=
  (s.1.fixedCount = 0 ∧ s.2.2.fixedCount = 0 ∧ s.2.1.length ≤ 1) ∨
    (s.2.1.length = 0 ∧ s.1.fixedCount + s.2.2.fixedCount = 1)

/-- How far an edge is from being atomic: twice the number of its marks plus the number of its
ends at vertices and caps, less one. -/
def edgeWeight (s : Strand) : ℕ :=
  2 * s.2.1.length + s.1.fixedCount + s.2.2.fixedCount - 1

/-- How far a diagram is from being cut into atomic edges: the weights of its edges, and for
every closed component twice the number of its marks plus two. -/
def cutWeight (d : Diagram σ) : ℕ :=
  (d.strands.map edgeWeight).sum + (d.loops.map fun w => 2 * w.length + 2).sum

/-- A leg of a vertex of a valid diagram and one of its tangle ends are the two ends of one
edge when all edges are atomic: this edge, whichever way it points, is bare. -/
theorem exists_vertexEdge {d : Diagram σ} (hd : d.Valid)
    (hA : ∀ s ∈ d.strands, IsAtomicEdge s) {v : ℕ} (hv : v < d.vertices.length) (l : Leg) :
    ∃ (a : Bool) (i : ℕ), (if a then ((End.leg v l, [], End.tangle i) : Strand)
      else (End.tangle i, [], End.leg v l)) ∈ d.strands := by
  have hsk : End.leg v l ∈ d.skeletonEnds := by
    unfold skeletonEnds
    refine List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨v, List.mem_range.2 hv, ?_⟩))
    fin_cases l <;> simp
  obtain ⟨s, hs, he⟩ := List.mem_flatMap.1 (hd.1.symm.subset hsk)
  have h1 : (End.leg v l).fixedCount = 1 := rfl
  obtain ⟨e, w, f⟩ := s
  rcases hA _ hs with ⟨he1, he2, -⟩ | ⟨hw, hef⟩
  · rcases List.mem_cons.1 he with e' | e'
    · rw [← e', h1] at he1
      exact absurd he1 Nat.one_ne_zero
    · rw [← List.mem_singleton.1 e', h1] at he2
      exact absurd he2 Nat.one_ne_zero
  · have hw' : w = [] := List.length_eq_zero_iff.1 hw
    subst hw'
    change e.fixedCount + f.fixedCount = 1 at hef
    rcases List.mem_cons.1 he with e' | e'
    · subst e'
      obtain ⟨i, rfl⟩ := End.exists_tangle (ε := f) (by omega)
      exact ⟨true, i, hs⟩
    · obtain rfl : End.leg v l = f := List.mem_singleton.1 e'
      obtain ⟨i, rfl⟩ := End.exists_tangle (ε := e) (by omega)
      exact ⟨false, i, hs⟩

/-- A mark of a valid diagram whose edges are atomic and which has no closed components is
alone on an edge between two tangle ends. -/
theorem exists_markEdge {d : Diagram σ} (hA : ∀ s ∈ d.strands, IsAtomicEdge s)
    (hl : d.loops = []) {x : Mark} (hx : x ∈ d.marks) :
    ∃ i j, ((End.tangle i, [x], End.tangle j) : Strand) ∈ d.strands := by
  rcases mem_marks.1 hx with ⟨s, hs, hxs⟩ | ⟨w, hw, -⟩
  · obtain ⟨e, w, f⟩ := s
    change x ∈ w at hxs
    rcases hA _ hs with ⟨he, hf, hlen⟩ | ⟨hlen, -⟩
    · obtain ⟨i, rfl⟩ := End.exists_tangle (ε := e) he
      obtain ⟨j, rfl⟩ := End.exists_tangle (ε := f) hf
      match w, hxs, hlen with
      | [y], hxs, _ =>
        obtain rfl := List.mem_singleton.1 hxs
        exact ⟨i, j, hs⟩
    · change w.length = 0 at hlen
      rw [List.length_eq_zero_iff.1 hlen] at hxs
      exact absurd hxs List.not_mem_nil
  · rw [hl] at hw
    exact absurd hw List.not_mem_nil

/-- A valid diagram without vertices, caps, edges and closed components is empty. -/
theorem eq_empty_of_valid {d : Diagram σ} (hd : d.Valid) (hv : d.vertices = []) (hk : d.caps = 0)
    (hc : d.chords = []) (hs : d.strands = []) (hl : d.loops = []) : d = Diagram.empty := by
  have h1 : d.strandEnds.length = d.skeletonEnds.length := hd.1.length_eq
  unfold strandEnds skeletonEnds at h1
  rw [hs, hv, hk] at h1
  simp only [List.flatMap_nil, List.length_nil, List.range_zero, List.map_nil,
    List.append_nil, List.length_map, List.length_range] at h1
  obtain ⟨n, V, K, S, L, C⟩ := d
  simp only [ends, vertices, caps, strands, loops, chords] at h1 hv hk hc hs hl
  rw [hv, hk, hc, hs, hl, ← h1]
  rfl

namespace ClosedUnderGluing

variable {P : Diagram σ → Prop}

/-- A property closed under gluing holds for the valid diagrams whose edges are atomic and
which have no closed components, if it holds for the wen or the diagram has no wens. -/
theorem of_atomic (hP : ClosedUnderGluing P) : ∀ (k : ℕ) (d : Diagram σ), d.strands.length ≤ k →
    d.Valid → d.loops = [] → (∀ s ∈ d.strands, IsAtomicEdge s) →
    (P WFoamB.wen ∨ d.WenFree) → P d := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro d hk hd hl hA hw
  -- what is left after a piece has been split off
  have step : ∀ (g : Diagram σ) (τ : ℕ → ℕ) (R : List Strand) (V₁ : List Bool) (K₁ : ℕ)
      (C₁ : List σ), g.Valid → g.loops = [] → P g → 0 < g.strands.length →
      d.vertices = V₁ ++ g.vertices → d.caps = K₁ + g.caps → d.chords = C₁ ++ g.chords →
      d.strands.Perm (R ++ g.strands.map fun s =>
        (End.map τ (· + V₁.length) (· + K₁) s.1, s.2.1.map (Mark.map (· + C₁.length)),
          End.map τ (· + V₁.length) (· + K₁) s.2.2)) → P d := by
    intro g τ R V₁ K₁ C₁ hg hg0 hPg hpos hV hK hC hp
    obtain ⟨π, hv₁, h₁⟩ := hP.split_off hd hl hg hg0 τ hV hK hC hp
    refine h₁ ?_ hPg
    have hlen : R.length + g.strands.length = d.strands.length := by
      rw [hp.length_eq, List.length_append, List.length_map]
    refine ih R.length (by omega) _ (le_of_eq (List.length_map _)) hv₁ rfl ?_ ?_
    · intro s hs
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
      have hfix : ∀ ε : End, (End.map π id id ε).fixedCount = ε.fixedCount := by
        intro ε
        rcases ε with i | ⟨v, l⟩ | c <;> rfl
      have h := hA t (hp.symm.subset (List.mem_append_left _ ht))
      unfold IsAtomicEdge at h ⊢
      change ((End.map π id id t.1).fixedCount = 0 ∧ (End.map π id id t.2.2).fixedCount = 0 ∧
          t.2.1.length ≤ 1) ∨ (t.2.1.length = 0 ∧
          (End.map π id id t.1).fixedCount + (End.map π id id t.2.2).fixedCount = 1)
      rw [hfix, hfix]
      exact h
    · refine hw.imp_right fun hwf hmem => hwf ?_
      rcases mem_marks.1 hmem with ⟨s, hs, hx⟩ | ⟨w, hw', -⟩
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
        exact mem_marks.2 (Or.inl ⟨t, hp.symm.subset (List.mem_append_left _ ht), hx⟩)
      · exact absurd hw' List.not_mem_nil
  rcases List.eq_nil_or_concat' d.chords with hC | ⟨C₁, s, hC⟩
  swap
  · -- the last crossing
    have hN : C₁.length < d.chords.length := by rw [hC, List.length_append]; simp
    obtain ⟨a, b, h1⟩ := exists_markEdge hA hl (hd.mem_marks hN).1
    obtain ⟨c, e, h2⟩ := exists_markEdge hA hl (hd.mem_marks hN).2
    have hne : ((End.tangle c, [Mark.under C₁.length], End.tangle e) : Strand) ≠
        (End.tangle a, [Mark.over C₁.length], End.tangle b) := fun h => by
      have h' := congrArg (fun t : Strand => t.2.1) h
      cases h'
    have h2' : ((End.tangle c, [Mark.under C₁.length], End.tangle e) : Strand) ∈
        d.strands.erase (End.tangle a, [Mark.over C₁.length], End.tangle b) :=
      (List.mem_erase_of_ne hne).2 h2
    refine step (WFoamB.crossing s) (fun i => [a, c, b, e].getD i 0)
      ((d.strands.erase (End.tangle a, [Mark.over C₁.length], End.tangle b)).erase
        (End.tangle c, [Mark.under C₁.length], End.tangle e)) d.vertices d.caps C₁
      ?_ rfl (hP.crossing s) Nat.zero_lt_two (List.append_nil _).symm rfl hC ?_
    · exact ⟨(by decide : ([End.tangle 0, End.tangle 2, End.tangle 1, End.tangle 3] : List End).Perm
        [End.tangle 0, End.tangle 1, End.tangle 2, End.tangle 3]), List.Perm.refl _⟩
    · refine ((List.perm_cons_erase h1).trans ((List.perm_cons_erase h2').cons _)).trans ?_
      refine (List.perm_append_comm
        (l₁ := [((End.tangle a, [Mark.over C₁.length], End.tangle b) : Strand),
          (End.tangle c, [Mark.under C₁.length], End.tangle e)])).trans (List.Perm.of_eq ?_)
      refine congrArg (_ ++ ·) ?_
      change [((End.tangle a, [Mark.over C₁.length], End.tangle b) : Strand),
          (End.tangle c, [Mark.under C₁.length], End.tangle e)] =
        [(End.tangle a, [Mark.over (0 + C₁.length)], End.tangle b),
          (End.tangle c, [Mark.under (0 + C₁.length)], End.tangle e)]
      rw [Nat.zero_add]
  rcases List.eq_nil_or_concat' d.vertices with hV | ⟨V₁, t, hV⟩
  swap
  · -- the last vertex
    have hN : V₁.length < d.vertices.length := by rw [hV, List.length_append]; simp
    obtain ⟨a, i, h0⟩ := exists_vertexEdge hd hA hN 0
    obtain ⟨b, j, h1⟩ := exists_vertexEdge hd hA hN 1
    obtain ⟨c, k', h2⟩ := exists_vertexEdge hd hA hN 2
    obtain ⟨E, hE⟩ : ∃ E : Bool → Leg → ℕ → Strand, E = fun a l i =>
        if a then (End.leg V₁.length l, [], End.tangle i)
        else (End.tangle i, [], End.leg V₁.length l) := ⟨_, rfl⟩
    have hinj : ∀ (a a' : Bool) (l l' : Leg) (i i' : ℕ), E a l i = E a' l' i' → l = l' := by
      intro a a' l l' i i' h
      rw [hE] at h
      cases a <;> cases a'
      · exact ((leg_inj).1 (congrArg (fun t : Strand => t.2.2) h)).2
      · exact absurd (congrArg (fun t : Strand => t.1) h) fun h' => by cases h'
      · exact absurd (congrArg (fun t : Strand => t.1) h) fun h' => by cases h'
      · exact ((leg_inj).1 (congrArg (fun t : Strand => t.1) h)).2
    have h0' : E a 0 i ∈ d.strands := by rw [hE]; exact h0
    have h1' : E b 1 j ∈ d.strands.erase (E a 0 i) := by
      refine (List.mem_erase_of_ne fun h => ?_).2 (by rw [hE]; exact h1)
      exact absurd (hinj _ _ _ _ _ _ h) (by decide)
    have h2' : E c 2 k' ∈ (d.strands.erase (E a 0 i)).erase (E b 1 j) := by
      refine (List.mem_erase_of_ne fun h => ?_).2
        ((List.mem_erase_of_ne fun h => ?_).2 (by rw [hE]; exact h2))
      · exact absurd (hinj _ _ _ _ _ _ h) (by decide)
      · exact absurd (hinj _ _ _ _ _ _ h) (by decide)
    have hp : d.strands.Perm (((d.strands.erase (E a 0 i)).erase (E b 1 j)).erase (E c 2 k') ++
        [E a 0 i, E b 1 j, E c 2 k']) :=
      ((List.perm_cons_erase h0').trans (((List.perm_cons_erase h1').trans
        ((List.perm_cons_erase h2').cons _)).cons _)).trans
        (List.perm_append_comm (l₁ := [E a 0 i, E b 1 j, E c 2 k']))
    refine step (vertexOf t a b c) (fun n => (if t then [k', j, i] else [i, j, k']).getD n 0)
      (((d.strands.erase (E a 0 i)).erase (E b 1 j)).erase (E c 2 k')) V₁ d.caps [] ?_ rfl
      (hP.vertex t a b c) (by cases t <;> exact Nat.zero_lt_succ _) hV rfl ?_ (hp.trans ?_)
    · have hu : ∀ t a b c, (vertexOf t a b c : Diagram Unit).Valid := by decide
      cases t <;> cases a <;> cases b <;> cases c <;> exact ⟨(hu _ _ _ _).1, (hu _ _ _ _).2⟩
    · rw [hC]
      rfl
    · refine List.Perm.append_left _ ?_
      cases t
      · refine List.Perm.of_eq ?_
        rw [hE]
        cases a <;> cases b <;> cases c <;>
          simp [vertexOf, vertexEdge, End.map, End.tangle, End.leg]
      · refine (List.reverse_perm _).symm.trans (List.Perm.of_eq ?_)
        rw [hE]
        cases a <;> cases b <;> cases c <;>
          simp [vertexOf, vertexEdge, End.map, End.tangle, End.leg]
  rcases Nat.eq_zero_or_pos d.caps with hK | hK
  swap
  · -- the last cap
    obtain ⟨K, hK'⟩ : ∃ K, d.caps = K + 1 := ⟨d.caps - 1, by omega⟩
    have hsk : End.cap K ∈ d.skeletonEnds :=
      List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 (by omega)))
    obtain ⟨⟨e, w, f⟩, hs, he⟩ := List.mem_flatMap.1 (hd.1.symm.subset hsk)
    rcases hA _ hs with ⟨he1, he2, -⟩ | ⟨hw0, hef⟩
    · rcases List.mem_cons.1 he with e' | e'
      · obtain ⟨i, hi⟩ := End.exists_tangle (ε := e) he1
        rw [hi] at e'
        cases e'
      · obtain ⟨i, hi⟩ := End.exists_tangle (ε := f) he2
        have e'' : End.cap K = f := List.mem_singleton.1 e'
        rw [hi] at e''
        cases e''
    have hw' : w = [] := List.length_eq_zero_iff.1 hw0
    subst hw'
    change e.fixedCount + f.fixedCount = 1 at hef
    rcases List.mem_cons.1 he with e' | e'
    · subst e'
      have h1 : (End.cap K).fixedCount = 1 := rfl
      obtain ⟨i, rfl⟩ := End.exists_tangle (ε := f) (by omega)
      refine step Diagram.capOut (fun _ => i) (d.strands.erase (End.cap K, [], End.tangle i))
        d.vertices K [] ⟨?_, List.Perm.refl _⟩ rfl hP.capOut Nat.zero_lt_one
        (List.append_nil _).symm hK' (by rw [hC]; rfl) ?_
      · exact List.Perm.swap _ _ _
      · refine (List.perm_cons_erase hs).trans (List.perm_append_singleton _ _).symm |>.trans
          (List.Perm.of_eq ?_)
        simp [Diagram.capOut, End.map, End.tangle, End.cap]
    · obtain rfl : End.cap K = f := List.mem_singleton.1 e'
      have h1 : (End.cap K).fixedCount = 1 := rfl
      obtain ⟨i, rfl⟩ := End.exists_tangle (ε := e) (by omega)
      refine step WFoamB.cap (fun _ => i) (d.strands.erase (End.tangle i, [], End.cap K))
        d.vertices K [] ⟨List.Perm.refl _, List.Perm.refl _⟩ rfl hP.cap Nat.zero_lt_one
        (List.append_nil _).symm hK' (by rw [hC]; rfl) ?_
      refine (List.perm_cons_erase hs).trans (List.perm_append_singleton _ _).symm |>.trans
        (List.Perm.of_eq ?_)
      simp [WFoamB.cap, End.map, End.tangle, End.cap]
  -- what is left: bare edges and wens
  cases hS : d.strands with
  | nil =>
    rw [eq_empty_of_valid hd hV hK hC hS hl]
    exact hP.empty
  | cons s S =>
    have hs : s ∈ d.strands := by rw [hS]; exact List.mem_cons_self
    obtain ⟨e, w, f⟩ := s
    have htan : ∀ ε : End, ε ∈ d.skeletonEnds → ∃ i, ε = End.tangle i := by
      intro ε hε
      rcases mem_skeletonEnds_cases hε with ⟨i, -, rfl⟩ | ⟨v, hv, -⟩ | ⟨c, hc, -⟩
      · exact ⟨i, rfl⟩
      · rw [hV] at hv
        exact absurd hv (Nat.not_lt_zero _)
      · rw [hK] at hc
        exact absurd hc (Nat.not_lt_zero _)
    obtain ⟨i, rfl⟩ := htan e (hd.ends_mem hs).1
    obtain ⟨j, rfl⟩ := htan f (hd.ends_mem hs).2
    rcases hA _ hs with ⟨-, -, hlen⟩ | ⟨-, h⟩
    swap
    · exact absurd h Nat.zero_ne_one
    match w, hlen, hS, hs with
    | [], _, hS, _ =>
      refine step Diagram.bareStrand (fun n => [i, j].getD n 0) S [] 0 []
        ⟨List.Perm.refl _, List.Perm.refl _⟩ rfl hP.bareStrand Nat.zero_lt_one hV hK hC ?_
      rw [hS]
      exact (List.perm_append_singleton _ _).symm
    | [x], _, hS, hs =>
      have hx : x ∈ d.marks := mem_marks.2 (Or.inl ⟨_, hs, List.mem_cons_self⟩)
      obtain rfl : x = Mark.wen := by
        rcases hd.mark_lt hx with h | ⟨c, hc, -⟩
        · exact h
        · rw [hC] at hc
          exact absurd hc (Nat.not_lt_zero _)
      refine step WFoamB.wen (fun n => [i, j].getD n 0) S [] 0 []
        ⟨List.Perm.refl _, List.Perm.refl _⟩ rfl (hw.resolve_right fun h => h hx) Nat.zero_lt_one
        hV hK hC ?_
      rw [hS]
      exact (List.perm_append_singleton _ _).symm

/-- **Every valid diagram is glued from the generators.** A property closed under gluing holds
for every valid diagram without wens, and for every valid diagram if it holds for the wen. -/
theorem of_valid (hP : ClosedUnderGluing P) {d : Diagram σ} (hd : d.Valid)
    (hw : P WFoamB.wen ∨ d.WenFree) : P d := by
  suffices ∀ k, ∀ d : Diagram σ, cutWeight d ≤ k → d.Valid → (P WFoamB.wen ∨ d.WenFree) → P d
    from this _ d le_rfl hd hw
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro d hk hd hw
  cases hL : d.loops with
  | cons w L =>
    refine hP.split_loop hd (List.Perm.of_eq hL)
      (ih _ ?_ _ le_rfl (valid_split_loop hd (List.Perm.of_eq hL)) ?_)
    · refine lt_of_lt_of_le ?_ hk
      unfold cutWeight
      rw [hL]
      simp only [strands_mk, loops_mk, List.map_cons, List.sum_cons, edgeWeight, End.fixedCount]
      omega
    · refine hw.imp_right fun hwf hmem => hwf ?_
      rcases mem_marks.1 hmem with ⟨s, hs, hx⟩ | ⟨u, hu, hx⟩
      · rcases List.mem_cons.1 hs with rfl | hs
        · exact mem_marks.2 (Or.inr ⟨w, by rw [hL]; exact List.mem_cons_self, hx⟩)
        · exact mem_marks.2 (Or.inl ⟨s, hs, hx⟩)
      · exact mem_marks.2 (Or.inr ⟨u, by rw [hL]; exact List.mem_cons_of_mem _ hu, hx⟩)
  | nil =>
    by_cases hA : ∀ s ∈ d.strands, IsAtomicEdge s
    · exact hP.of_atomic _ d le_rfl hd hL hA hw
    push Not at hA
    obtain ⟨⟨e, w, f⟩, hs, hna⟩ := hA
    have cut : ∀ u v, w = u ++ v → edgeWeight (e, u, End.tangle d.ends) +
        edgeWeight (End.tangle (d.ends + 1), v, f) < edgeWeight (e, w, f) → P d := by
      intro u v huv hlt
      subst huv
      have hp := List.perm_cons_erase hs
      refine hP.split_strand hd hp (ih _ ?_ _ le_rfl (valid_split_strand hd hp) ?_)
      · refine lt_of_lt_of_le ?_ hk
        unfold cutWeight
        rw [(hp.map edgeWeight).sum_eq]
        simp only [strands_mk, loops_mk, List.map_cons, List.sum_cons]
        omega
      · refine hw.imp_right fun hwf hmem => hwf ?_
        rcases mem_marks.1 hmem with ⟨s, hs', hx⟩ | ⟨u', hu, hx⟩
        · rcases List.mem_cons.1 hs' with rfl | hs'
          · exact mem_marks.2 (Or.inl ⟨_, hs, List.mem_append_left _ hx⟩)
          · rcases List.mem_cons.1 hs' with rfl | hs'
            · exact mem_marks.2 (Or.inl ⟨_, hs, List.mem_append_right _ hx⟩)
            · exact mem_marks.2 (Or.inl ⟨s, List.mem_of_mem_erase hs', hx⟩)
        · exact mem_marks.2 (Or.inr ⟨u', hu, hx⟩)
    have hT : ∀ n, (End.tangle n).fixedCount = 0 := fun _ => rfl
    have hne := End.fixedCount_le e
    have hnf := End.fixedCount_le f
    unfold IsAtomicEdge at hna
    unfold edgeWeight at cut
    simp only [hT] at cut hna
    rcases Nat.eq_zero_or_pos e.fixedCount with he | he
    · rcases Nat.eq_zero_or_pos f.fixedCount with hf | hf
      · match w, hna, cut with
        | [], hna, _ => simp [he, hf] at hna
        | [_], hna, _ => simp [he, hf] at hna
        | x :: y :: r, _, cut =>
          refine cut [x] (y :: r) rfl ?_
          simp only [List.length_cons, List.length_nil]
          omega
      · refine cut w [] (List.append_nil w).symm ?_
        have : w.length ≠ 0 := fun h => hna (Or.inr ⟨h, by omega⟩)
        simp only [List.length_nil]
        omega
    · refine cut [] w (List.nil_append w).symm ?_
      have : w.length ≠ 0 ∨ f.fixedCount ≠ 0 := by
        by_contra h
        push Not at h
        exact hna (Or.inr ⟨h.1, by omega⟩)
      simp only [List.length_nil]
      omega

end ClosedUnderGluing

end Diagram

end WFoamB
