import Canon.Lemmas.WFoam.WireOnPart
import Canon.Lemmas.WFoam.ArrowWenFree
import Canon.Lemmas.WFoam.Symbol.GlueLoop

/-!
# Properties of diagrams that are kept by the circuit algebra operations

A property of diagrams on foam skeleta is closed under gluing
(`WFoamB.Diagram.ClosedUnderGluing`) when it does not depend on the order of the edges, holds
for the empty diagram, the crossings, the vertices and the caps in both directions, and is kept
by disjoint union and by the action of wiring diagrams. Such a property is kept by a renumbering
of the tangle ends, by the joining of two edges and by the closing of one edge. An edge or a
closed component of a valid diagram can be cut at any place
(`WFoamB.Diagram.ClosedUnderGluing.split_strand`,
`WFoamB.Diagram.ClosedUnderGluing.split_loop`), and a piece of a diagram that shares no edge
and no chord with the rest can be split off
(`WFoamB.Diagram.ClosedUnderGluing.split_off`).
-/

namespace WFoamB

namespace Diagram

variable {σ : Type}

/-- The bare edge between two tangle ends. -/
def bareStrand : Diagram σ :=
  Diagram.mk 2 [] 0 [(End.tangle 0, [], End.tangle 1)] [] []

/-- The cap with its edge directed away from it. -/
def capOut : Diagram σ :=
  Diagram.mk 1 [] 1 [(End.cap 0, [], End.tangle 0)] [] []

/-- A property of diagrams is closed under gluing when it does not depend on the order of the
edges and the starting points of the closed components, holds for the empty diagram, the
crossings, the vertices and the caps in both directions, and is kept by disjoint union and by
the action of wiring diagrams on valid diagrams. -/
structure ClosedUnderGluing (P : Diagram σ → Prop) : Prop where
  /-- The property does not depend on the order of the edges. -/
  same : ∀ d d' : Diagram σ, d.Valid → d'.Valid → Same d d' → P d → P d'
  /-- The property is kept by disjoint union. -/
  juxt : ∀ a b : Diagram σ, a.Valid → b.Valid → P a → P b → P (juxt a b)
  /-- The property is kept by the action of wiring diagrams. -/
  rewire : ∀ (ins : List (List Bool)) (out : List Bool) (D : WiringDiagram ins out)
    (d : Diagram σ), d.Valid → d.boundary = ins.flatten → P d → P (rewire D d)
  /-- The property holds for the empty diagram. -/
  empty : P empty
  /-- The property holds for the crossings. -/
  crossing : ∀ s : σ, P (crossing s)
  /-- The property holds for the vertices. -/
  vertex : ∀ t a b c : Bool, P (vertexOf t a b c)
  /-- The property holds for the cap. -/
  cap : P cap
  /-- The property holds for the cap with its edge directed away from it. -/
  capOut : P capOut

/-- The tangle ends of a skeleton with two more tangle ends. -/
theorem skelEnds_add_two_perm (n v c : ℕ) :
    (skelEnds (n + 2) v c).Perm (End.tangle n :: End.tangle (n + 1) :: skelEnds n v c) := by
  unfold skelEnds
  rw [List.range_succ, List.range_succ, List.map_append, List.map_append, List.map_singleton,
    List.map_singleton]
  simp only [List.append_assoc, List.singleton_append]
  refine List.perm_middle.trans (List.Perm.cons _ ?_)
  exact List.perm_middle

/-- Cutting an edge in two at two new tangle ends keeps a diagram valid. -/
theorem valid_split_strand {d : Diagram σ} (hd : d.Valid) {e f : End} {u v : List Mark}
    {A : List Strand} (hp : d.strands.Perm ((e, u ++ v, f) :: A)) :
    (mk (d.ends + 2) d.vertices d.caps
      ((e, u, End.tangle d.ends) :: (End.tangle (d.ends + 1), v, f) :: A) d.loops
      d.chords).Valid := by
  refine ⟨?_, ?_⟩
  · have h1 : (endsOf ((e, u ++ v, f) :: A)).Perm
        (skelEnds d.ends d.vertices.length d.caps) := (endsOf_perm hp).symm.trans hd.1
    change (endsOf ((e, u, End.tangle d.ends) :: (End.tangle (d.ends + 1), v, f) :: A)).Perm
      (skelEnds (d.ends + 2) d.vertices.length d.caps)
    refine List.Perm.trans ?_ (((h1.cons _).cons _).trans (skelEnds_add_two_perm _ _ _).symm)
    rw [endsOf_cons, endsOf_cons, endsOf_cons]
    exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
  · change HasChords (mk (d.ends + 2) d.vertices d.caps
      ((e, u, End.tangle d.ends) :: (End.tangle (d.ends + 1), v, f) :: A) d.loops d.chords)
    refine (hasChords_congr (d := d) (d' := (mk (d.ends + 2) d.vertices d.caps
      ((e, u, End.tangle d.ends) :: (End.tangle (d.ends + 1), v, f) :: A) d.loops d.chords))
      ?_ rfl).2 hd.2
    have h2 : d.marks.Perm (marksOf ((e, u ++ v, f) :: A) d.loops) :=
      marksOf_perm hp d.loops
    refine List.Perm.trans ?_ h2.symm
    change (marksOf ((e, u, End.tangle d.ends) :: (End.tangle (d.ends + 1), v, f) :: A)
      d.loops).Perm _
    rw [marksOf_cons, marksOf_cons, marksOf_cons, List.append_assoc]

/-- Cutting a closed component at two new tangle ends keeps a diagram valid. -/
theorem valid_split_loop {d : Diagram σ} (hd : d.Valid) {w : List Mark} {L : List (List Mark)}
    (hp : d.loops.Perm (w :: L)) :
    (mk (d.ends + 2) d.vertices d.caps
      ((End.tangle (d.ends + 1), w, End.tangle d.ends) :: d.strands) L d.chords).Valid := by
  refine ⟨?_, ?_⟩
  · change (endsOf ((End.tangle (d.ends + 1), w, End.tangle d.ends) :: d.strands)).Perm
      (skelEnds (d.ends + 2) d.vertices.length d.caps)
    rw [endsOf_cons]
    exact (List.Perm.swap _ _ _).trans
      (((hd.1.cons _).cons _).trans (skelEnds_add_two_perm _ _ _).symm)
  · change HasChords (mk (d.ends + 2) d.vertices d.caps
      ((End.tangle (d.ends + 1), w, End.tangle d.ends) :: d.strands) L d.chords)
    refine (hasChords_congr (d := d) (d' := (mk (d.ends + 2) d.vertices d.caps
      ((End.tangle (d.ends + 1), w, End.tangle d.ends) :: d.strands) L d.chords)) ?_ rfl).2 hd.2
    change (marksOf ((End.tangle (d.ends + 1), w, End.tangle d.ends) :: d.strands) L).Perm _
    rw [marksOf_cons, marks_eq]
    unfold marksOf
    have h1 : (d.strands.map (fun s : Strand => s.2.1) ++ d.loops).Perm
        (w :: (d.strands.map (fun s : Strand => s.2.1) ++ L)) :=
      (hp.append_left _).trans List.perm_middle
    refine List.Perm.trans ?_ h1.flatten.symm
    rw [List.flatten_cons]

/-- A renumbering of the tangle ends by a permutation keeps the ends of a skeleton, up to their
order. -/
theorem skeletonEnds_map_tangle_perm (d : Diagram σ) {π π' : ℕ → ℕ}
    (h1 : ∀ k < d.ends, π k < d.ends) (h2 : ∀ k < d.ends, π' k < d.ends)
    (h3 : ∀ k < d.ends, π' (π k) = k) (h4 : ∀ k < d.ends, π (π' k) = k) :
    (d.skeletonEnds.map (End.map π id id)).Perm d.skeletonEnds := by
  have hp : ((List.range d.ends).map π).Perm (List.range d.ends) := by
    refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).2 fun k => ?_
    · exact List.Nodup.map_on (fun a ha b hb e => by
        rw [← h3 a (List.mem_range.1 ha), e, h3 b (List.mem_range.1 hb)]) List.nodup_range
    · rw [List.mem_map, List.mem_range]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact h1 a (List.mem_range.1 ha)
      · exact fun hk => ⟨π' k, List.mem_range.2 (h2 k hk), h4 k hk⟩
  unfold skeletonEnds
  rw [List.map_append, List.map_append, List.map_map, List.map_flatMap, List.map_map]
  have e : End.map π id id ∘ End.tangle = End.tangle ∘ π := rfl
  rw [e, ← List.map_map]
  exact ((hp.map _).append_right _).append_right _

namespace ClosedUnderGluing

variable {P : Diagram σ → Prop}

/-- A property closed under gluing holds for the bare edge. -/
theorem bareStrand (hP : ClosedUnderGluing P) : P Diagram.bareStrand := by
  have h := hP.rewire [] [false, true] (WiringDiagram.ofList [1, 0] 0 (by decide))
    Diagram.empty valid_empty rfl hP.empty
  exact h

/-- A property closed under gluing is kept by a renumbering of the tangle ends. -/
theorem mapEnds (hP : ClosedUnderGluing P) {d : Diagram σ} (hd : d.Valid) (h : P d)
    {π π' : ℕ → ℕ} (h1 : ∀ k < d.ends, π k < d.ends) (h2 : ∀ k < d.ends, π' k < d.ends)
    (h3 : ∀ k < d.ends, π' (π k) = k) (h4 : ∀ k < d.ends, π (π' k) = k) :
    (d.mapEnds (End.map π id id)).Valid ∧ P (d.mapEnds (End.map π id id)) := by
  have hlen : ((List.range d.ends).map fun j => d.boundary.getD (π' j) false).length =
      d.ends := by
    rw [List.length_map, List.length_range]
  have hfl : [d.boundary].flatten = d.boundary := by
    rw [List.flatten_cons, List.flatten_nil, List.append_nil]
  have hR : IsRenumbering [d.boundary]
      ((List.range d.ends).map fun j => d.boundary.getD (π' j) false) π π' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hfl, hlen, length_boundary]
    · rw [hlen]
      exact h1
    · rw [hlen]
      exact h2
    · rw [hlen]
      exact h3
    · rw [hlen]
      exact h4
    · rw [hlen, hfl]
      intro k hk
      have hk' : π k < ((List.range d.ends).map fun j => d.boundary.getD (π' j) false).length := by
        rw [hlen]
        exact h1 k hk
      rw [List.getD_eq_getElem _ _ hk', List.getElem_map, List.getElem_range, h3 k hk]
  have hsp := strandPerm_rewire_passWiring hR hd hfl.symm
  have hv := hd.rewire (passWiring _ _ π π' hR)
  exact ⟨hsp.symm.valid hv, hP.same _ _ hv (hsp.symm.valid hv) hsp.symm.same
    (hP.rewire _ _ _ d hd hfl.symm h)⟩

/-- The wiring diagram that glues the last two tangle ends exists when an edge stops at the
last end but one and an edge starts at the last end. -/
theorem exists_glueLast {d : Diagram σ} (hd : d.Valid) {n : ℕ} (hn : d.ends = n + 2)
    (hU : End.tangle n ∈ d.stops) (hV : End.tangle (n + 1) ∈ d.starts) :
    ∃ out : List Bool, out.length = n ∧ IsGlueLast [d.boundary] out := by
  obtain ⟨out, hlen, hout⟩ : ∃ out : List Bool, out.length = n ∧
      ∀ k < n, out.getD k false = d.boundary.getD k false := by
    refine ⟨(List.range n).map fun k => d.boundary.getD k false, ?_, fun k hk => ?_⟩
    · rw [List.length_map, List.length_range]
    · have hk' : k < ((List.range n).map fun k => d.boundary.getD k false).length := by
        rw [List.length_map, List.length_range]
        exact hk
      rw [List.getD_eq_getElem _ _ hk', List.getElem_map, List.getElem_range]
  subst hlen
  have hfl : [d.boundary].flatten = d.boundary := by
    rw [List.flatten_cons, List.flatten_nil, List.append_nil]
  refine ⟨out, rfl, ?_, ?_, ?_, ?_⟩
  · rw [hfl, length_boundary, hn]
  · rw [hfl]
    exact hout
  · rw [hfl, getD_boundary (by omega)]
    exact isOut_iff.2 hU
  · rw [hfl, getD_boundary (by omega)]
    have h2 := (HasSkeleton.mem_starts_iff (d := d) hd.1 (by omega)).1 hV
    cases ho : d.isOut (End.tangle (out.length + 1))
    · rfl
    · exact absurd (isOut_iff.1 ho) h2

/-- **An edge can be cut.** A property closed under gluing holds for a valid diagram when it
holds for the diagram with one edge cut at any place, the new tangle ends numbered last. -/
theorem split_strand (hP : ClosedUnderGluing P) {d : Diagram σ} (hd : d.Valid) {e f : End}
    {u v : List Mark} {A : List Strand} (hp : d.strands.Perm ((e, u ++ v, f) :: A))
    (h : P (Diagram.mk (d.ends + 2) d.vertices d.caps
      ((e, u, End.tangle d.ends) :: (End.tangle (d.ends + 1), v, f) :: A) d.loops d.chords)) :
    P d := by
  have hd₀ := valid_split_strand hd hp
  obtain ⟨out, hlen, hG⟩ := exists_glueLast (n := d.ends) hd₀ rfl
    (List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩)
    (List.mem_map.2 ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
  have hsp := strandPerm_rewire_glueLastWiring hG hd₀ List.flatten_singleton.symm (List.Perm.refl _)
    (by rw [hlen]) (by rw [hlen])
  have h' := hP.rewire _ _ (glueLastWiring _ _ hG) _ hd₀ List.flatten_singleton.symm h
  refine hP.same _ d (hd₀.rewire _) hd ?_ h'
  refine StrandPerm.same (hsp.symm.trans ⟨hlen.symm, rfl, rfl, rfl, rfl, ?_⟩)
  exact hp

/-- **A closed component can be cut.** A property closed under gluing holds for a valid
diagram when it holds for the diagram with one closed component cut open. -/
theorem split_loop (hP : ClosedUnderGluing P) {d : Diagram σ} (hd : d.Valid) {w : List Mark}
    {L : List (List Mark)} (hp : d.loops.Perm (w :: L))
    (h : P (Diagram.mk (d.ends + 2) d.vertices d.caps
      ((End.tangle (d.ends + 1), w, End.tangle d.ends) :: d.strands) L d.chords)) :
    P d := by
  have hd₀ := valid_split_loop hd hp
  obtain ⟨out, hlen, hG⟩ := exists_glueLast (n := d.ends) hd₀ rfl
    (List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩) (List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩)
  have hsp := strandPerm_rewire_glueLastWiring_self hG hd₀ List.flatten_singleton.symm
    (List.Perm.refl _)
    (by rw [hlen]) (by rw [hlen])
  have h' := hP.rewire _ _ (glueLastWiring _ _ hG) _ hd₀ List.flatten_singleton.symm h
  refine hP.same _ d (hd₀.rewire _) hd ?_ h'
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hsp.symm
  refine ⟨hlen.symm.trans e1, e2, e3, e4, e6, ?_⟩
  rw [← e5]
  exact (hp.flatMap_right _).map _

/-- **A separate piece can be split off.** If the edges of a valid diagram `d` without closed
components are those of a list `R` and those of the diagram `g`, whose vertices, caps and
chords are the last ones of `d` and whose tangle end `i` is the end `τ i` of `d`, then the
rest is a valid diagram, and a property closed under gluing holds for `d` when it holds for
the rest and for `g`. -/
theorem split_off (hP : ClosedUnderGluing P) {d g : Diagram σ} (hd : d.Valid)
    (hd0 : d.loops = []) (hg : g.Valid) (hg0 : g.loops = []) (τ : ℕ → ℕ) {R : List Strand}
    {V₁ : List Bool} {K₁ : ℕ} {C₁ : List σ} (hV : d.vertices = V₁ ++ g.vertices)
    (hK : d.caps = K₁ + g.caps) (hC : d.chords = C₁ ++ g.chords)
    (hp : d.strands.Perm (R ++ g.strands.map fun s =>
      (End.map τ (· + V₁.length) (· + K₁) s.1, s.2.1.map (Mark.map (· + C₁.length)),
        End.map τ (· + V₁.length) (· + K₁) s.2.2))) :
    ∃ π : ℕ → ℕ, (Diagram.mk (d.ends - g.ends) V₁ K₁ (R.map (relS (End.map π id id))) []
        C₁ : Diagram σ).Valid ∧
      (P (Diagram.mk (d.ends - g.ends) V₁ K₁ (R.map (relS (End.map π id id))) [] C₁) →
        P g → P d) := by
  have hsk : d.HasSkeleton := hd.1
  have hnd := (endsOf_perm hp).nodup_iff.1 hsk.nodup_strandEnds
  have hC' : endsOf (g.strands.map fun s =>
      (End.map τ (· + V₁.length) (· + K₁) s.1, s.2.1.map (Mark.map (· + C₁.length)),
        End.map τ (· + V₁.length) (· + K₁) s.2.2)) =
      (endsOf g.strands).map (End.map τ (· + V₁.length) (· + K₁)) :=
    endsOf_map (End.map τ (· + V₁.length) (· + K₁)) _ g.strands
  unfold endsOf at hnd
  rw [List.flatMap_append] at hnd
  change (endsOf R ++ endsOf _).Nodup at hnd
  rw [hC', List.nodup_append] at hnd
  obtain ⟨-, hndC, hdisj⟩ := hnd
  have hgmem : ∀ i < g.ends, End.tangle i ∈ endsOf g.strands := fun i hi =>
    hg.1.symm.subset (mem_skeletonEnds_tangle hi)
  have hτinj : ∀ i < g.ends, ∀ j < g.ends, τ i = τ j → i = j := fun i hi j hj e =>
    Sum.inl.inj (List.inj_on_of_nodup_map hndC (hgmem i hi) (hgmem j hj) (congrArg End.tangle e))
  have hτlt : ∀ i < g.ends, τ i < d.ends := by
    intro i hi
    obtain ⟨s, hs, hse⟩ := List.mem_flatMap.1 (hgmem i hi)
    refine hsk.lt_ends_of_mem (hp.symm.subset
      (List.mem_append_right _ (List.mem_map_of_mem hs))) ?_
    rcases List.mem_cons.1 hse with e | e
    · exact Or.inl (congrArg (End.map τ (· + V₁.length) (· + K₁)) e.symm)
    · exact Or.inr (congrArg (End.map τ (· + V₁.length) (· + K₁))
        (List.mem_singleton.1 e).symm)
  -- the order of the tangle ends in which those of `g` come last
  obtain ⟨T, hT⟩ : ∃ T, T = (List.range g.ends).map τ := ⟨_, rfl⟩
  have hTlen : T.length = g.ends := by rw [hT, List.length_map, List.length_range]
  have hTnd : T.Nodup := by
    rw [hT]
    exact List.Nodup.map_on (fun i hi j hj e =>
      hτinj i (List.mem_range.1 hi) j (List.mem_range.1 hj) e) List.nodup_range
  obtain ⟨O, hO⟩ : ∃ O, O = (List.range d.ends).filter fun k => decide (k ∉ T) := ⟨_, rfl⟩
  have hmemO : ∀ k, k ∈ O ↔ k < d.ends ∧ k ∉ T := by
    intro k
    rw [hO]
    simp [List.mem_filter]
  have hLnd : (O ++ T).Nodup := by
    rw [List.nodup_append]
    refine ⟨by rw [hO]; exact List.nodup_range.filter _, hTnd, fun a ha b hb e => ?_⟩
    exact ((hmemO a).1 ha).2 (e ▸ hb)
  have hmemL : ∀ k, k ∈ O ++ T ↔ k < d.ends := by
    intro k
    rw [List.mem_append, hmemO]
    constructor
    · rintro (h | h)
      · exact h.1
      · rw [hT] at h
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
        exact hτlt i (List.mem_range.1 hi)
    · intro h
      by_cases hk : k ∈ T
      · exact Or.inr hk
      · exact Or.inl ⟨h, hk⟩
  have hLlen : (O ++ T).length = d.ends := by
    have h := ((List.perm_ext_iff_of_nodup hLnd List.nodup_range).2 fun k =>
      (hmemL k).trans List.mem_range.symm).length_eq
    rwa [List.length_range] at h
  have hOlen : O.length + g.ends = d.ends := by
    rw [← hLlen, List.length_append, hTlen]
  obtain ⟨π, hπdef⟩ : ∃ π : ℕ → ℕ, π = fun k => (O ++ T).idxOf k := ⟨_, rfl⟩
  obtain ⟨π', hπ'def⟩ : ∃ π' : ℕ → ℕ, π' = fun k => (O ++ T).getD k 0 := ⟨_, rfl⟩
  have h1 : ∀ k < d.ends, π k < d.ends := fun k hk => by
    rw [hπdef, ← hLlen]
    exact List.idxOf_lt_length_iff.2 ((hmemL k).2 hk)
  have h2 : ∀ k < d.ends, π' k < d.ends := fun k hk => by
    rw [hπ'def]
    change (O ++ T).getD k 0 < d.ends
    rw [List.getD_eq_getElem _ _ (hLlen ▸ hk)]
    exact (hmemL _).1 (List.getElem_mem _)
  have h3 : ∀ k < d.ends, π' (π k) = k := fun k hk => by
    rw [hπdef, hπ'def]
    change (O ++ T).getD ((O ++ T).idxOf k) 0 = k
    rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 ((hmemL k).2 hk)),
      List.getElem_idxOf]
  have h4 : ∀ k < d.ends, π (π' k) = k := fun k hk => by
    rw [hπdef, hπ'def]
    change (O ++ T).idxOf ((O ++ T).getD k 0) = k
    rw [List.getD_eq_getElem _ _ (hLlen ▸ hk)]
    exact hLnd.idxOf_getElem k _
  have hπτ : ∀ i < g.ends, π (τ i) = i + (d.ends - g.ends) := by
    intro i hi
    have e : τ i = π' (i + O.length) := by
      rw [hπ'def]
      change τ i = (O ++ T).getD (i + O.length) 0
      rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel, hT,
        List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    rw [e, h4 _ (by omega)]
    omega
  refine ⟨π, ?_⟩
  obtain ⟨d₁, hd₁⟩ : ∃ d₁ : Diagram σ, d₁ = Diagram.mk (d.ends - g.ends) V₁ K₁
    (R.map (relS (End.map π id id))) [] C₁ := ⟨_, rfl⟩
  rw [← hd₁]
  have hperm : StrandPerm (d.mapEnds (End.map π id id)) (Diagram.juxt d₁ g) := by
    rw [hd₁]
    refine ⟨?_, hV.symm, hK.symm, hC.symm, ?_, ?_⟩
    · change d.ends - g.ends + g.ends = d.ends
      omega
    · change [] ++ g.loops.map _ = d.loops
      rw [hg0, hd0]
      rfl
    · change (R.map (relS (End.map π id id)) ++ g.strands.map _).Perm
        (d.strands.map (relS (End.map π id id)))
      refine (List.Perm.trans ?_ (hp.map _).symm)
      rw [List.map_append, List.map_map]
      refine List.Perm.of_eq (congrArg (_ ++ ·) (List.map_congr_left fun s hs => ?_))
      have key : ∀ ε : End, ε ∈ endsOf g.strands →
          End.map (· + (d.ends - g.ends)) (· + V₁.length) (· + K₁) ε =
            End.map π id id (End.map τ (· + V₁.length) (· + K₁) ε) := by
        intro ε hε
        rcases mem_skeletonEnds_cases (hg.1.subset hε) with ⟨k, hk, rfl⟩ | ⟨v, -, l, rfl⟩ |
          ⟨c, -, rfl⟩
        · exact congrArg End.tangle (hπτ k hk).symm
        · rfl
        · rfl
      have k1 := key s.1 (List.mem_flatMap.2 ⟨s, hs, List.mem_cons_self⟩)
      have k2 := key s.2.2 (List.mem_flatMap.2 ⟨s, hs, List.mem_cons_of_mem _ List.mem_cons_self⟩)
      change (End.map (· + (d.ends - g.ends)) (· + V₁.length) (· + K₁) s.1,
        s.2.1.map (Mark.map (· + C₁.length)),
        End.map (· + (d.ends - g.ends)) (· + V₁.length) (· + K₁) s.2.2) = _
      rw [k1, k2]
      rfl
  have hinj : ∀ ε ∈ d.skeletonEnds,
      End.map π' id id (End.map π id id ε) = ε := by
    intro ε hε
    rcases mem_skeletonEnds_cases hε with ⟨k, hk, rfl⟩ | ⟨v, -, l, rfl⟩ | ⟨c, -, rfl⟩
    · exact congrArg End.tangle (h3 k hk)
    · rfl
    · rfl
  have hback : (d.mapEnds (End.map π id id)).mapEnds (End.map π' id id) = d := by
    obtain ⟨n, V, K, S, Lp, Ch⟩ := d
    unfold Diagram.mapEnds setStrands
    simp only [strands_mk, List.map_map]
    refine congrArg (fun S' => (Diagram.mk n V K S' Lp Ch : Diagram σ)) ?_
    conv_rhs => rw [← List.map_id S]
    refine List.map_congr_left fun s hs => ?_
    have e1 := hinj s.1 (hd.ends_mem hs).1
    have e2 := hinj s.2.2 (hd.ends_mem hs).2
    change (End.map π' id id (End.map π id id s.1), s.2.1,
      End.map π' id id (End.map π id id s.2.2)) = s
    rw [e1, e2]
  have hv : (d.mapEnds (End.map π id id)).Valid := by
    have hR : ∀ k, k < (d.mapEnds (End.map π id id)).ends ↔ k < d.ends := fun _ => Iff.rfl
    refine (hd.mapEnds ?_)
    exact skeletonEnds_map_tangle_perm d h1 h2 h3 h4
  have hJ : (Diagram.juxt d₁ g).Valid := hperm.valid hv
  have hd₁v : d₁.Valid := (valid_juxt_iff_left d₁ hg).1 hJ
  refine ⟨hd₁v, fun hP₁ hPg => ?_⟩
  have hm := hP.same _ _ hJ hv hperm.symm.same (hP.juxt _ _ hd₁v hg hP₁ hPg)
  have h5 := hP.mapEnds (π := π') (π' := π) hv hm (fun k hk => h2 k hk) (fun k hk => h1 k hk)
    (fun k hk => h4 k hk) (fun k hk => h3 k hk)
  rw [hback] at h5
  exact h5.2

end ClosedUnderGluing

end Diagram

end WFoamB
