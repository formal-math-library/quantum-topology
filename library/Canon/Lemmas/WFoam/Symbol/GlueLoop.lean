import Canon.Lemmas.WFoam.WireGlue

/-!
# Gluing the two ends of one edge closes it

The wiring diagram that glues the last two tangle ends
(`WFoamB.Diagram.glueLastWiring`) joins two different edges in
`WFoamB.Diagram.strandPerm_rewire_glueLastWiring`. This file treats the other case: when one
edge runs from the last tangle end to the last but one, the wiring diagram turns this edge
into a closed component with the same word
(`WFoamB.Diagram.strandPerm_rewire_glueLastWiring_self`).
-/

namespace WFoamB

namespace Diagram

variable {σ : Type} {ins : List (List Bool)} {out : List Bool}

/-- Gluing two tangle ends at which one and the same edge `x` stops and starts, in a diagram
with its skeleton whose other edges are those of the list `L`: the edge becomes a closed
component and the other edges have their ends renamed by `glueEnd`. -/
theorem strandPerm_contract_of_self {d : Diagram σ} (hd : d.HasSkeleton) {i j a b : ℕ}
    {x : Strand} {L : List Strand} (hi : i < d.ends) (hj : j < d.ends) (hij : i ≠ j)
    (hab : (a = i ∧ b = j) ∨ (a = j ∧ b = i)) (hp : d.strands.Perm (x :: L))
    (hxa : x.2.2 = End.tangle a) (hxb : x.1 = End.tangle b) :
    StrandPerm (mk (d.ends - 2) d.vertices d.caps (L.map (relS (glueEnd i j)))
      (x.2.1 :: d.loops) d.chords) (contract i j d) := by
  have hx : x ∈ d.strands := hp.symm.subset List.mem_cons_self
  have ha : a < d.ends := hd.lt_ends_of_mem hx (Or.inr hxa)
  have hb : b < d.ends := hd.lt_ends_of_mem hx (Or.inl hxb)
  have h1 : End.tangle a ∈ d.stops := List.mem_map.2 ⟨x, hx, hxa⟩
  have h2 : End.tangle b ∈ d.starts := List.mem_map.2 ⟨x, hx, hxb⟩
  have h3 : End.tangle a ∉ d.starts := fun h => (hd.mem_starts_iff ha).1 h h1
  have h4 : End.tangle b ∉ d.stops := (hd.mem_starts_iff hb).1 h2
  have hoa : d.isOut (End.tangle a) = true := isOut_iff.2 h1
  have hob : ¬d.isOut (End.tangle b) = true := fun h => h4 (isOut_iff.1 h)
  have hout : d.isOut (End.tangle i) ≠ d.isOut (End.tangle j) := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun h => hob (h ▸ hoa)
    · exact fun h => hob (h.symm ▸ hoa)
  have hx' : d.strandInto (End.tangle a) = some x := hxa ▸ strandInto_eq_of_mem hd hx
  have hy' : d.strandFrom (End.tangle b) = some x := hxb ▸ strandFrom_eq_of_mem hd hx
  rw [contract_eq_ite hd hi hj hij hout hab hx' hy' h3 h4, if_pos rfl]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  have h5 : (d.strands.erase x).Perm L := by
    have h6 := hp.erase x
    rwa [List.erase_cons_head] at h6
  exact h5.map _

/-- Among edges with pairwise different ends, the two ends of the first edge are different
from each other and from the ends of the other edges. -/
theorem nodup_endsOf_cons {U : Strand} {A : List Strand} (h : (endsOf (U :: A)).Nodup) :
    (endsOf A).Nodup ∧
      ∀ s ∈ A, s.1 ≠ U.2.2 ∧ s.1 ≠ U.1 ∧ s.2.2 ≠ U.2.2 ∧ s.2.2 ≠ U.1 := by
  rw [endsOf_cons] at h
  simp only [List.nodup_cons, List.mem_cons, not_or] at h
  obtain ⟨⟨-, h2⟩, h3, h4⟩ := h
  have hmem : ∀ s ∈ A, s.1 ∈ endsOf A ∧ s.2.2 ∈ endsOf A :=
    fun s hs => ⟨List.mem_flatMap.2 ⟨s, hs, List.mem_cons_self⟩,
      List.mem_flatMap.2 ⟨s, hs, List.mem_cons_of_mem _ List.mem_cons_self⟩⟩
  refine ⟨h4, fun s hs => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact fun e => h3 (e ▸ (hmem s hs).1)
  · exact fun e => h2 (e ▸ (hmem s hs).1)
  · exact fun e => h3 (e ▸ (hmem s hs).2)
  · exact fun e => h2 (e ▸ (hmem s hs).2)

/-- **The first two gluings close an edge.** In a diagram made of the wire between the last
two input points, the wires that pass through and the edges of a diagram, gluing the last two
input points closes the edge `U` that runs from the last end to the last but one, and leads to
the state in which the other input points are to be glued. -/
theorem strandPerm_contract_contract_glue_self {n : ℕ} {dir : ℕ → Bool} {E : Diagram σ}
    (hE : E.HasSkeleton) (hends : E.ends = n + 2 * (n + 2)) {U : Strand} {A : List Strand}
    (hp : E.strands.Perm ((End.tangle (n + n), [], End.tangle (n + n + 1)) ::
      ((List.range n).map (passWire n id dir) ++
        (U :: A).map (relS (End.map (· + (n + (n + 1) + 1)) id id)))))
    (hU : U.2.2 = End.tangle n) (hU' : U.1 = End.tangle (n + 1))
    (lowA : ∀ s ∈ A, (∀ l, s.1 = End.tangle l → l < n) ∧ ∀ l, s.2.2 = End.tangle l → l < n) :
    StrandPerm (passState n id dir E.vertices E.caps (A.map (relS (End.map (· + n) id id)))
      (U.2.1 :: E.loops) E.chords n)
      (contract (n + n) (n + 2 * n + 1) (contract (n + (n + 1)) (n + 2 * (n + 1) + 1) E)) := by
  have hwires : ∀ (i j : ℕ), n + n ≤ i → n + n ≤ j →
      ((List.range n).map (passWire n id dir)).map (relS (glueEnd i j)) =
        (List.range n).map (passWire n id dir) := by
    intro i j hi hj
    rw [List.map_map]
    refine List.map_congr_left fun k hk => ?_
    have hk' : k < n := List.mem_range.1 hk
    have h1 : glueEnd i j (End.tangle (n + k)) = End.tangle (n + k) :=
      glueEnd_tangle_of_lt (by omega) (by omega)
    have h2 : glueEnd i j (End.tangle k) = End.tangle k :=
      glueEnd_tangle_of_lt (by omega) (by omega)
    change relS (glueEnd i j) (passWire n id dir k) = passWire n id dir k
    unfold passWire relS
    split_ifs
    · simp only [h1, h2, id]
    · simp only [h1, h2, id]
  have hγ1 : ∀ ε : End, (∀ l, ε = End.tangle l → l ≤ n) →
      glueEnd (n + (n + 1)) (n + 2 * (n + 1) + 1)
        (End.map (· + (n + (n + 1) + 1)) id id ε) = End.map (· + (n + (n + 1))) id id ε :=
    fun ε hε => glueEnd_map_add_of_between fun l hl => by
      have := hε l hl
      exact ⟨by omega, by omega⟩
  have hγ2 : ∀ ε : End, (∀ l, ε = End.tangle l → l < n) →
      glueEnd (n + n) (n + 2 * n + 1)
        (End.map (· + (n + (n + 1))) id id ε) = End.map (· + (n + n)) id id ε :=
    fun ε hε => glueEnd_map_add_of_between (c := n + n) fun l hl => by
      have := hε l hl
      exact ⟨by omega, by omega⟩
  -- the first gluing joins the wire to the edge
  have hp1 : E.strands.Perm ((End.tangle (n + n), [], End.tangle (n + n + 1)) ::
      relS (End.map (· + (n + (n + 1) + 1)) id id) U ::
        ((List.range n).map (passWire n id dir) ++
          A.map (relS (End.map (· + (n + (n + 1) + 1)) id id)))) := by
    refine hp.trans (List.Perm.cons _ ?_)
    rw [List.map_cons]
    exact List.perm_middle
  have hyb1 : (relS (End.map (· + (n + (n + 1) + 1)) id id) U).1 =
      End.tangle (n + 2 * (n + 1) + 1) := by
    change End.map (· + (n + (n + 1) + 1)) id id U.1 = _
    rw [hU']
    refine congrArg End.tangle ?_
    change n + 1 + (n + (n + 1) + 1) = _
    omega
  have hxy1 : ((End.tangle (n + n), ([] : List Mark), End.tangle (n + n + 1)) : Strand) ≠
      relS (End.map (· + (n + (n + 1) + 1)) id id) U := by
    intro e
    have e' : End.tangle (n + n) = End.tangle (n + 2 * (n + 1) + 1) :=
      (congrArg (fun s : Strand => s.1) e).trans hyb1
    have := Sum.inl.inj e'
    omega
  have key1 := strandPerm_contract_of_perm hE (i := n + (n + 1)) (j := n + 2 * (n + 1) + 1)
    (by omega) (by omega) (by omega) (Or.inl ⟨rfl, rfl⟩) hp1 hxy1 rfl hyb1
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := key1
  have hS1 : (((End.tangle (n + n), ([] : List Mark) ++
      (relS (End.map (· + (n + (n + 1) + 1)) id id) U).2.1,
      (relS (End.map (· + (n + (n + 1) + 1)) id id) U).2.2) ::
        ((List.range n).map (passWire n id dir) ++
          A.map (relS (End.map (· + (n + (n + 1) + 1)) id id)))).map
            (relS (glueEnd (n + (n + 1)) (n + 2 * (n + 1) + 1)))) =
      (End.tangle (n + n), U.2.1, End.tangle (n + 2 * n + 1)) ::
        ((List.range n).map (passWire n id dir) ++
          A.map (relS (End.map (· + (n + (n + 1))) id id))) := by
    rw [List.map_cons, List.map_append, hwires _ _ (by omega) (by omega), List.map_map]
    have hhead : relS (glueEnd (n + (n + 1)) (n + 2 * (n + 1) + 1))
        (End.tangle (n + n), ([] : List Mark) ++
          (relS (End.map (· + (n + (n + 1) + 1)) id id) U).2.1,
          (relS (End.map (· + (n + (n + 1) + 1)) id id) U).2.2) =
        (End.tangle (n + n), U.2.1, End.tangle (n + 2 * n + 1)) := by
      change (glueEnd (n + (n + 1)) (n + 2 * (n + 1) + 1) (End.tangle (n + n)),
        [] ++ U.2.1, glueEnd (n + (n + 1)) (n + 2 * (n + 1) + 1)
          (End.map (· + (n + (n + 1) + 1)) id id U.2.2)) = _
      rw [glueEnd_tangle_of_lt (by omega) (by omega), List.nil_append,
        hγ1 _ fun l hl => (Sum.inl.inj (hU.symm.trans hl)).symm.le, hU]
      refine congrArg (fun e => (End.tangle (n + n), U.2.1, e)) (congrArg End.tangle ?_)
      change n + (n + (n + 1)) = _
      omega
    have hAs : A.map (relS (glueEnd (n + (n + 1)) (n + 2 * (n + 1) + 1)) ∘
        relS (End.map (· + (n + (n + 1) + 1)) id id)) =
        A.map (relS (End.map (· + (n + (n + 1))) id id)) := by
      refine List.map_congr_left fun s hs => ?_
      change (glueEnd (n + (n + 1)) (n + 2 * (n + 1) + 1)
          (End.map (· + (n + (n + 1) + 1)) id id s.1), s.2.1,
        glueEnd (n + (n + 1)) (n + 2 * (n + 1) + 1)
          (End.map (· + (n + (n + 1) + 1)) id id s.2.2)) = _
      rw [hγ1 _ fun l hl => ((lowA s hs).1 l hl).le,
        hγ1 _ fun l hl => ((lowA s hs).2 l hl).le]
      rfl
    rw [hhead, hAs]
  -- the second gluing closes it
  have hsk1 : (contract (n + (n + 1)) (n + 2 * (n + 1) + 1) E).HasSkeleton := hE.contract _ _
  have hp2 : (contract (n + (n + 1)) (n + 2 * (n + 1) + 1) E).strands.Perm
      ((End.tangle (n + n), U.2.1, End.tangle (n + 2 * n + 1)) ::
        ((List.range n).map (passWire n id dir) ++
          A.map (relS (End.map (· + (n + (n + 1))) id id)))) := by
    have e6' := e6
    change List.Perm _ (List.map _ _) at e6'
    rw [hS1] at e6'
    exact e6'
  have hn1 : (contract (n + (n + 1)) (n + 2 * (n + 1) + 1) E).ends = E.ends - 2 := e1
  have key2 := strandPerm_contract_of_self hsk1 (i := n + n) (j := n + 2 * n + 1)
    (by omega) (by omega) (by omega) (Or.inr ⟨rfl, rfl⟩) hp2 rfl rfl
  refine StrandPerm.trans (e := _) ?_ key2
  refine ⟨?_, e2, e3, e4, ?_, ?_⟩
  · change (contract (n + (n + 1)) (n + 2 * (n + 1) + 1) E).ends - 2 = n + 2 * n
    omega
  · change U.2.1 :: (contract (n + (n + 1)) (n + 2 * (n + 1) + 1) E).loops = U.2.1 :: E.loops
    exact congrArg (List.cons _) e5
  · refine List.Perm.of_eq ?_
    change (((List.range n).map (passWire n id dir) ++
        A.map (relS (End.map (· + (n + (n + 1))) id id))).map
          (relS (glueEnd (n + n) (n + 2 * n + 1)))) =
      (List.range n).map (passWire n id dir) ++
        (A.map (relS (End.map (· + n) id id))).map (relS (End.map (passLabel n n id) id id))
    rw [List.map_append, hwires _ _ (by omega) (by omega), List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun s hs => ?_
    change (glueEnd (n + n) (n + 2 * n + 1) (End.map (· + (n + (n + 1))) id id s.1), s.2.1,
      glueEnd (n + n) (n + 2 * n + 1) (End.map (· + (n + (n + 1))) id id s.2.2)) =
      (End.map (passLabel n n id) id id (End.map (· + n) id id s.1), s.2.1,
        End.map (passLabel n n id) id id (End.map (· + n) id id s.2.2))
    rw [hγ2 _ (lowA s hs).1, hγ2 _ (lowA s hs).2, map_passLabel_map_add (lowA s hs).1,
      map_passLabel_map_add (lowA s hs).2]

/-- **The wiring diagram that glues the last two tangle ends closes an edge between them.** On
a valid diagram in which the edge `U` runs from the last tangle end to the last but one, the
wiring diagram that joins its last two input points acts by replacing `U` by a closed
component with the word of `U`; the other edges and the numbers of the other tangle ends do
not change, up to the order of the edges. -/
theorem strandPerm_rewire_glueLastWiring_self (h : IsGlueLast ins out) {d : Diagram σ}
    (hd : d.Valid) (hb : d.boundary = ins.flatten) {U : Strand} {A : List Strand}
    (hp : d.strands.Perm (U :: A)) (hU : U.2.2 = End.tangle out.length)
    (hU' : U.1 = End.tangle (out.length + 1)) :
    StrandPerm (mk out.length d.vertices d.caps A (U.2.1 :: d.loops) d.chords)
      (rewire (glueLastWiring ins out h) d) := by
  have hends : d.ends = out.length + 2 := by rw [← length_boundary, hb, h.1]
  have hLw : (wireStops ins out).length = out.length + (out.length + 1) + 1 := by
    rw [length_wireStops, h.1]
    omega
  have hsk : d.HasSkeleton := hd.1
  have hnd : (endsOf (U :: A)).Nodup := (endsOf_perm hp).nodup_iff.1 hsk.nodup_strandEnds
  obtain ⟨hndA, hA⟩ := nodup_endsOf_cons hnd
  have hAm : ∀ s ∈ A, s ∈ d.strands := fun s hs =>
    hp.symm.subset (List.mem_cons_of_mem _ hs)
  have low : ∀ {s : Strand}, s ∈ d.strands → ∀ {ε : End}, (s.1 = ε ∨ s.2.2 = ε) →
      ε ≠ U.2.2 → ε ≠ U.1 → ∀ l, ε = End.tangle l → l < out.length := by
    intro s hs ε hε h1 h2 l hl
    have h3 : l < d.ends :=
      hsk.lt_ends_of_mem hs (hε.imp (fun e => e.trans hl) fun e => e.trans hl)
    have h4 : l ≠ out.length := fun e => h1 (by rw [hl, e, hU])
    have h5 : l ≠ out.length + 1 := fun e => h2 (by rw [hl, e, hU'])
    omega
  have lowA : ∀ s ∈ A, (∀ l, s.1 = End.tangle l → l < out.length) ∧
      ∀ l, s.2.2 = End.tangle l → l < out.length := fun s hs =>
    ⟨low (hAm s hs) (Or.inl rfl) (hA s hs).1 (hA s hs).2.1,
      low (hAm s hs) (Or.inr rfl) (hA s hs).2.2.1 (hA s hs).2.2.2⟩
  -- the disjoint union of the wires and the diagram
  have hJ : juxt (ofWiring (glueLastWiring ins out h)) d = _ := juxt_ofWiring_eq _ rfl d
  have hsk0 : (juxt (ofWiring (glueLastWiring ins out h)) d).HasSkeleton :=
    ((valid_ofWiring _).juxt hd).1
  have hends0 : (juxt (ofWiring (glueLastWiring ins out h)) d).ends =
      out.length + 2 * (out.length + 2) := by
    rw [hJ]
    change (wireStops ins out).length + d.ends = _
    rw [hLw, hends]
    omega
  have hp0 : (juxt (ofWiring (glueLastWiring ins out h)) d).strands.Perm
      ((End.tangle (out.length + out.length), [], End.tangle (out.length + out.length + 1)) ::
        ((List.range out.length).map
            (passWire out.length id fun k => ins.flatten.getD k false) ++
          (U :: A).map
            (relS (End.map (· + (out.length + (out.length + 1) + 1)) id id)))) := by
    rw [hJ]
    change ((ofWiring (glueLastWiring ins out h) : Diagram σ).strands ++
      d.strands.map (relS (End.map (· + (wireStops ins out).length) id id))).Perm _
    rw [hLw]
    exact (strands_ofWiring_glueLastWiring_perm h).append (hp.map _)
  have hv : (juxt (ofWiring (glueLastWiring ins out h)) d).vertices = d.vertices := by
    rw [hJ]
    rfl
  have hc : (juxt (ofWiring (glueLastWiring ins out h)) d).caps = d.caps := by
    rw [hJ]
    rfl
  have hl : (juxt (ofWiring (glueLastWiring ins out h)) d).loops = d.loops := by
    rw [hJ]
    rfl
  have hch : (juxt (ofWiring (glueLastWiring ins out h)) d).chords = d.chords := by
    rw [hJ]
    rfl
  have key := strandPerm_contract_contract_glue_self hsk0 hends0 hp0 hU hU' lowA
  rw [hv, hc, hl, hch] at key
  -- the edges after the first two gluings are ready for the other gluings
  have hR : PassReady out.length out.length (fun k => ins.flatten.getD k false)
      (A.map (relS (End.map (· + out.length) id id))) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [endsOf_map_relS]
      exact hndA.map (End.map_injective (add_left_injective _) Function.injective_id
        Function.injective_id)
    · intro s hs l hl
      obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.1 hs
      rcases hl with hl | hl
      · obtain ⟨l₀, h1, rfl⟩ := exists_of_map_add_eq_tangle hl
        have := (lowA s₀ hs₀).1 l₀ h1
        omega
      · obtain ⟨l₀, h1, rfl⟩ := exists_of_map_add_eq_tangle hl
        have := (lowA s₀ hs₀).2 l₀ h1
        omega
    · intro m hm
      change if ins.flatten.getD m false = true then _ else _
      rw [← hb, getD_boundary (by omega)]
      by_cases ho : d.isOut (End.tangle m) = true
      · rw [if_pos ho]
        obtain ⟨s₀, hs₀, he⟩ := List.mem_map.1 (isOut_iff.1 ho)
        rcases List.mem_cons.1 (hp.subset hs₀) with h0 | hs₂
        · rw [h0] at he
          have := Sum.inl.inj (hU.symm.trans he)
          omega
        · refine List.mem_map.2 ⟨relS (End.map (· + out.length) id id) s₀,
            List.mem_map_of_mem hs₂, ?_⟩
          change End.map (· + out.length) id id s₀.2.2 = End.tangle (out.length + m)
          rw [he]
          exact congrArg End.tangle (Nat.add_comm m _)
      · rw [if_neg ho]
        have h1 : End.tangle m ∈ d.starts :=
          (hsk.mem_starts_iff (by omega)).2 fun h' => ho (isOut_iff.2 h')
        obtain ⟨s₀, hs₀, he⟩ := List.mem_map.1 h1
        rcases List.mem_cons.1 (hp.subset hs₀) with h0 | hs₂
        · rw [h0] at he
          have := Sum.inl.inj (hU'.symm.trans he)
          omega
        · refine List.mem_map.2 ⟨relS (End.map (· + out.length) id id) s₀,
            List.mem_map_of_mem hs₂, ?_⟩
          change End.map (· + out.length) id id s₀.1 = End.tangle (out.length + m)
          rw [he]
          exact congrArg End.tangle (Nat.add_comm m _)
  have hsk2 := key.symm.hasSkeleton ((hsk0.contract _ _).contract _ _)
  have core := strandPerm_contractLast_passState (π := id) (fun c hc => hc) hR out.length
    le_rfl hsk2
  have h2 := StrandPerm.contractLast out.length out.length key hsk2
  unfold rewire
  rw [if_pos hb, h.1]
  refine StrandPerm.trans (e := _) ?_ (core.trans h2)
  refine ⟨rfl, rfl, rfl, rfl, rfl, List.Perm.of_eq ?_⟩
  change [] ++ (A.map (relS (End.map (· + out.length) id id))).map
      (relS (End.map (passLabel out.length 0 id) id id)) = A
  rw [List.nil_append, List.map_map]
  have hid : ∀ s : Strand, (relS (End.map (passLabel out.length 0 id) id id) ∘
      relS (End.map (· + out.length) id id)) s = s := by
    intro s
    change (End.map (passLabel out.length 0 id) id id (End.map (· + out.length) id id s.1),
      s.2.1, End.map (passLabel out.length 0 id) id id (End.map (· + out.length) id id s.2.2)) =
      s
    rw [map_passLabel_zero_map_add, map_passLabel_zero_map_add, End.map_id_id_id,
      End.map_id_id_id]
  rw [List.map_congr_left fun s _ => hid s, List.map_id']

end Diagram

end WFoamB
