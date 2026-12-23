import Canon.Lemmas.WFoam.WireCore
import Mathlib.Data.List.GetD

/-!
# Wiring diagrams that renumber the tangle ends

A wiring diagram without closed circles is given by the function that sends a boundary point
to the other end of its wire (`WFoamB.WiringDiagram.ofFun`). The wiring diagram whose wires
join every input point to an output point (`WFoamB.Diagram.passWiring`) acts on a valid
diagram by renumbering its tangle ends, up to the order of the edges
(`WFoamB.Diagram.strandPerm_rewire_passWiring`): the action glues the input points one after
the other, and `WFoamB.Diagram.strandPerm_contractLast_passState` follows the gluings.
-/

namespace WFoamB

open Diagram

namespace WiringDiagram

variable {ins : List (List Bool)} {out : List Bool}

/-- The wiring diagram without closed circles given by the function `f` of partners: the point
`f p` is the other end of the wire at the boundary point `p`. -/
def ofFun (f : ℕ → ℕ) (hlt : ∀ p < (wireStops ins out).length, f p < (wireStops ins out).length)
    (hinv : ∀ p < (wireStops ins out).length, f (f p) = p)
    (hdir : ∀ p < (wireStops ins out).length,
      (wireStops ins out).getD (f p) true = !(wireStops ins out).getD p true) :
    WiringDiagram ins out where
  pair p := ⟨f p.1, hlt p.1 p.2⟩
  isPairing p := ⟨Fin.ext (hinv p.1 p.2), by
    have h := hdir p.1 p.2
    rw [List.getD_eq_getElem _ _ (hlt p.1 p.2), List.getD_eq_getElem _ _ p.2] at h
    simpa only [Fin.getElem_fin] using h⟩
  circles := 0

end WiringDiagram

namespace Diagram

variable {σ : Type} {ins : List (List Bool)} {out : List Bool}

/-- The edges of the diagram of a wiring diagram given by a function of partners: one bare edge
for every boundary point at which a wire starts, to the partner of this point. -/
theorem strands_ofWiring_ofFun (f : ℕ → ℕ)
    (hlt : ∀ p < (wireStops ins out).length, f p < (wireStops ins out).length)
    (hinv : ∀ p < (wireStops ins out).length, f (f p) = p)
    (hdir : ∀ p < (wireStops ins out).length,
      (wireStops ins out).getD (f p) true = !(wireStops ins out).getD p true) :
    (ofWiring (WiringDiagram.ofFun f hlt hinv hdir) : Diagram σ).strands =
      ((List.range (wireStops ins out).length).filter fun p =>
        !(wireStops ins out).getD p true).map fun p => (End.tangle p, [], End.tangle (f p)) := by
  unfold ofWiring WiringDiagram.starts
  rw [strands_mk, ← List.map_coe_finRange_eq_range, List.filter_map, List.map_map]
  have h : (fun p : Fin (wireStops ins out).length => !(wireStops ins out)[p]) =
      (fun p => !(wireStops ins out).getD p true) ∘ Fin.val := by
    funext p
    change (!(wireStops ins out)[p.1]) = !(wireStops ins out).getD p.1 true
    rw [List.getD_eq_getElem _ _ p.2]
  rw [h]
  rfl

/-- Renumbering the chords by adding zero does nothing. -/
theorem map_mark_add_zero (w : List Mark) : w.map (Mark.map (· + 0)) = w := by
  have h : Mark.map (· + 0) = id := by
    funext x
    rcases x with (c | c) | u <;> rfl
  rw [h, List.map_id]

/-- The disjoint union of the diagram of a wiring diagram without closed circles and a diagram
`d`: the wires, and the edges of `d` with their tangle ends numbered after the boundary
points. -/
theorem juxt_ofWiring_eq (W : WiringDiagram ins out) (hc : W.circles = 0) (d : Diagram σ) :
    juxt (ofWiring W) d = mk ((wireStops ins out).length + d.ends) d.vertices d.caps
      ((ofWiring W : Diagram σ).strands ++
        d.strands.map (relS (End.map (· + (wireStops ins out).length) id id))) d.loops
      d.chords := by
  have he : End.map (· + (wireStops ins out).length) (· + 0) (· + 0) =
      End.map (· + (wireStops ins out).length) id id := by
    funext x
    rcases x with l | ⟨v, k⟩ | c <;> rfl
  have hs : (fun s : Strand =>
      (End.map (· + (wireStops ins out).length) id id s.1, s.2.1.map (Mark.map (· + 0)),
        End.map (· + (wireStops ins out).length) id id s.2.2)) =
      relS (End.map (· + (wireStops ins out).length) id id) := by
    funext s
    unfold relS
    rw [map_mark_add_zero]
  have hl : ∀ l : List (List Mark), l.map (fun w => w.map (Mark.map (· + 0))) = l := by
    intro l
    rw [List.map_congr_left fun w _ => map_mark_add_zero w, List.map_id']
  obtain ⟨e, v, c, s, l, ch⟩ := d
  unfold juxt ofWiring
  simp only [ends_mk, vertices_mk, caps_mk, strands_mk, loops_mk, chords_mk, List.length_nil,
    List.nil_append, Nat.zero_add]
  rw [he, hs, hl, hc]
  rfl

/-- The number of boundary points of a wiring diagram. -/
theorem length_wireStops (ins : List (List Bool)) (out : List Bool) :
    (wireStops ins out).length = out.length + ins.flatten.length := by
  unfold wireStops
  rw [List.length_append, List.length_map]

/-- At an output point, a wire stops exactly when the point is an outgoing end. -/
theorem getD_wireStops_of_lt {p : ℕ} (h : p < out.length) :
    (wireStops ins out).getD p true = out.getD p false := by
  unfold wireStops
  rw [List.getD_append _ _ _ _ h, List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h]

/-- At an input point, a wire stops exactly when the point is an incoming end of its input. -/
theorem getD_wireStops_of_ge {p : ℕ} (h : out.length ≤ p) :
    (wireStops ins out).getD p true = !(ins.flatten.getD (p - out.length) false) := by
  unfold wireStops
  rw [List.getD_append_right _ _ _ _ h]
  exact List.getD_map _ false not

/-- The number of directions of the tangle ends of a diagram. -/
theorem length_boundary (d : Diagram σ) : d.boundary.length = d.ends := by
  unfold boundary
  rw [List.length_map, List.length_range]

/-- The direction of a tangle end of a diagram, read from the list of the directions. -/
theorem getD_boundary {d : Diagram σ} {k : ℕ} (h : k < d.ends) :
    d.boundary.getD k false = d.isOut (End.tangle k) := by
  unfold boundary
  have h' : k < ((List.range d.ends).map fun i => d.isOut (End.tangle i)).length := by
    rw [List.length_map, List.length_range]
    exact h
  rw [List.getD_eq_getElem _ _ h', List.getElem_map, List.getElem_range]

/-- A tangle end of an edge of a diagram with its skeleton is one of its tangle ends. -/
theorem HasSkeleton.lt_ends_of_mem {d : Diagram σ} (hd : d.HasSkeleton) {s : Strand}
    (hs : s ∈ d.strands) {l : ℕ} (h : s.1 = End.tangle l ∨ s.2.2 = End.tangle l) :
    l < d.ends := by
  have h1 : End.tangle l ∈ d.strandEnds := by
    refine List.mem_flatMap.2 ⟨s, hs, ?_⟩
    rcases h with h | h
    · rw [← h]
      exact List.mem_cons_self
    · rw [← h]
      exact List.mem_cons_of_mem _ List.mem_cons_self
  have h2 : End.tangle l ∈ d.skeletonEnds := hd.subset h1
  unfold skeletonEnds at h2
  rcases List.mem_append.1 h2 with h3 | h3
  · rcases List.mem_append.1 h3 with h4 | h4
    · obtain ⟨i, hi, he⟩ := List.mem_map.1 h4
      rw [← Sum.inl.inj he]
      exact List.mem_range.1 hi
    · obtain ⟨v, -, hv⟩ := List.mem_flatMap.1 h4
      simp at hv
      rcases hv with hv | hv | hv <;> cases hv
  · obtain ⟨c, -, hc⟩ := List.mem_map.1 h3
    cases hc

/-- The ends of edges with their ends renamed. -/
theorem endsOf_map_relS (φ : End → End) (L : List Strand) :
    endsOf (L.map (relS φ)) = (endsOf L).map φ := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    change [φ s.1, φ s.2.2] ++ endsOf (L.map (relS φ)) = ([s.1, s.2.2] ++ endsOf L).map φ
    rw [ih, List.map_append]
    rfl

/-! ### Wiring diagrams that renumber the tangle ends -/

/-- The partner of the boundary point `p` in the wiring diagram with `n` output points whose
wires join the input point `k` to the output point `π k`; `π'` is the inverse of `π`. -/
def passFun (n : ℕ) (π π' : ℕ → ℕ) (p : ℕ) : ℕ :=
  if p < n then n + π' p else π (p - n)

/-- The function `π` renumbers the input points of a wiring diagram as its output points: there
are as many of both, `π` and `π'` are inverse to each other on their numbers, and the input
point `k` and the output point `π k` have the same direction. -/
def IsRenumbering (ins : List (List Bool)) (out : List Bool) (π π' : ℕ → ℕ) : Prop :=
  ins.flatten.length = out.length ∧ (∀ k < out.length, π k < out.length) ∧
    (∀ k < out.length, π' k < out.length) ∧ (∀ k < out.length, π' (π k) = k) ∧
    (∀ k < out.length, π (π' k) = k) ∧
    ∀ k < out.length, out.getD (π k) false = ins.flatten.getD k false

/-- The wiring diagram whose wires join the input point `k` to the output point `π k`. -/
def passWiring (ins : List (List Bool)) (out : List Bool) (π π' : ℕ → ℕ)
    (h : IsRenumbering ins out π π') : WiringDiagram ins out :=
  WiringDiagram.ofFun (passFun out.length π π')
    (by
      intro p hp
      rw [length_wireStops, h.1] at hp ⊢
      unfold passFun
      split_ifs with h1
      · have := h.2.2.1 p h1
        omega
      · have := h.2.1 (p - out.length) (by omega)
        omega)
    (by
      intro p hp
      rw [length_wireStops, h.1] at hp
      unfold passFun
      by_cases h1 : p < out.length
      · rw [if_pos h1, if_neg (by omega), Nat.add_sub_cancel_left, h.2.2.2.2.1 p h1]
      · rw [if_neg h1, if_pos (h.2.1 _ (by omega)), h.2.2.2.1 _ (by omega)]
        omega)
    (by
      intro p hp
      rw [length_wireStops, h.1] at hp
      unfold passFun
      by_cases h1 : p < out.length
      · rw [if_pos h1, getD_wireStops_of_lt h1, getD_wireStops_of_ge (by omega),
          Nat.add_sub_cancel_left, ← h.2.2.2.2.2 (π' p) (h.2.2.1 p h1), h.2.2.2.2.1 p h1]
      · rw [if_neg h1, getD_wireStops_of_lt (h.2.1 _ (by omega)),
          getD_wireStops_of_ge (by omega), h.2.2.2.2.2 _ (by omega), Bool.not_not])

/-- The wires of a wiring diagram that renumbers the tangle ends, up to their order: one wire
for every input point. -/
theorem strands_ofWiring_passWiring_perm {π π' : ℕ → ℕ} (h : IsRenumbering ins out π π') :
    (ofWiring (passWiring ins out π π' h) : Diagram σ).strands.Perm
      ((List.range out.length).map
        (passWire out.length π fun k => ins.flatten.getD k false)) := by
  unfold passWiring
  rw [strands_ofWiring_ofFun]
  refine (List.perm_ext_iff_of_nodup ?_ ?_).2 ?_
  · exact (List.nodup_range.filter _).map fun a b hab => Sum.inl.inj (Prod.mk.inj hab).1
  · refine List.Nodup.map_on (fun k hk k' hk' e => ?_) List.nodup_range
    have hk1 := h.2.1 k (List.mem_range.1 hk)
    have hk2 := h.2.1 k' (List.mem_range.1 hk')
    have e1 : (passWire out.length π (fun k => ins.flatten.getD k false) k).1 =
        (passWire out.length π (fun k => ins.flatten.getD k false) k').1 := by rw [e]
    have e2 : (passWire out.length π (fun k => ins.flatten.getD k false) k).2.2 =
        (passWire out.length π (fun k => ins.flatten.getD k false) k').2.2 := by rw [e]
    unfold passWire at e1 e2
    split_ifs at e1 e2
    · have := Sum.inl.inj e1
      omega
    · have := Sum.inl.inj e1
      omega
    · have := Sum.inl.inj e1
      omega
    · have := Sum.inl.inj e2
      omega
  · intro s
    simp only [List.mem_map, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨p, ⟨hp, hst⟩, rfl⟩
      rw [length_wireStops, h.1] at hp
      by_cases h1 : p < out.length
      · rw [getD_wireStops_of_lt h1] at hst
        refine ⟨π' p, h.2.2.1 p h1, ?_⟩
        have hd : ¬ins.flatten.getD (π' p) false = true := by
          rw [← h.2.2.2.2.2 (π' p) (h.2.2.1 p h1), h.2.2.2.2.1 p h1]
          simpa using hst
        unfold passWire passFun
        rw [if_neg hd, if_pos h1, h.2.2.2.2.1 p h1]
      · rw [getD_wireStops_of_ge (by omega)] at hst
        refine ⟨p - out.length, by omega, ?_⟩
        have hd : ins.flatten.getD (p - out.length) false = true := by simpa using hst
        unfold passWire passFun
        rw [if_pos hd, if_neg h1, Nat.add_sub_cancel' (by omega)]
    · rintro ⟨k, hk, rfl⟩
      by_cases hd : ins.flatten.getD k false = true
      · refine ⟨out.length + k, ⟨by rw [length_wireStops, h.1]; omega, ?_⟩, ?_⟩
        · rw [getD_wireStops_of_ge (by omega), Nat.add_sub_cancel_left, hd]
          rfl
        · unfold passWire passFun
          rw [if_pos hd, if_neg (by omega), Nat.add_sub_cancel_left]
      · refine ⟨π k, ⟨by rw [length_wireStops, h.1]; have := h.2.1 k hk; omega, ?_⟩, ?_⟩
        · rw [getD_wireStops_of_lt (h.2.1 k hk), h.2.2.2.2.2 k hk]
          simpa using hd
        · unfold passWire passFun
          rw [if_neg hd, if_pos (h.2.1 k hk), h.2.2.2.1 k hk]

/-- An end whose name, with the tangle ends numbered `n` higher, is a tangle end is a tangle
end. -/
theorem exists_of_map_add_eq_tangle {n l : ℕ} {ε : End}
    (h : End.map (· + n) id id ε = End.tangle l) : ∃ l₀, ε = End.tangle l₀ ∧ l = l₀ + n := by
  rcases ε with l₀ | ⟨v, k⟩ | c
  · exact ⟨l₀, rfl, (Sum.inl.inj h).symm⟩
  · cases h
  · cases h

/-- The number of an end of the diagram before any gluing. -/
theorem map_passLabel_map_add {n m : ℕ} {π : ℕ → ℕ} {ε : End}
    (hε : ∀ l, ε = End.tangle l → l < m) :
    End.map (passLabel n m π) id id (End.map (· + n) id id ε) =
      End.map (· + (n + m)) id id ε := by
  rcases ε with l | ⟨v, k⟩ | c
  · have hl := hε l rfl
    change End.tangle (passLabel n m π (l + n)) = End.tangle (l + (n + m))
    unfold passLabel
    rw [if_neg (by omega), if_pos (by omega)]
    exact congrArg End.tangle (by omega)
  · rfl
  · rfl

/-- The number of an end of the diagram after all the gluings. -/
theorem map_passLabel_zero_map_add (n : ℕ) (π : ℕ → ℕ) (ε : End) :
    End.map (passLabel n 0 π) id id (End.map (· + n) id id ε) = End.map π id id ε := by
  rcases ε with l | ⟨v, k⟩ | c
  · change End.tangle (passLabel n 0 π (l + n)) = End.tangle (π l)
    unfold passLabel
    rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]
  · rfl
  · rfl

/-- The edges of a diagram with its skeleton, their tangle ends numbered `n` higher, can be
glued to wires that pass through, one for every tangle end. -/
theorem passReady_of_hasSkeleton {d : Diagram σ} (hd : d.HasSkeleton) (n : ℕ) :
    PassReady n d.ends (fun k => d.boundary.getD k false)
      (d.strands.map (relS (End.map (· + n) id id))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [endsOf_map_relS]
    exact hd.nodup_strandEnds.map
      (End.map_injective (add_left_injective n) Function.injective_id Function.injective_id)
  · intro s hs l hl
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.1 hs
    rcases hl with hl | hl
    · obtain ⟨l₀, h1, rfl⟩ := exists_of_map_add_eq_tangle hl
      have := hd.lt_ends_of_mem hs₀ (Or.inl h1)
      omega
    · obtain ⟨l₀, h1, rfl⟩ := exists_of_map_add_eq_tangle hl
      have := hd.lt_ends_of_mem hs₀ (Or.inr h1)
      omega
  · intro m hm
    change if d.boundary.getD m false = true then _ else _
    rw [getD_boundary hm]
    by_cases ho : d.isOut (End.tangle m) = true
    · rw [if_pos ho]
      obtain ⟨s₀, hs₀, he⟩ := List.mem_map.1 (isOut_iff.1 ho)
      refine List.mem_map.2 ⟨relS (End.map (· + n) id id) s₀, List.mem_map_of_mem hs₀, ?_⟩
      change End.map (· + n) id id s₀.2.2 = End.tangle (n + m)
      rw [he]
      exact congrArg End.tangle (Nat.add_comm m n)
    · rw [if_neg ho]
      have h1 : End.tangle m ∈ d.starts :=
        (hd.mem_starts_iff hm).2 fun h' => ho (isOut_iff.2 h')
      obtain ⟨s₀, hs₀, he⟩ := List.mem_map.1 h1
      refine List.mem_map.2 ⟨relS (End.map (· + n) id id) s₀, List.mem_map_of_mem hs₀, ?_⟩
      change End.map (· + n) id id s₀.1 = End.tangle (n + m)
      rw [he]
      exact congrArg End.tangle (Nat.add_comm m n)

/-- **A wiring diagram that renumbers the tangle ends acts by renumbering them.** The wiring
diagram whose wires join the input point `k` to the output point `π k` sends a valid diagram
to the same diagram with its tangle ends renumbered by `π`, up to the order of the edges. -/
theorem strandPerm_rewire_passWiring {π π' : ℕ → ℕ} (h : IsRenumbering ins out π π')
    {d : Diagram σ} (hd : d.Valid) (hb : d.boundary = ins.flatten) :
    StrandPerm (d.mapEnds (End.map π id id)) (rewire (passWiring ins out π π' h) d) := by
  have hends : d.ends = out.length := by rw [← length_boundary, hb, h.1]
  have h0 : StrandPerm (passState out.length π (fun k => ins.flatten.getD k false) d.vertices
      d.caps (d.strands.map (relS (End.map (· + out.length) id id))) d.loops d.chords
      out.length) (juxt (ofWiring (passWiring ins out π π' h)) d) := by
    rw [juxt_ofWiring_eq _ rfl]
    refine ⟨?_, rfl, rfl, rfl, rfl, ?_⟩
    · change (wireStops ins out).length + d.ends = out.length + 2 * out.length
      rw [length_wireStops, h.1, hends]
      omega
    · change ((ofWiring (passWiring ins out π π' h) : Diagram σ).strands ++
        d.strands.map (relS (End.map (· + (wireStops ins out).length) id id))).Perm
        ((List.range out.length).map (passWire out.length π fun k => ins.flatten.getD k false) ++
          (d.strands.map (relS (End.map (· + out.length) id id))).map
            (relS (End.map (passLabel out.length out.length π) id id)))
      refine List.Perm.append (strands_ofWiring_passWiring_perm h) (List.Perm.of_eq ?_)
      rw [List.map_map, length_wireStops, h.1]
      refine List.map_congr_left fun s hs => ?_
      change (End.map (· + (out.length + out.length)) id id s.1, s.2.1,
        End.map (· + (out.length + out.length)) id id s.2.2) =
        (End.map (passLabel out.length out.length π) id id (End.map (· + out.length) id id s.1),
          s.2.1,
          End.map (passLabel out.length out.length π) id id (End.map (· + out.length) id id s.2.2))
      rw [map_passLabel_map_add fun l hl => hends ▸ HasSkeleton.lt_ends_of_mem hd.1 hs (Or.inl hl),
        map_passLabel_map_add fun l hl => hends ▸ HasSkeleton.lt_ends_of_mem hd.1 hs (Or.inr hl)]
  have hsk := h0.symm.hasSkeleton ((valid_ofWiring (passWiring ins out π π' h)).juxt hd).1
  have hR := passReady_of_hasSkeleton hd.1 out.length
  rw [hends, hb] at hR
  have h1 := strandPerm_contractLast_passState h.2.1 hR out.length le_rfl hsk
  have h2 := StrandPerm.contractLast out.length out.length h0 hsk
  unfold rewire
  rw [if_pos hb, h.1]
  refine StrandPerm.trans (e := _) ?_ (h1.trans h2)
  refine ⟨hends.symm, rfl, rfl, rfl, rfl, List.Perm.of_eq ?_⟩
  change [] ++ (d.strands.map (relS (End.map (· + out.length) id id))).map
    (relS (End.map (passLabel out.length 0 π) id id)) = d.strands.map (relS (End.map π id id))
  rw [List.nil_append, List.map_map]
  refine List.map_congr_left fun s _ => ?_
  change (End.map (passLabel out.length 0 π) id id (End.map (· + out.length) id id s.1), s.2.1,
    End.map (passLabel out.length 0 π) id id (End.map (· + out.length) id id s.2.2)) = _
  rw [map_passLabel_zero_map_add, map_passLabel_zero_map_add]
  rfl

end Diagram

end WFoamB
