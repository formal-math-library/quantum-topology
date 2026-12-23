import Canon.WFoam.TangledFoam
import Canon.Lemmas.WFoam.Valid
import Canon.Lemmas.WFoam.Wenjugation
import Canon.Lemmas.WFoam.WenCancel

/-!
# Reversing every edge of a foam diagram

`WFoamB.Diagram.reverseAll` reverses every edge and every closed component of a foam
diagram. This file shows that it commutes with the operations of a circuit algebra on
diagrams, up to the order in which the edges are listed:

* it is an involution and keeps valid diagrams valid (`Diagram.reverseAll_reverseAll`,
  `Diagram.valid_reverseAll`);
* it commutes with the disjoint union (`Diagram.reverseAll_juxt`) and with the gluing of two
  tangle ends of a diagram with its skeleton (`Diagram.reverseAll_contract`);
* the reverse of the value of a wiring diagram `D` on a valid diagram is the value of the
  wiring diagram `D.reverse`, with the same wires run backwards, on the reverse of the
  diagram, with its edges listed in another order (`Diagram.strandPerm_reverseAll_rewire`);
* hence a family of valid diagrams that contains, up to congruence, the reverse of each of its
  members generates a set of diagrams with the same property
  (`Generated.exists_cong_reverseAll`), and likewise for wenjugation
  (`Generated.exists_cong_wenjugate_of`).
-/

namespace WFoamB

open Diagram

namespace Diagram

/-- A strand run backwards. -/
def revStrand (s : Strand) : Strand :=
  (s.2.2, s.2.1.reverse, s.1)

/-- Running a strand backwards twice gives the strand back. -/
theorem revStrand_revStrand (s : Strand) : revStrand (revStrand s) = s := by
  obtain ⟨a, w, b⟩ := s
  simp [revStrand]

/-- Running strands backwards is injective. -/
theorem revStrand_injective : Function.Injective revStrand :=
  Function.LeftInverse.injective revStrand_revStrand

/-- The reverse of a diagram given by its parts: every strand is run backwards and the word of every
closed component is reversed. -/
theorem reverseAll_mk (e : ℕ) (v : List Bool) (c : ℕ) (s : List Strand) (l : List (List Mark))
    (ch : List Bool) :
    (mk e v c s l ch).reverseAll = mk e v c (s.map revStrand) (l.map List.reverse) ch :=
  rfl

/-- The strands of the reversed diagram are the strands of the diagram run backwards. -/
theorem strands_reverseAll (d : Diagram Bool) :
    d.reverseAll.strands = d.strands.map revStrand :=
  rfl

/-- The words of the closed components of the reversed diagram are the reversed words. -/
theorem loops_reverseAll (d : Diagram Bool) :
    d.reverseAll.loops = d.loops.map List.reverse :=
  rfl

/-- Reversing everything twice gives the diagram back. -/
theorem reverseAll_reverseAll (d : Diagram Bool) : d.reverseAll.reverseAll = d := by
  refine ext_of rfl rfl rfl ?_ ?_ rfl
  · rw [strands_reverseAll, strands_reverseAll, List.map_map]
    conv_rhs => rw [← List.map_id d.strands]
    exact List.map_congr_left fun s _ => revStrand_revStrand s
  · rw [loops_reverseAll, loops_reverseAll, List.map_map]
    conv_rhs => rw [← List.map_id d.loops]
    exact List.map_congr_left fun w _ => List.reverse_reverse w

/-- The strands of the reversed diagram start where the strands of the diagram stop. -/
theorem starts_reverseAll (d : Diagram Bool) : d.reverseAll.starts = d.stops := by
  unfold starts stops
  rw [strands_reverseAll, List.map_map]
  rfl

/-- The strands of the reversed diagram stop where the strands of the diagram start. -/
theorem stops_reverseAll (d : Diagram Bool) : d.reverseAll.stops = d.starts := by
  unfold starts stops
  rw [strands_reverseAll, List.map_map]
  rfl

/-- The reversed diagram has the same ends of strands as the diagram, up to their order. -/
theorem strandEnds_reverseAll_perm (d : Diagram Bool) :
    d.reverseAll.strandEnds.Perm d.strandEnds := by
  change ((d.strands.map revStrand).flatMap fun s => [s.1, s.2.2]).Perm
    (d.strands.flatMap fun s => [s.1, s.2.2])
  rw [List.flatMap_map]
  exact List.Perm.flatMap_left _ fun s _ => List.Perm.swap _ _ _

/-- The reversed diagram has the same marks as the diagram, up to their order. -/
theorem marks_reverseAll_perm (d : Diagram Bool) : d.reverseAll.marks.Perm d.marks := by
  change ((d.strands.map revStrand).map (fun s => s.2.1) ++
    d.loops.map List.reverse).flatten.Perm (d.strands.map (fun s => s.2.1) ++ d.loops).flatten
  rw [List.map_map, List.flatten_append, List.flatten_append]
  refine List.Perm.append ?_ ?_
  · rw [← List.flatMap_def, ← List.flatMap_def]
    exact List.Perm.flatMap_left _ fun s _ => List.reverse_perm _
  · rw [← List.flatMap_def]
    have : d.loops.flatten = d.loops.flatMap id := by rw [List.flatMap_id]
    rw [this]
    exact List.Perm.flatMap_left _ fun s _ => List.reverse_perm _

/-- The reversed diagram has its skeleton if and only if the diagram has. -/
theorem hasSkeleton_reverseAll (d : Diagram Bool) : d.reverseAll.HasSkeleton ↔ d.HasSkeleton :=
  (strandEnds_reverseAll_perm d).congr_left _

/-- Reversing every edge and every closed component keeps exactly the valid diagrams valid. -/
theorem valid_reverseAll (d : Diagram Bool) : d.reverseAll.Valid ↔ d.Valid := by
  have key : ∀ e : Diagram Bool, e.Valid → e.reverseAll.Valid := fun e he =>
    ⟨(hasSkeleton_reverseAll e).2 he.1, ((marks_reverseAll_perm e).filter _).trans he.2⟩
  exact ⟨fun h => by simpa [reverseAll_reverseAll] using key _ h, key d⟩

/-- The strand of the reversed diagram that stops at an end is the strand of the diagram that starts
there, run backwards. -/
theorem strandInto_reverseAll (d : Diagram Bool) (ε : End) :
    d.reverseAll.strandInto ε = (d.strandFrom ε).map revStrand := by
  unfold strandInto strandFrom
  rw [strands_reverseAll, List.find?_map]
  rfl

/-- The strand of the reversed diagram that starts at an end is the strand of the diagram that stops
there, run backwards. -/
theorem strandFrom_reverseAll (d : Diagram Bool) (ε : End) :
    d.reverseAll.strandFrom ε = (d.strandInto ε).map revStrand := by
  unfold strandInto strandFrom
  rw [strands_reverseAll, List.find?_map]
  rfl

/-- In a diagram with its skeleton, a tangle end is the start of an edge exactly when it is
not the stop of an edge. -/
theorem HasSkeleton.mem_starts_iff {σ : Type} {d : Diagram σ} (hd : d.HasSkeleton) {k : ℕ}
    (hk : k < d.ends) : End.tangle k ∈ d.starts ↔ End.tangle k ∉ d.stops := by
  have hc := count_starts_add_stops hd (End.tangle k)
  rw [List.count_eq_one_of_mem (nodup_skeletonEnds d) (mem_skeletonEnds_tangle hk)] at hc
  constructor
  · intro h1 h2
    have := List.count_pos_iff.2 h1
    have := List.count_pos_iff.2 h2
    omega
  · intro h2
    rw [List.count_eq_zero_of_not_mem h2] at hc
    exact List.count_pos_iff.1 (by omega)

/-- Reversing everything turns every tangle end of a diagram with its skeleton round. -/
theorem isOut_reverseAll {d : Diagram Bool} (hd : d.HasSkeleton) {k : ℕ} (hk : k < d.ends) :
    d.reverseAll.isOut (End.tangle k) = !d.isOut (End.tangle k) := by
  rw [Bool.eq_iff_iff, isOut_iff, stops_reverseAll, hd.mem_starts_iff hk, ← isOut_iff]
  simp

/-- Reversing everything reverses the directions of the tangle ends. -/
theorem boundary_reverseAll {d : Diagram Bool} (hd : d.HasSkeleton) :
    d.reverseAll.boundary = d.boundary.map not := by
  unfold boundary
  rw [List.map_map]
  exact List.map_congr_left fun i hi => isOut_reverseAll hd (List.mem_range.1 hi)

/-- Reversing everything commutes with the gluing of two tangle ends. -/
theorem reverseAll_contract {d : Diagram Bool} (hd : d.HasSkeleton) (i j : ℕ) :
    (contract i j d).reverseAll = contract i j d.reverseAll := by
  have hd' := (hasSkeleton_reverseAll d).2 hd
  by_cases h : i < d.ends ∧ j < d.ends ∧ i ≠ j ∧
      d.isOut (End.tangle i) ≠ d.isOut (End.tangle j)
  · obtain ⟨hi, hj, hij, hout⟩ := h
    obtain ⟨a, b, x, y, hab, hx, hy, ha, hb⟩ := hd.exists_strands_of_isOut_ne hi hj hout
    have hout' : d.reverseAll.isOut (End.tangle i) ≠ d.reverseAll.isOut (End.tangle j) := by
      rw [isOut_reverseAll hd hi, isOut_reverseAll hd hj]
      exact fun h' => hout (Bool.not_inj h')
    have hx' : d.reverseAll.strandInto (End.tangle b) = some (revStrand y) := by
      rw [strandInto_reverseAll, hy]
      rfl
    have hy' : d.reverseAll.strandFrom (End.tangle a) = some (revStrand x) := by
      rw [strandFrom_reverseAll, hx]
      rfl
    have hinj : ∀ (L : List Strand) (s : Strand),
        (L.map revStrand).erase (revStrand s) = (L.erase s).map revStrand := fun L s =>
      (map_erase_of_forall fun b _ hb => revStrand_injective hb).symm
    rw [contract_eq_ite hd hi hj hij hout hab hx hy ha hb,
      contract_eq_ite hd' (i := i) (j := j) (a := b) (b := a) hi hj hij hout'
        (hab.symm.imp And.symm And.symm) hx' hy' (by rwa [starts_reverseAll])
        (by rwa [stops_reverseAll])]
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl, if_pos rfl, reverseAll_mk, strands_reverseAll, hinj, List.map_map,
        List.map_map]
      rfl
    · rw [if_neg hxy, if_neg fun h' => hxy (revStrand_injective h').symm, reverseAll_mk,
        strands_reverseAll, hinj, hinj, List.erase_comm, List.map_cons, List.map_map,
        List.map_map]
      simp only [revStrand, List.reverse_append]
      rfl
  · have h' : ¬(i < d.reverseAll.ends ∧ j < d.reverseAll.ends ∧ i ≠ j ∧
        d.reverseAll.isOut (End.tangle i) ≠ d.reverseAll.isOut (End.tangle j)) := by
      rintro ⟨hi, hj, hij, hout⟩
      refine h ⟨hi, hj, hij, fun h' => hout ?_⟩
      rw [isOut_reverseAll hd hi, isOut_reverseAll hd hj, h']
    rw [contract_of_not h, contract_of_not h']

/-- Reversing everything commutes with the gluing of the last tangle ends in pairs. -/
theorem reverseAll_contractLast (n : ℕ) : ∀ (m : ℕ) {d : Diagram Bool}, d.HasSkeleton →
    (contractLast n m d).reverseAll = contractLast n m d.reverseAll
  | 0, _, _ => rfl
  | m + 1, d, hd => by
    change (contractLast n m (contract (n + m) (n + 2 * m + 1) d)).reverseAll =
      contractLast n m (contract (n + m) (n + 2 * m + 1) d.reverseAll)
    rw [reverseAll_contractLast n m (hd.contract _ _), reverseAll_contract hd]

/-- Reversing everything commutes with the disjoint union. -/
theorem reverseAll_juxt (a b : Diagram Bool) :
    (juxt a b).reverseAll = juxt a.reverseAll b.reverseAll := by
  obtain ⟨e, v, c, s, l, ch⟩ := a
  obtain ⟨e', v', c', s', l', ch'⟩ := b
  refine ext_of rfl rfl rfl ?_ ?_ rfl
  · simp [juxt, reverseAll, mk, ends, vertices, caps, strands, loops, chords, setStrands,
      setLoops, Function.comp_def, List.map_reverse]
  · simp [juxt, reverseAll, mk, ends, vertices, caps, strands, loops, chords, setStrands,
      setLoops, Function.comp_def, List.map_reverse]

/-- The reverse of the empty diagram is the empty diagram. -/
theorem reverseAll_empty : (empty : Diagram Bool).reverseAll = empty :=
  rfl

/-- Reversing commutes with `proper`, which replaces a diagram that is not valid by the empty
diagram. -/
theorem reverseAll_proper (d : Diagram Bool) : d.proper.reverseAll = d.reverseAll.proper := by
  unfold proper
  by_cases h : d.Valid
  · rw [if_pos h, if_pos ((valid_reverseAll d).2 h)]
  · rw [if_neg h, if_neg fun h' => h ((valid_reverseAll d).1 h')]
    rfl

/-- Reversing commutes with the disjoint union as an operation on valid diagrams. -/
theorem reverseAll_properJuxt (a b : Diagram Bool) :
    (properJuxt a b).reverseAll = properJuxt a.reverseAll b.reverseAll := by
  unfold properJuxt
  rw [reverseAll_juxt, reverseAll_proper, reverseAll_proper]

/-! ### Diagrams that differ in the order of their edges -/

variable {σ : Type}

/-- Two diagrams that differ only in the order in which their edges are listed. -/
def StrandPerm (d e : Diagram σ) : Prop :=
  e.ends = d.ends ∧ e.vertices = d.vertices ∧ e.caps = d.caps ∧ e.chords = d.chords ∧
    e.loops = d.loops ∧ e.strands.Perm d.strands

/-- A diagram differs from itself only in the order of its edges. -/
theorem StrandPerm.refl (d : Diagram σ) : StrandPerm d d :=
  ⟨rfl, rfl, rfl, rfl, rfl, List.Perm.refl _⟩

/-- Two diagrams that differ only in the order of their edges are equal as diagrams on a skeleton.
-/
theorem StrandPerm.same {d e : Diagram σ} (h : StrandPerm d e) : Same d e :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2, by rw [h.2.2.2.2.1]⟩

/-- A diagram that differs only in the order of its edges from a diagram with its skeleton has its
skeleton. -/
theorem StrandPerm.hasSkeleton {d e : Diagram σ} (h : StrandPerm d e) (hd : d.HasSkeleton) :
    e.HasSkeleton := by
  have h1 : e.strandEnds.Perm d.strandEnds := endsOf_perm h.2.2.2.2.2
  have h2 : e.skeletonEnds = d.skeletonEnds := by
    unfold skeletonEnds
    rw [h.1, h.2.1, h.2.2.1]
  exact (h1.trans hd).trans (List.Perm.of_eq h2.symm)

/-- In lists with the same members, of which at most one has a property, the first member
with the property is the same. -/
theorem find?_eq_of_perm {α : Type} {l l' : List α} (h : l.Perm l') {p : α → Bool}
    (hu : ∀ a ∈ l, ∀ b ∈ l, p a = true → p b = true → a = b) : l.find? p = l'.find? p := by
  cases hl : l.find? p with
  | none =>
    symm
    rw [List.find?_eq_none] at hl ⊢
    exact fun a ha => hl a (h.mem_iff.2 ha)
  | some a =>
    have ha : a ∈ l := List.mem_of_find?_eq_some hl
    have hpa : p a = true := List.find?_some hl
    cases hl' : l'.find? p with
    | none =>
      rw [List.find?_eq_none] at hl'
      exact absurd hpa (hl' a (h.mem_iff.1 ha))
    | some b =>
      have hb : b ∈ l := h.mem_iff.2 (List.mem_of_find?_eq_some hl')
      rw [hu a ha b hb hpa (List.find?_some hl')]

/-- Two diagrams that differ only in the order of their edges, the first with its skeleton, have the
same strand that stops at a given end. -/
theorem StrandPerm.strandInto {d e : Diagram σ} (h : StrandPerm d e) (hd : d.HasSkeleton)
    (ε : End) : e.strandInto ε = d.strandInto ε := by
  unfold Diagram.strandInto
  refine (find?_eq_of_perm h.2.2.2.2.2.symm fun a ha b hb hpa hpb => ?_).symm
  exact eq_of_common_end hd.nodup_strandEnds ha hb (Or.inr (by simpa using hpa))
    (Or.inr (by simpa using hpb))

/-- Two diagrams that differ only in the order of their edges, the first with its skeleton, have the
same strand that starts at a given end. -/
theorem StrandPerm.strandFrom {d e : Diagram σ} (h : StrandPerm d e) (hd : d.HasSkeleton)
    (ε : End) : e.strandFrom ε = d.strandFrom ε := by
  unfold Diagram.strandFrom
  refine (find?_eq_of_perm h.2.2.2.2.2.symm fun a ha b hb hpa hpb => ?_).symm
  exact eq_of_common_end hd.nodup_strandEnds ha hb (Or.inl (by simpa using hpa))
    (Or.inl (by simpa using hpb))

/-- Gluing two tangle ends respects the order of the edges up to their order. -/
theorem StrandPerm.contract {d e : Diagram σ} (h : StrandPerm d e) (hd : d.HasSkeleton)
    (i j : ℕ) : StrandPerm (Diagram.contract i j d) (Diagram.contract i j e) := by
  have he := h.hasSkeleton hd
  have hout : ∀ ε, e.isOut ε = d.isOut ε := fun ε => by
    unfold isOut
    rw [h.strandInto hd]
  by_cases hc : i < d.ends ∧ j < d.ends ∧ i ≠ j ∧
      d.isOut (End.tangle i) ≠ d.isOut (End.tangle j)
  · obtain ⟨hi, hj, hij, ho⟩ := hc
    obtain ⟨a, b, x, y, hab, hx, hy, ha, hb⟩ := hd.exists_strands_of_isOut_ne hi hj ho
    have hst : e.starts.Perm d.starts := h.2.2.2.2.2.map _
    have hsp : e.stops.Perm d.stops := h.2.2.2.2.2.map _
    rw [contract_eq_ite hd hi hj hij ho hab hx hy ha hb,
      contract_eq_ite he (by rw [h.1]; exact hi) (by rw [h.1]; exact hj) hij
        (by rw [hout, hout]; exact ho) hab (by rw [h.strandInto hd]; exact hx)
        (by rw [h.strandFrom hd]; exact hy) (fun h' => ha (hst.mem_iff.1 h'))
        (fun h' => hb (hsp.mem_iff.1 h'))]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    by_cases hxy : x = y
    · rw [if_pos hxy, if_pos hxy]
      exact ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5],
        by simpa using (h6.erase x).map _⟩
    · rw [if_neg hxy, if_neg hxy]
      exact ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5],
        by simpa using ((h6.erase x).erase y).map _⟩
  · have hc' : ¬(i < e.ends ∧ j < e.ends ∧ i ≠ j ∧
        e.isOut (End.tangle i) ≠ e.isOut (End.tangle j)) := by
      rw [h.1, hout, hout]
      exact hc
    rw [contract_of_not hc, contract_of_not hc']
    exact h

/-- The gluing of the last `m` pairs of tangle ends takes diagrams that differ only in the order of
their edges, the first with its skeleton, to diagrams that differ only in the order of their edges.
-/
theorem StrandPerm.contractLast (n : ℕ) : ∀ (m : ℕ) {d e : Diagram σ},
    StrandPerm d e → d.HasSkeleton →
    StrandPerm (Diagram.contractLast n m d) (Diagram.contractLast n m e)
  | 0, _, _, h, _ => h
  | m + 1, _, _, h, hd => StrandPerm.contractLast n m (h.contract hd _ _) (hd.contract _ _)

/-- The disjoint union respects the order of the edges of its first part up to their order. -/
theorem StrandPerm.juxt_left {a a' : Diagram σ} (h : StrandPerm a a') (b : Diagram σ) :
    StrandPerm (juxt a b) (juxt a' b) := by
  obtain ⟨e, v, c, s, l, ch⟩ := a
  obtain ⟨e', v', c', s', l', ch'⟩ := a'
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  change e' = e at h1
  change v' = v at h2
  change c' = c at h3
  change ch' = ch at h4
  change l' = l at h5
  change s'.Perm s at h6
  subst h1 h2 h3 h4 h5
  exact ⟨rfl, rfl, rfl, rfl, rfl, h6.append_right _⟩

end Diagram

/-! ### A wiring diagram with its wires run backwards -/

/-- Turning the directions of all the ends of the inputs and of the output exchanges the boundary
points where a wire stops with those where a wire starts. -/
theorem wireStops_map_not (ins : List (List Bool)) (out : List Bool) :
    wireStops (ins.map (List.map not)) (out.map not) = (wireStops ins out).map not := by
  unfold wireStops
  rw [List.map_append, ← List.map_flatten]

/-- Turning the directions of all the ends of the inputs and of the output keeps the number of
boundary points. -/
theorem length_wireStops_map_not (ins : List (List Bool)) (out : List Bool) :
    (wireStops (ins.map (List.map not)) (out.map not)).length = (wireStops ins out).length := by
  rw [wireStops_map_not, List.length_map]

/-- After the directions of all the ends are turned, a wire stops at the boundary point `k` exactly
when a wire started there before. -/
theorem getElem_wireStops_map_not (ins : List (List Bool)) (out : List Bool) {k : ℕ}
    (hk : k < (wireStops (ins.map (List.map not)) (out.map not)).length) :
    (wireStops (ins.map (List.map not)) (out.map not))[k] =
      !(wireStops ins out)[k]'(by rwa [length_wireStops_map_not] at hk) := by
  rw [List.getElem_of_eq (wireStops_map_not ins out) hk, List.getElem_map]

namespace WiringDiagram

variable {ins : List (List Bool)} {out : List Bool}

/-- The wiring diagram with the same wires, each run backwards: its inputs and its output
have all their ends turned round. -/
def reverse (D : WiringDiagram ins out) :
    WiringDiagram (ins.map (List.map not)) (out.map not) where
  pair p := Fin.cast (length_wireStops_map_not ins out).symm
    (D.pair (Fin.cast (length_wireStops_map_not ins out) p))
  isPairing p := by
    refine ⟨?_, ?_⟩
    · apply Fin.ext
      have := congrArg Fin.val
        (D.isPairing (Fin.cast (length_wireStops_map_not ins out) p)).1
      simpa using this
    · have h := (D.isPairing (Fin.cast (length_wireStops_map_not ins out) p)).2
      have h1 := getElem_wireStops_map_not ins out p.2
      have h2 := getElem_wireStops_map_not ins out
        (Fin.cast (length_wireStops_map_not ins out).symm
          (D.pair (Fin.cast (length_wireStops_map_not ins out) p))).2
      simp only [Fin.getElem_fin, Fin.val_cast] at h h1 h2 ⊢
      rw [h1, h2, h]
  circles := D.circles

end WiringDiagram

namespace Diagram

variable {ins : List (List Bool)} {out : List Bool}

/-- The diagram of a wiring diagram with its wires run backwards is the reverse of the diagram
of the wiring diagram, with its edges listed in another order. -/
theorem strandPerm_ofWiring_reverse (D : WiringDiagram ins out) :
    StrandPerm (ofWiring D : Diagram Bool).reverseAll (ofWiring D.reverse) := by
  have hN := length_wireStops_map_not ins out
  refine ⟨hN, rfl, rfl, rfl, ?_, ?_⟩
  · show List.replicate D.reverse.circles [] = (List.replicate D.circles []).map List.reverse
    rw [List.map_replicate]
    rfl
  · show (D.reverse.starts.map fun p =>
        (End.tangle p.1, ([] : List Mark), End.tangle (D.reverse.pair p).1)).Perm
      ((D.starts.map fun p =>
        (End.tangle p.1, ([] : List Mark), End.tangle (D.pair p).1)).map revStrand)
    have hinj : Function.Injective D.pair := fun a b hab => by
      rw [← (D.isPairing a).1, hab, (D.isPairing b).1]
    have hperm : (D.reverse.starts.map (Fin.cast hN)).Perm (D.starts.map D.pair) := by
      refine (List.perm_ext_iff_of_nodup
        (((List.nodup_finRange _).filter _).map (Fin.cast_injective hN))
        (((List.nodup_finRange _).filter _).map hinj)).2 fun q => ?_
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true']
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨D.pair (Fin.cast hN p), ?_, (D.isPairing _).1⟩
        have h1 := getElem_wireStops_map_not ins out p.2
        have h2 := (D.isPairing (Fin.cast hN p)).2
        simp only [Fin.getElem_fin, Fin.val_cast] at hp h1 h2 ⊢
        rw [h2, ← h1, hp]
      · rintro ⟨p, hp, rfl⟩
        refine ⟨Fin.cast hN.symm (D.pair p), ?_, Fin.ext rfl⟩
        have h1 := getElem_wireStops_map_not ins out (Fin.cast hN.symm (D.pair p)).2
        have h2 := (D.isPairing p).2
        simp only [Fin.getElem_fin, Fin.val_cast] at hp h1 h2 ⊢
        rw [h1, h2, hp]
        rfl
    have e1 : (D.reverse.starts.map fun p =>
        (End.tangle p.1, ([] : List Mark), End.tangle (D.reverse.pair p).1)) =
        (D.reverse.starts.map (Fin.cast hN)).map fun q =>
          (End.tangle q.1, [], End.tangle (D.pair q).1) := by
      rw [List.map_map]
      rfl
    have e2 : ((D.starts.map fun p =>
        (End.tangle p.1, ([] : List Mark), End.tangle (D.pair p).1)).map revStrand) =
        (D.starts.map D.pair).map fun q => (End.tangle q.1, [], End.tangle (D.pair q).1) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp, revStrand, List.reverse_nil, (D.isPairing p).1]
    rw [e1, e2]
    exact hperm.map _

/-- The reverse of the value of a wiring diagram on a valid diagram is the value of the wiring
diagram with its wires run backwards on the reverse of the diagram, with its edges listed in
another order. -/
theorem strandPerm_reverseAll_rewire {a : Diagram Bool} (ha : a.Valid)
    (D : WiringDiagram ins out) :
    StrandPerm (rewire D a).reverseAll (rewire D.reverse a.reverseAll) := by
  have hb : a.reverseAll.boundary = (ins.map (List.map not)).flatten ↔
      a.boundary = ins.flatten := by
    rw [boundary_reverseAll ha.1, ← List.map_flatten]
    exact (List.map_injective_iff.2 fun _ _ h' => Bool.not_inj h').eq_iff
  unfold rewire
  by_cases h : a.boundary = ins.flatten
  · rw [if_pos h, if_pos (hb.2 h), reverseAll_contractLast _ _ ((valid_ofWiring D).juxt ha).1,
      reverseAll_juxt]
    have e1 : (out.map not).length = out.length := List.length_map _
    have e2 : (ins.map (List.map not)).flatten.length = ins.flatten.length := by
      rw [← List.map_flatten, List.length_map]
    rw [e1, e2]
    refine StrandPerm.contractLast _ _ ((strandPerm_ofWiring_reverse D).juxt_left _) ?_
    rw [← reverseAll_juxt]
    exact (hasSkeleton_reverseAll _).2 ((valid_ofWiring D).juxt ha).1
  · rw [if_neg h, if_neg fun h' => h (hb.1 h')]
    exact StrandPerm.refl _

end Diagram

/-- The reverse of the value of a wiring diagram on a valid diagram is congruent, as a
w-tangled foam, to the value of the wiring diagram with its wires run backwards on the
reverse of the diagram. -/
theorem cong_reverseAll_rewire {a : Diagram Bool} (ha : a.Valid) {ins : List (List Bool)}
    {out : List Bool} (D : WiringDiagram ins out) :
    Cong WRel foamAux (rewire D a).reverseAll (rewire D.reverse a.reverseAll) :=
  Cong.of _ _ (Or.inl ⟨(valid_reverseAll _).2 (ha.rewire D),
    ((valid_reverseAll a).2 ha).rewire D.reverse,
    Or.inl (strandPerm_reverseAll_rewire ha D).same⟩)

/-- A family of diagrams that contains, up to congruence, the reverse of each of its members
generates, by disjoint unions and wiring diagrams, a set of diagrams with the same property:
the reverse of a generated diagram is congruent to a generated diagram. -/
theorem Generated.exists_cong_reverseAll {γ : Type} {G : γ → Diagram Bool}
    (hrev : ∀ g, ∃ d', Generated G (fun i : Empty => i.elim) d' ∧
      Cong WRel foamAux d' (G g).reverseAll)
    {d : Diagram Bool} (h : Generated G (fun i : Empty => i.elim) d) :
    ∃ d', Generated G (fun i : Empty => i.elim) d' ∧ Cong WRel foamAux d' d.reverseAll := by
  refine h (fun d => ∃ d', Generated G (fun i : Empty => i.elim) d' ∧
    Cong WRel foamAux d' d.reverseAll) hrev
    ⟨empty, fun _ _ he _ _ _ => he, Cong.refl _ _ _⟩ ?_ ?_ (fun i => i.elim)
  · rintro a b ⟨a', ha, ha'⟩ ⟨b', hb, hb'⟩
    refine ⟨_, ha.juxt hb, ?_⟩
    rw [reverseAll_properJuxt]
    exact Cong.juxt _ _ ha' hb'
  · rintro ins out D a ⟨a', ha, ha'⟩
    refine ⟨_, ha.rewire D.reverse, Cong.trans _ _ (Cong.rewire _ _ D.reverse ha') ?_⟩
    have hv := valid_proper a
    rw [← properOp_proper (Diagram.rewire D) a, properOp_of_valid hv (hv.rewire D),
      ← properOp_proper (Diagram.rewire D.reverse) a.reverseAll, ← reverseAll_proper,
      properOp_of_valid ((valid_reverseAll _).2 hv) (((valid_reverseAll _).2 hv).rewire _)]
    exact Cong.symm _ _ (cong_reverseAll_rewire hv D)

/-- A family of diagrams that contains, up to congruence, the wenjugate of each of its members
generates, by disjoint unions and wiring diagrams, a set of diagrams with the same property:
the wenjugate of a generated diagram is congruent to a generated diagram. -/
theorem Generated.exists_cong_wenjugate_of {γ : Type} {G : γ → Diagram Bool}
    (hwen : ∀ g, ∃ d', Generated G (fun i : Empty => i.elim) d' ∧
      Cong WRel foamAux d' (wenjugate (G g)))
    {d : Diagram Bool} (h : Generated G (fun i : Empty => i.elim) d) :
    ∃ d', Generated G (fun i : Empty => i.elim) d' ∧ Cong WRel foamAux d' (wenjugate d) := by
  refine h (fun d => ∃ d', Generated G (fun i : Empty => i.elim) d' ∧
    Cong WRel foamAux d' (wenjugate d)) hwen
    ⟨empty, fun _ _ he _ _ _ => he, Cong.refl _ _ _⟩ ?_ ?_ (fun i => i.elim)
  · rintro a b ⟨a', ha, ha'⟩ ⟨b', hb, hb'⟩
    refine ⟨_, ha.juxt hb, ?_⟩
    rw [wenjugate_properJuxt]
    exact Cong.juxt _ _ ha' hb'
  · rintro ins out D a ⟨a', ha, ha'⟩
    refine ⟨_, ha.rewire D, ?_⟩
    rw [wenjugate_properOp (fun d _ => wenjugate_rewire D d)]
    exact Cong.rewire _ _ D ha'

/-- A family of diagrams that contains, up to congruence, the reverse and the wenjugate of
each of its members: the wenjugate of the reverse of a generated diagram is congruent to a
generated diagram. -/
theorem Generated.exists_cong_wenjugate_reverseAll {γ : Type} {G : γ → Diagram Bool}
    (hrev : ∀ g, ∃ d', Generated G (fun i : Empty => i.elim) d' ∧
      Cong WRel foamAux d' (G g).reverseAll)
    (hwen : ∀ g, ∃ d', Generated G (fun i : Empty => i.elim) d' ∧
      Cong WRel foamAux d' (wenjugate (G g)))
    {d : Diagram Bool} (h : Generated G (fun i : Empty => i.elim) d) :
    ∃ d', Generated G (fun i : Empty => i.elim) d' ∧
      Cong WRel foamAux d' (wenjugate d.reverseAll) := by
  obtain ⟨d₁, h₁, c₁⟩ := h.exists_cong_reverseAll hrev
  obtain ⟨d₂, h₂, c₂⟩ := h₁.exists_cong_wenjugate_of hwen
  exact ⟨d₂, h₂, Cong.trans _ _ c₂ c₁.wenjugate⟩

end WFoamB
