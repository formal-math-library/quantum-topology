import Canon.Lemmas.WFoam.OnPart
import Canon.Lemmas.WFoam.WireGlue

/-!
# Renumbering tangle ends and joining edges of arrow diagrams

Three ways to get new arrow diagrams on their own skeleta (`WFoamB.ArrowSpace.OnPart`) from
valid ones, each through a wiring diagram whose action is known: renumbering the tangle ends
by a permutation (`WFoamB.ArrowSpace.OnPart.mapEnds`), taking the disjoint union of two
diagrams (`WFoamB.ArrowSpace.OnPart.juxt`), and joining the edge that stops at the last
tangle end but one to the edge that starts at the last tangle end
(`WFoamB.ArrowSpace.OnPart.glueLast`).
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {σ : Type}

/-- The directions of the tangle ends of a disjoint union: those of the first diagram, then
those of the second. -/
theorem boundary_juxt {a b : Diagram σ} (ha : a.HasSkeleton) :
    (juxt a b).boundary = a.boundary ++ b.boundary := by
  have hstops : (juxt a b).stops = a.stops ++ b.stops.map
      (End.map (· + a.ends) (· + a.vertices.length) (· + a.caps)) := by
    change (a.strands ++ b.strands.map _).map _ = a.strands.map _ ++ (b.strands.map _).map _
    rw [List.map_append, List.map_map, List.map_map]
    rfl
  change (List.range (a.ends + b.ends)).map (fun i => (juxt a b).isOut (End.tangle i)) = _
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    rw [Bool.eq_iff_iff, isOut_iff, isOut_iff, hstops, List.mem_append]
    refine ⟨fun h => h.resolve_right fun h' => ?_, Or.inl⟩
    obtain ⟨ε, -, hε⟩ := List.mem_map.1 h'
    have hi' := List.mem_range.1 hi
    rcases ε with l | ⟨v, k⟩ | c
    · have := Sum.inl.inj hε
      change l + a.ends = i at this
      omega
    · cases hε
    · cases hε
  · refine List.map_congr_left fun j _ => ?_
    change (juxt a b).isOut (End.tangle (a.ends + j)) = b.isOut (End.tangle j)
    rw [Bool.eq_iff_iff, isOut_iff, isOut_iff, hstops, List.mem_append]
    constructor
    · rintro (h | h)
      · obtain ⟨s, hs, hse⟩ := List.mem_map.1 h
        have := ha.lt_ends_of_mem hs (Or.inr hse)
        omega
      · obtain ⟨ε, hε, hεe⟩ := List.mem_map.1 h
        rcases ε with l | ⟨v, k⟩ | c
        · have := Sum.inl.inj hεe
          change l + a.ends = a.ends + j at this
          have hl : l = j := by omega
          rw [← hl]
          exact hε
        · cases hεe
        · cases hεe
    · intro h
      refine Or.inr (List.mem_map.2 ⟨End.tangle j, h, ?_⟩)
      exact congrArg End.tangle (Nat.add_comm j a.ends)

end Diagram

namespace ArrowSpace

variable {K : Type*} [Field K] {o : Bool}

/-- **Renumbering the tangle ends.** A valid arrow diagram on its own skeleton stays one when
its tangle ends are renumbered by a permutation `π` of their numbers, with inverse `π'`. -/
theorem OnPart.mapEnds {d : Diagram Unit} {m : ℕ} (h : OnPart K o d m) (hd : d.Valid)
    {π π' : ℕ → ℕ} (h1 : ∀ k < d.ends, π k < d.ends) (h2 : ∀ k < d.ends, π' k < d.ends)
    (h3 : ∀ k < d.ends, π' (π k) = k) (h4 : ∀ k < d.ends, π (π' k) = k) :
    (d.mapEnds (End.map π id id)).Valid ∧ OnPart K o (d.mapEnds (End.map π id id)) m := by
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
  exact ⟨hsp.symm.valid hv, (h.rewire_one _ hd).of_strandPerm hv hsp.symm⟩

/-- The disjoint union of two valid arrow diagrams on their own skeleta is an arrow diagram
on its own skeleton, and the numbers of arrows add up. -/
theorem OnPart.juxt {x y : Diagram Unit} {p q : ℕ} (hx : OnPart K o x p) (hy : OnPart K o y q)
    (hxv : x.Valid) (hyv : y.Valid) : OnPart K o (Diagram.juxt x y) (p + q) := by
  have hfl : [x.boundary, y.boundary].flatten = (Diagram.juxt x y).boundary := by
    rw [List.flatten_cons, List.flatten_cons, List.flatten_nil, List.append_nil,
      boundary_juxt hxv.1]
  have hR : IsRenumbering [x.boundary, y.boundary] (Diagram.juxt x y).boundary id id :=
    ⟨by rw [hfl], fun k hk => hk, fun k hk => hk, fun _ _ => rfl, fun _ _ => rfl,
      fun k _ => by rw [hfl]; rfl⟩
  have hv := hxv.juxt hyv
  have hsp := strandPerm_rewire_passWiring hR hv hfl.symm
  have he : (Diagram.juxt x y).mapEnds (End.map id id id) = Diagram.juxt x y := by
    rw [mapEnds_eq]
    have h1 : (Diagram.juxt x y).strands.map (relS (End.map id id id)) =
        (Diagram.juxt x y).strands := by
      rw [List.map_congr_left fun s _ => show relS (End.map id id id) s = s by
        change (End.map id id id s.1, s.2.1, End.map id id id s.2.2) = s
        rw [End.map_id_id_id, End.map_id_id_id], List.map_id']
    rw [h1]
    rfl
  rw [he] at hsp
  exact (hx.rewire_two _ hy hxv hyv).of_strandPerm (hv.rewire _) hsp.symm

/-- **Joining two edges at the last two tangle ends.** In a valid arrow diagram on its own
skeleton whose edge `U` stops at the last tangle end but one and whose edge `V` starts at the
last tangle end, joining the two edges gives a valid arrow diagram on its own skeleton. -/
theorem OnPart.glueLast {d : Diagram Unit} {m n : ℕ} (h : OnPart K o d m) (hd : d.Valid)
    (hends : d.ends = n + 2) {U V : Strand} {A : List Strand}
    (hp : d.strands.Perm (U :: V :: A)) (hU : U.2.2 = End.tangle n)
    (hV : V.1 = End.tangle (n + 1)) :
    (Diagram.mk n d.vertices d.caps ((U.1, U.2.1 ++ V.2.1, V.2.2) :: A) d.loops
        d.chords).Valid ∧
      OnPart K o (Diagram.mk n d.vertices d.caps ((U.1, U.2.1 ++ V.2.1, V.2.2) :: A) d.loops
        d.chords) m := by
  have hsk : d.HasSkeleton := hd.1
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
  have hUm : U ∈ d.strands := hp.symm.subset List.mem_cons_self
  have hVm : V ∈ d.strands := hp.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  have hG : IsGlueLast [d.boundary] out := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hfl, length_boundary, hends]
    · rw [hfl]
      exact hout
    · rw [hfl, getD_boundary (by omega)]
      exact isOut_iff.2 (List.mem_map.2 ⟨U, hUm, hU⟩)
    · rw [hfl, getD_boundary (by omega)]
      have h1 : End.tangle (out.length + 1) ∈ d.starts := List.mem_map.2 ⟨V, hVm, hV⟩
      have h2 := (hsk.mem_starts_iff (by omega)).1 h1
      cases ho : d.isOut (End.tangle (out.length + 1))
      · rfl
      · exact absurd (isOut_iff.1 ho) h2
  have hsp := strandPerm_rewire_glueLastWiring hG hd hfl.symm hp hU hV
  have hv := hd.rewire (glueLastWiring _ _ hG)
  exact ⟨hsp.symm.valid hv, (h.rewire_one _ hd).of_strandPerm hv hsp.symm⟩

end ArrowSpace

end WFoamB
