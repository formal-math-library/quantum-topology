import Canon.Lemmas.WFoam.ReverseAll

/-!
# Gluing two tangle ends joins two edges

Gluing two tangle ends of a diagram (`WFoamB.Diagram.contract`) at which one edge stops and
another one starts replaces the two edges by one, whose word is the word of the first followed
by the word of the second (`WFoamB.Diagram.contract_eq_join`,
`WFoamB.Diagram.strandPerm_contract_of_perm`); the other tangle ends are renumbered, and
`WFoamB.Diagram.glueEnd_tangle_of_lt` and `WFoamB.Diagram.glueEnd_tangle_of_between` say how.
This is the single step of the action of a wiring diagram (`WFoamB.Diagram.rewire`), which
glues the ends of its wires to the ends of a diagram one pair after the other.
-/

namespace WFoamB

namespace Diagram

variable {σ : Type} {d e f : Diagram σ}

/-- Differing only in the order of the edges is a symmetric relation. -/
theorem StrandPerm.symm (h : StrandPerm d e) : StrandPerm e d :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm⟩

/-- Differing only in the order of the edges is a transitive relation. -/
theorem StrandPerm.trans (h : StrandPerm d e) (h' : StrandPerm e f) : StrandPerm d f :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1,
    h'.2.2.2.2.1.trans h.2.2.2.2.1, h'.2.2.2.2.2.trans h.2.2.2.2.2⟩

/-- Diagrams that differ only in the order of their edges are valid together. -/
theorem StrandPerm.valid (h : StrandPerm d e) (hd : d.Valid) : e.Valid := by
  refine ⟨h.hasSkeleton hd.1, ?_⟩
  have hm : e.marks.Perm d.marks := by
    unfold marks words
    rw [h.2.2.2.2.1]
    exact ((h.2.2.2.2.2.map _).append_right _).flatten
  have h2 := hd.2
  rw [← h.2.2.2.1] at h2
  exact (hm.filter _).trans h2

/-- An edge with its two ends renamed by `φ`. -/
def relS (φ : End → End) (s : Strand) : Strand :=
  (φ s.1, s.2.1, φ s.2.2)

/-- Renaming the ends of the edges of a diagram, in terms of the edges. -/
theorem mapEnds_eq (φ : End → End) (d : Diagram σ) :
    d.mapEnds φ = d.setStrands (d.strands.map (relS φ)) :=
  rfl

/-- In a diagram with its skeleton, the edge that stops at an end is the edge found there. -/
theorem strandInto_eq_of_mem (hd : d.HasSkeleton) {x : Strand} (hx : x ∈ d.strands) :
    d.strandInto x.2.2 = some x := by
  unfold strandInto
  cases hf : d.strands.find? (fun s => s.2.2 = x.2.2) with
  | none =>
    have h := List.find?_eq_none.1 hf x hx
    simp at h
  | some z =>
    have hz : z ∈ d.strands := List.mem_of_find?_eq_some hf
    have hze : z.2.2 = x.2.2 := by simpa using List.find?_some hf
    rw [eq_of_common_end hd.nodup_strandEnds hz hx (Or.inr hze) (Or.inr rfl)]

/-- In a diagram with its skeleton, the edge that starts at an end is the edge found there. -/
theorem strandFrom_eq_of_mem (hd : d.HasSkeleton) {y : Strand} (hy : y ∈ d.strands) :
    d.strandFrom y.1 = some y := by
  unfold strandFrom
  cases hf : d.strands.find? (fun s => s.1 = y.1) with
  | none =>
    have h := List.find?_eq_none.1 hf y hy
    simp at h
  | some z =>
    have hz : z ∈ d.strands := List.mem_of_find?_eq_some hf
    have hze : z.1 = y.1 := by simpa using List.find?_some hf
    rw [eq_of_common_end hd.nodup_strandEnds hz hy (Or.inl hze) (Or.inl rfl)]

/-- Gluing two tangle ends of a diagram with its skeleton, at one of which the edge `x` stops
and at the other of which a different edge `y` starts: the two edges are replaced by one edge,
with the word of `x` followed by the word of `y`, and the ends are renamed by `glueEnd`. -/
theorem contract_eq_join (hd : d.HasSkeleton) {i j a b : ℕ} {x y : Strand} (hi : i < d.ends)
    (hj : j < d.ends) (hij : i ≠ j) (hab : (a = i ∧ b = j) ∨ (a = j ∧ b = i))
    (hx : x ∈ d.strands) (hy : y ∈ d.strands) (hxy : x ≠ y) (hxa : x.2.2 = End.tangle a)
    (hyb : y.1 = End.tangle b) :
    contract i j d = mk (d.ends - 2) d.vertices d.caps
      ((glueEnd i j x.1, x.2.1 ++ y.2.1, glueEnd i j y.2.2) ::
        ((d.strands.erase x).erase y).map fun s => (glueEnd i j s.1, s.2.1, glueEnd i j s.2.2))
      d.loops d.chords := by
  have ha : a < d.ends := by rcases hab with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
  have hb : b < d.ends := by rcases hab with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
  have h1 : End.tangle a ∈ d.stops := List.mem_map.2 ⟨x, hx, hxa⟩
  have h2 : End.tangle b ∈ d.starts := List.mem_map.2 ⟨y, hy, hyb⟩
  have h3 : End.tangle a ∉ d.starts := fun h => (hd.mem_starts_iff ha).1 h h1
  have h4 : End.tangle b ∉ d.stops := (hd.mem_starts_iff hb).1 h2
  have hoa : d.isOut (End.tangle a) = true := isOut_iff.2 h1
  have hob : ¬d.isOut (End.tangle b) = true := fun h => h4 (isOut_iff.1 h)
  have hout : d.isOut (End.tangle i) ≠ d.isOut (End.tangle j) := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun h => hob (h ▸ hoa)
    · exact fun h => hob (h.symm ▸ hoa)
  have hx' : d.strandInto (End.tangle a) = some x := hxa ▸ strandInto_eq_of_mem hd hx
  have hy' : d.strandFrom (End.tangle b) = some y := hyb ▸ strandFrom_eq_of_mem hd hy
  rw [contract_eq_ite hd hi hj hij hout hab hx' hy' h3 h4, if_neg hxy]

/-- Gluing two tangle ends of a diagram with its skeleton whose edges are, in some order, an
edge `x` that stops at one of the two ends, a different edge `y` that starts at the other one,
and the edges of a list `L`: the result has, in some order, the edge made of `x` and `y` and
the edges of `L`, with their ends renamed by `glueEnd`. -/
theorem strandPerm_contract_of_perm (hd : d.HasSkeleton) {i j a b : ℕ} {x y : Strand}
    {L : List Strand} (hi : i < d.ends) (hj : j < d.ends) (hij : i ≠ j)
    (hab : (a = i ∧ b = j) ∨ (a = j ∧ b = i)) (hp : d.strands.Perm (x :: y :: L))
    (hxy : x ≠ y) (hxa : x.2.2 = End.tangle a) (hyb : y.1 = End.tangle b) :
    StrandPerm (mk (d.ends - 2) d.vertices d.caps
      (((x.1, x.2.1 ++ y.2.1, y.2.2) :: L).map (relS (glueEnd i j))) d.loops d.chords)
      (contract i j d) := by
  have hx : x ∈ d.strands := hp.symm.subset List.mem_cons_self
  have hy : y ∈ d.strands := hp.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [contract_eq_join hd hi hj hij hab hx hy hxy hxa hyb]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  have h1 : ((d.strands.erase x).erase y).Perm L := by
    have h2 := (hp.erase x).erase y
    rwa [List.erase_cons_head, List.erase_cons_head] at h2
  exact List.Perm.cons _ (h1.map _)

/-- Gluing the tangle ends `i` and `j` does not rename a tangle end with a smaller number. -/
theorem glueEnd_tangle_of_lt {i j l : ℕ} (hi : l < i) (hj : l < j) :
    glueEnd i j (End.tangle l) = End.tangle l := by
  have h1 : (if l = j then i else l) = l := if_neg (by omega)
  have h2 : shiftDown [i, j] l = l := by
    unfold shiftDown
    have h3 : [i, j].filter (fun r => decide (r < l)) = [] := by
      simp only [List.filter_cons, List.filter_nil]
      rw [if_neg (by simp; omega), if_neg (by simp; omega)]
    rw [h3]
    rfl
  change End.tangle (shiftDown [i, j] (if l = j then i else l)) = _
  rw [h1, h2]

/-- Gluing the tangle ends `i` and `j` lowers by one the number of a tangle end between the
two. -/
theorem glueEnd_tangle_of_between {i j l : ℕ} (hi : i < l) (hj : l < j) :
    glueEnd i j (End.tangle l) = End.tangle (l - 1) := by
  have h1 : (if l = j then i else l) = l := if_neg (by omega)
  have h2 : shiftDown [i, j] l = l - 1 := by
    unfold shiftDown
    have h3 : [i, j].filter (fun r => decide (r < l)) = [i] := by
      simp only [List.filter_cons, List.filter_nil]
      rw [if_pos (by simp; omega), if_neg (by simp; omega)]
    rw [h3]
    rfl
  change End.tangle (shiftDown [i, j] (if l = j then i else l)) = _
  rw [h1, h2]

end Diagram

end WFoamB
