import Canon.Lemmas.WFoam.WenParityOps
import Canon.Lemmas.WFoam.WireGlue

/-!
# Gluing an edge onto the last two tangle ends renames an end

When one of the two edges joined by gluing the last two tangle ends is regarded as a piece of
wire, the gluing puts its marks next to the other end of the joined edge and renames that end to
the far end of the piece.

## Main results

* `WFoamB.Diagram.strandPerm_glueLast_start`: a piece that starts at the last end.
* `WFoamB.Diagram.strandPerm_glueLast_stop`: a piece that stops at the last end but one.
* `WFoamB.Diagram.boundary_rewire_glueLast`: the other ends keep their directions.
-/

namespace WFoamB.Diagram

variable {σ : Type} {ins : List (List Bool)} {out : List Bool}

/-- Changes to the edges at one end leave a list without such edges alone. -/
theorem map_ite_eq_self {α : Type*} {p : α → Prop} [DecidablePred p] {f : α → α} {L : List α}
    (h : ∀ s ∈ L, ¬ p s) : L.map (fun s => if p s then f s else s) = L :=
  (List.map_congr_left fun s hs => if_neg (h s hs)).trans (List.map_id' L)

/-- **Gluing two edges at the last two ends** keeps the directions of the other ends. -/
theorem boundary_rewire_glueLast (h : IsGlueLast ins out) {d : Diagram σ} (hd : d.Valid)
    (hb : d.boundary = ins.flatten) {U V : Strand} {A : List Strand}
    (hp : d.strands.Perm (U :: V :: A)) (hU : U.2.2 = End.tangle out.length)
    (hV : V.1 = End.tangle (out.length + 1)) :
    (rewire (glueLastWiring ins out h) d).boundary = out := by
  have hs := strandPerm_rewire_glueLastWiring h hd hb hp hU hV
  have hends : d.ends = out.length + 2 := by rw [← length_boundary, hb, h.1]
  have he : (rewire (glueLastWiring ins out h) d).ends = out.length := hs.1
  refine List.ext_getElem (by rw [length_boundary, he]) fun i h1 h2 => ?_
  rw [← List.getD_eq_getElem _ false h1, getD_boundary (he ▸ h2),
    ← List.getD_eq_getElem _ false h2, h.2.1 i h2, ← hb, getD_boundary (by omega)]
  rw [Bool.eq_iff_iff, isOut_iff, isOut_iff,
    show d.stops = d.strands.map fun s => s.2.2 from rfl,
    (hp.map fun s : Strand => s.2.2).mem_iff,
    show (rewire (glueLastWiring ins out h) d).stops =
      (rewire (glueLastWiring ins out h) d).strands.map fun s => s.2.2 from rfl,
    ((hs.2.2.2.2.2).map fun s : Strand => s.2.2).mem_iff]
  simp only [strands_mk, List.map_cons, List.mem_cons, hU]
  exact ⟨Or.inr, fun e => e.resolve_left fun e' => by
    have := Sum.inl.inj e'
    omega⟩

/-- **A piece starting at the last end**: the edge that stops at the end before takes over its
marks and its far end. -/
theorem strandPerm_glueLast_start (h : IsGlueLast ins out) {d : Diagram σ} (hd : d.Valid)
    (hb : d.boundary = ins.flatten) {V : Strand} {R : List Strand}
    (hp : d.strands.Perm (V :: R)) (hV : V.1 = End.tangle (out.length + 1))
    (hV' : V.2.2 ≠ End.tangle out.length) :
    StrandPerm (mk out.length d.vertices d.caps
      (R.map fun s => if s.2.2 = End.tangle out.length then (s.1, s.2.1 ++ V.2.1, V.2.2) else s)
      d.loops d.chords) (rewire (glueLastWiring ins out h) d) ∧
      (rewire (glueLastWiring ins out h) d).boundary = out := by
  have hm : out.length < d.ends := by
    have := length_boundary d
    rw [hb, h.1] at this
    omega
  have ho : d.isOut (End.tangle out.length) = true := by
    rw [← getD_boundary hm, hb]
    exact h.2.2.1
  obtain ⟨U, hU, hUe⟩ := List.mem_map.1 (isOut_iff.1 ho)
  have hUR : U ∈ R := (List.mem_cons.1 (hp.subset hU)).resolve_left fun e => hV' (e ▸ hUe)
  have hR : R.Perm (U :: R.erase U) := List.perm_cons_erase hUR
  have hpU : d.strands.Perm (U :: V :: R.erase U) :=
    hp.trans ((hR.cons V).trans (List.Perm.swap U V _))
  have hnt := ((hpU.map fun s : Strand => s.2.2).nodup_iff).1 (HasSkeleton.nodup_stops hd.1)
  rw [List.map_cons, List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnt
  have hs := strandPerm_rewire_glueLastWiring h hd hb hpU hUe hV
  refine ⟨StrandPerm.trans ?_ hs, boundary_rewire_glueLast h hd hb hpU hUe hV⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp only [strands_mk]
  refine List.Perm.symm (List.Perm.trans (hR.map _) ?_)
  rw [List.map_cons, if_pos hUe]
  refine List.Perm.cons _ (List.Perm.of_eq ?_)
  rw [map_ite_eq_self fun s hs (e : s.2.2 = End.tangle out.length) =>
    hnt.1.2 (List.mem_map.2 ⟨s, hs, e.trans hUe.symm⟩)]

/-- **A piece stopping at the last end but one**: the edge that starts at the last end takes
over its marks and its far end. -/
theorem strandPerm_glueLast_stop (h : IsGlueLast ins out) {d : Diagram σ} (hd : d.Valid)
    (hb : d.boundary = ins.flatten) {U : Strand} {R : List Strand}
    (hp : d.strands.Perm (U :: R)) (hU : U.2.2 = End.tangle out.length)
    (hU' : U.1 ≠ End.tangle (out.length + 1)) :
    StrandPerm (mk out.length d.vertices d.caps
      (R.map fun s => if s.1 = End.tangle (out.length + 1) then (U.1, U.2.1 ++ s.2.1, s.2.2)
        else s)
      d.loops d.chords) (rewire (glueLastWiring ins out h) d) ∧
      (rewire (glueLastWiring ins out h) d).boundary = out := by
  have hm : out.length + 1 < d.ends := by
    have := length_boundary d
    rw [hb, h.1] at this
    omega
  have ho : d.isOut (End.tangle (out.length + 1)) = false := by
    rw [← getD_boundary hm, hb]
    exact h.2.2.2
  have hst : End.tangle (out.length + 1) ∈ d.starts := by
    by_contra hn
    obtain ⟨s, hs, hse⟩ := List.mem_flatMap.1
      (hd.1.symm.subset (mem_skeletonEnds_tangle hm))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hse
    rcases hse with hse | hse
    · exact hn (List.mem_map.2 ⟨s, hs, hse.symm⟩)
    · rw [isOut_iff.2 (List.mem_map.2 ⟨s, hs, hse.symm⟩)] at ho
      cases ho
  obtain ⟨V, hV, hVe⟩ := List.mem_map.1 hst
  have hVR : V ∈ R := (List.mem_cons.1 (hp.subset hV)).resolve_left fun e => hU' (e ▸ hVe)
  have hR : R.Perm (V :: R.erase V) := List.perm_cons_erase hVR
  have hpV : d.strands.Perm (U :: V :: R.erase V) := hp.trans (hR.cons U)
  have hns := ((hpV.map fun s : Strand => s.1).nodup_iff).1 (HasSkeleton.nodup_starts hd.1)
  rw [List.map_cons, List.map_cons, List.nodup_cons, List.nodup_cons] at hns
  have hs := strandPerm_rewire_glueLastWiring h hd hb hpV hU hVe
  refine ⟨StrandPerm.trans ?_ hs, boundary_rewire_glueLast h hd hb hpV hU hVe⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp only [strands_mk]
  refine List.Perm.symm (List.Perm.trans (hR.map _) ?_)
  rw [List.map_cons, if_pos hVe]
  refine List.Perm.cons _ (List.Perm.of_eq ?_)
  rw [map_ite_eq_self fun s hs (e : s.1 = End.tangle (out.length + 1)) =>
    hns.2.1 (List.mem_map.2 ⟨s, hs, e.trans hVe.symm⟩)]

end WFoamB.Diagram
