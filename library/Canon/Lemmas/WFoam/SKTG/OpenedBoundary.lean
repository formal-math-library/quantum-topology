import Canon.Lemmas.WFoam.SKTG.Slide
import Canon.Lemmas.WFoam.SKTG.OpenedSwitch

/-!
# The boundary relation for a piece with the closed components cut open

Close a diagram next to a piece whose last ends come in pairs that remain pairs of the result.
With arrow ends sliding across the pairs, the values of an arrow end at the boundary of the
piece, summed over the directions of the arrows of the piece, cancel at each pair; so those at
the first ends of the piece add up to zero.

## Main results

* `WFoamB.ArrowSpace.toOpened_flipSum_boundary`: the relation.
-/

namespace WFoamB.ArrowSpace

open Diagram SKTG ArrowFlow ChordRel

variable {K : Type*} [Field K] {P : Closing} {A b Q : Diagram Unit} {m : Mark}

/-- Summed over directions, an arrow end slides across a pair of a closing step's result. -/
theorem toOpened_flipSum_slide {B : Finset ℕ} {C : Diagram Unit} (hP : P.Ready C) (hQ : Q.Valid)
    (hQw : Q.WenFree) (hm : m ∈ Q.marks) (hB : ∀ T ∈ B.powerset, flipMark T m = m)
    (hQC : Q.bindMarks (rmF m) = P.finish C) {x y : End} (hx : P.Stays x C) (hy : P.Stays y C)
    (hxC : x ∈ C.stops ∧ x ∉ C.starts) (hyC : y ∈ C.starts ∧ y ∉ C.stops) {k : ℕ}
    (hkx : P.ren x = End.tangle k) (hky : P.ren y = End.tangle (k + 1)) (h0 : 0 < k)
    (hk : k + 2 ≤ P.ends) (he : Even (P.ends - k)) :
    toOpened K (flipSum K true B (P.finish (appendAt x m C))) =
      toOpened K (flipSum K true B (P.finish (prependAt y m C))) := by
  have hw : m ≠ Mark.wen := fun e => hQw (e ▸ hm)
  have hn : Q.ends = P.ends := congrArg Diagram.ends hQC
  have hout : ∀ e, Q.isOut e = (P.finish C).isOut e := fun e => by
    rw [← hQC, bindMarks_eq_reword, isOut_reword]
  have h1 : Q.isOut (End.tangle k) = true := by
    rw [hout, ← hkx, Closing.isOut_finish hP hx]
    exact isOut_iff.2 hxC.1
  have h2 : Q.isOut (End.tangle (k + 1)) = false := by
    rw [hout, ← hky, Closing.isOut_finish hP hy, Bool.eq_false_iff]
    exact fun h => hyC.2 (isOut_iff.1 h)
  rw [← insertAt_eq_appendAt hxC.2, ← insertAt_eq_prependAt hyC.2,
    Closing.finish_insertAt hP hx (fun h => absurd h hxC.2),
    Closing.finish_insertAt hP hy (fun _ => hyC.2), hkx, hky, ← hQC]
  have hv : ∀ i < Q.ends, (Diagram.insertAt (End.tangle i) m (Q.bindMarks (rmF m))).Valid := by
    intro i hi
    obtain ⟨s, hs, he⟩ := List.mem_flatMap.1
      (hQ.1.symm.subset (mem_skeletonEnds_tangle hi))
    exact valid_insertAt_rmF hQ hw hm ⟨s, hs, by simpa [eq_comm] using he⟩
  unfold flipSum
  rw [if_pos (hv k (by omega)), if_pos (hv (k + 1) (by omega)), map_sum, map_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [Orientation.mapMarks_insertAt, Orientation.mapMarks_insertAt, hB T hT]
  rw [show (Q.bindMarks (rmF m)).mapMarks (flipMark T) =
      (Q.mapMarks (flipMark T)).bindMarks (rmF m) by
    unfold rmF
    rw [Orientation.mapMarks_drop (Orientation.flipMark_injective T), hB T hT]]
  have he' := sameEdges_mapMarks (flipMark T) Q
  refine toOpened_insertAt_slide (Orientation.valid_flip hQ T) (fun h => ?_) h0
    (he'.1.symm ▸ hn ▸ hk) (he'.1.symm ▸ hn ▸ he) (by rw [he'.isOut_eq]; exact h1)
    (by rw [he'.isOut_eq]; exact h2) ?_
  · rw [marks_mapMarks] at h
    obtain ⟨z, hz, hzw⟩ := List.mem_map.1 h
    exact Orientation.flipMark_ne_wen T (fun e' : z = Mark.wen => hQw (e' ▸ hz)) hzw
  · rw [marks_mapMarks, ← hB T hT]
    exact List.mem_map_of_mem hm

/-- **The boundary relation with the pairs cancelled**: the values of `m` at the first `e` ends
of the second diagram add up to zero when the other ends form pairs that stay pairs. -/
theorem toOpened_flipSum_boundary (hJ : JoinsAt P A b) (hb : b.Valid) (hbc : b.caps = 0)
    (hbw : Mark.wen ∉ b.marks) (hQ : Q.Valid) (hQw : Q.WenFree) (hm : m ∈ Q.marks)
    (hQC : Q.bindMarks (rmF m) = P.finish (Diagram.juxt A b)) {e L : ℕ}
    (hbe : b.ends = e + 2 * L)
    (hpair : ∀ j < L, b.isOut (End.tangle (e + 2 * j)) = true ∧
      b.isOut (End.tangle (e + 2 * j + 1)) = false ∧
      P.Stays (End.tangle (e + 2 * j + A.ends)) (Diagram.juxt A b) ∧
      P.Stays (End.tangle (e + 2 * j + 1 + A.ends)) (Diagram.juxt A b) ∧
      ∃ k, P.ren (End.tangle (e + 2 * j + A.ends)) = End.tangle k ∧
        P.ren (End.tangle (e + 2 * j + 1 + A.ends)) = End.tangle (k + 1) ∧
        0 < k ∧ k + 2 ≤ P.ends ∧ Even (P.ends - k))
    (hA : ∀ i, e + A.ends ≤ i → End.tangle i ∉ A.strandEnds) :
    (((List.range e).map fun i => End.tangle (i + A.ends)).map
      (atEnd (fun X => toOpened K (flipSum K true (shiftedChords A b) (P.finish X)))
        (b.strands.map fun s => (End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) s.1,
          s.2.1.map (Mark.map (· + A.chords.length)),
          End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) s.2.2)) m
        (Diagram.juxt A b))).sum = 0 := by
  have hw : m ≠ Mark.wen := fun h => hQw (h ▸ hm)
  set C := Diagram.juxt A b with hC
  set shift := End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) with hshift
  set Ls := b.strands.map fun s =>
    (shift s.1, s.2.1.map (Mark.map (· + A.chords.length)), shift s.2.2) with hLs
  let φ := fun X : Diagram Unit => flipSum K true (shiftedChords A b) (P.finish X)
  have h := congrArg (toOpened K)
    (flipSum_boundary (K := K) (o := true) hJ hb hbc hbw hQ hm hw hQC)
  rw [map_list_sum, map_zero, List.map_map, List.map_map] at h
  have hstep : ∀ i, toOpened K (atEnd φ Ls m C (End.tangle (i + A.ends))) =
      atEnd (fun X => toOpened K (φ X)) Ls m C (End.tangle (i + A.ends)) := fun i => by
    unfold atEnd
    split_ifs
    · rfl
    · exact map_neg _ _
  rw [List.map_map]
  refine Eq.trans ?_ h
  rw [hbe, List.range_add, List.map_append, List.sum_append, List.map_map]
  have hrest : ∀ j, j ≤ L → ((List.range (2 * j)).map fun i =>
      atEnd (fun X => toOpened K (φ X)) Ls m C (End.tangle (e + i + A.ends))).sum = 0 := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, List.range_succ, List.range_succ,
        List.map_append, List.map_append, List.sum_append, List.sum_append, ih (by omega)]
      obtain ⟨o1, o2, s1, s2, k, r1, r2, h0, hk, hev⟩ := hpair j (by omega)
      have hsh : ∀ i, End.tangle (i + A.ends) = shift (End.tangle i) := fun i => rfl
      have hnA : ∀ i, e ≤ i → shift (End.tangle i) ∉ A.strandEnds := fun i hi =>
        hA _ (Nat.add_le_add_right hi _)
      have hxs : shift (End.tangle (e + 2 * j)) ∈ C.stops ∧
          shift (End.tangle (e + 2 * j)) ∉ C.starts := by
        rw [hC, stops_juxt, starts_juxt]
        refine ⟨List.mem_append_right _ (List.mem_map_of_mem (isOut_iff.1 o1)), fun h' => ?_⟩
        rcases List.mem_append.1 h' with h' | h'
        · exact hnA _ (by omega) (mem_strandEnds_of_mem_starts h')
        · obtain ⟨z, hz, hze⟩ := List.mem_map.1 h'
          rw [shift_injective _ _ _ hze] at hz
          exact HasSkeleton.not_mem_stops hb.1 hz (isOut_iff.1 o1)
      have hys : shift (End.tangle (e + 2 * j + 1)) ∈ C.starts ∧
          shift (End.tangle (e + 2 * j + 1)) ∉ C.stops := by
        rw [hC, stops_juxt, starts_juxt]
        have hbs : End.tangle (e + 2 * j + 1) ∈ b.starts := by
          obtain ⟨s, hs, hse⟩ := List.mem_flatMap.1
            (hb.1.symm.subset (mem_skeletonEnds_tangle (show e + 2 * j + 1 < b.ends by omega)))
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hse
          rcases hse with hse | hse
          · exact List.mem_map.2 ⟨s, hs, hse.symm⟩
          · rw [isOut_iff.2 (List.mem_map.2 ⟨s, hs, hse.symm⟩)] at o2
            cases o2
        refine ⟨List.mem_append_right _ (List.mem_map_of_mem hbs), fun h' => ?_⟩
        rcases List.mem_append.1 h' with h' | h'
        · exact hnA _ (by omega) (mem_strandEnds_of_mem_stops h')
        · obtain ⟨z, hz, hze⟩ := List.mem_map.1 h'
          rw [shift_injective _ _ _ hze] at hz
          exact HasSkeleton.not_mem_stops hb.1 hbs hz
      have hyL : shift (End.tangle (e + 2 * j + 1)) ∈ Ls.map fun s => s.1 := by
        rcases List.mem_append.1 ((starts_juxt A b) ▸ hys.1) with h' | h'
        · exact absurd (mem_strandEnds_of_mem_starts h') (hnA _ (by omega))
        · simpa [hLs, Diagram.starts, List.map_map, Function.comp_def] using h'
      have hxL : shift (End.tangle (e + 2 * j)) ∉ Ls.map fun s => s.1 := fun h' => by
        refine hxs.2 ?_
        rw [hC, starts_juxt]
        exact List.mem_append_right _ (by
          simpa [hLs, Diagram.starts, List.map_map, Function.comp_def] using h')
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add,
        atEnd]
      rw [hsh, hsh, if_neg hxL, show e + (2 * j + 1) = e + 2 * j + 1 by omega, if_pos hyL]
      rw [neg_add_eq_zero]
      exact toOpened_flipSum_slide hJ.ready hQ hQw hm
        (fun T hT => flipMark_eq_self_of_shiftedChords hb hQC hT) hQC s1 s2 hxs hys r1 r2 h0 hk hev
  show _ = ((List.range e).map fun i => toOpened K (atEnd φ Ls m C (End.tangle (i + A.ends)))).sum +
    ((List.range (2 * L)).map fun i =>
      toOpened K (atEnd φ Ls m C (End.tangle (e + i + A.ends)))).sum
  simp only [hstep]
  rw [hrest L le_rfl, add_zero]
  rfl

end WFoamB.ArrowSpace
