import Canon.Lemmas.WFoam.SKTG.StickShape
import Canon.Lemmas.WFoam.SKTG.OpenedBoundary

/-!
# Arrow ends at the vertex of a stick-on

Summed over the directions of the arrows of the diagram that is stuck on, an arrow end slides
across the place of the stick-on, and the diagrams with an arrow end on the new edge give zero:
with VI at the new vertex such an end moves to the two other edges, and the last one is on the
boundary of a piece with one end.

## Main results

* `WFoamB.StickShape.joinsAt_closing`: the closing step of a stick-on closes.
* `WFoamB.StickShape.toOpened_flipSum_place`: the slide across the place.
* `WFoamB.StickShape.toOpened_flipSum_stub`: an arrow end on the new edge gives zero.
-/

namespace WFoamB.StickShape

open Diagram ChordRel ArrowFlow ArrowSpace

variable {K : Type*} [Field K] (S : StickShape) {A b : Diagram Unit}

/-- The stick-on of two skeleta gives a skeleton. -/
theorem hasSkeleton_closing (hA : A.HasSkeleton) (hAb : A.boundary = S.bdA) (hb : b.Valid)
    (hbb : b.boundary = S.bdB) :
    ((S.closing (juxt A b).vertices).finish (juxt A b)).HasSkeleton := by
  set A₀ : Diagram Unit := A.skeleton with hA₀
  set b₀ : Diagram Unit := b.skeleton with hb₀
  have hvalid : ∀ {d : Diagram Unit}, d.HasSkeleton → (d.skeleton : Diagram Unit).Valid := by
    intro d hd
    refine ⟨?_, by simp [Diagram.skeleton, Diagram.marks, Diagram.words, List.map_map,
      Function.comp_def]⟩
    show (d.skeleton : Diagram Unit).strandEnds.Perm _
    have hd' : d.strandEnds.Perm d.skeletonEnds := hd
    simpa [Diagram.skeleton, strandEnds, List.flatMap_map, skeletonEnds] using hd'
  have he : ∀ d : Diagram Unit, (d.skeleton : Diagram Unit).boundary = d.boundary := fun d =>
    List.map_congr_left fun i _ => (sameEdges_skeleton d).isOut_eq _
  have hV : (S.vertexDiagram [] [] [] ([] : List Unit)).Valid := S.valid_bareVertex
  have h := (S.stickRewire_of (K := ℚ) (wx := []) (wy := []) (ws := []) (cs := [])
    (hvalid hA) ((he A).trans hAb) (hvalid hb.1) ((he b).trans hbb) hV).1.1
  have hw : ∀ e, S.words [] [] [] e = [] := fun e => by
    unfold words
    split_ifs <;> rfl
  have e1 : (juxt A₀ b₀).vertices = (juxt A b).vertices := rfl
  rw [e1] at h
  show ((S.closing (juxt A b).vertices).finish (juxt A b)).strandEnds.Perm _
  refine List.Perm.trans (List.Perm.of_eq ?_) (h.trans (List.Perm.of_eq ?_))
  · simp [Closing.finish, closing, strandEnds, Diagram.mapEnds, setVertices, setStrands, setEnds,
      marked, dress, hw, Diagram.juxt, Diagram.skeleton, List.flatMap_map]
  · simp [Closing.finish, closing, skeletonEnds, Diagram.mapEnds, setVertices, setStrands,
      setEnds, marked, dress, Diagram.juxt, Diagram.skeleton]

/-- **The closing step of a stick-on closes.** -/
theorem joinsAt_closing (hA : A.HasSkeleton) (hAb : A.boundary = S.bdA) (hb : b.Valid)
    (hbb : b.boundary = S.bdB) : JoinsAt (S.closing (juxt A b).vertices) A b := by
  refine joinsAt_of (R := (juxt A b).strandEnds) (by simp [closing]) (by simp [closing])
    (by simp [closing]) (by simp [closing]) ?_ ?_ fun v l hv => ?_
  · have h := S.hasSkeleton_closing hA hAb hb hbb
    replace h : ((S.closing (juxt A b).vertices).finish (juxt A b)).strandEnds.Perm _ := h
    rw [skeletonEnds_eq, Closing.caps_finish] at h
    refine List.Perm.trans (List.Perm.of_eq ?_) h
    exact (strandEnds_mapEnds _ _).symm
  · simp [closing, Diagram.juxt]
  · refine ⟨?_, ((hasSkeleton_juxt_iff_right hA b).2 hb.1).symm.subset
      (mem_skeletonEnds_leg (by simpa [Diagram.juxt] using hv) l)⟩
    simp [closing, ren, Diagram.leg_ne_tangle]
    rfl

variable {A b : Diagram Unit}

/-- Every end of the two diagrams stays in the closing step. -/
theorem stays_closing (hA : A.HasSkeleton) (hAb : A.boundary = S.bdA) (hb : b.Valid)
    (hbb : b.boundary = S.bdB) {e : End} (he : e ∈ (juxt A b).strandEnds) :
    (S.closing (juxt A b).vertices).Stays e (juxt A b) := by
  refine ⟨by simp [closing], fun x hx _ h => ?_⟩
  have hn : ((juxt A b).strandEnds.map (S.closing (juxt A b).vertices).ren).Nodup := by
    have := HasSkeleton.nodup_strandEnds (S.hasSkeleton_closing hA hAb hb hbb)
    rwa [show ((S.closing (juxt A b).vertices).finish (juxt A b)).strandEnds =
      (juxt A b).strandEnds.map (S.closing (juxt A b).vertices).ren from
        strandEnds_mapEnds _ _] at this
  refine List.inj_on_of_nodup_map hn ?_ he h
  rcases List.mem_append.1 hx with hx | hx
  · exact mem_strandEnds_of_mem_starts hx
  · exact mem_strandEnds_of_mem_stops hx

/-- The three ends at the place of the stick-on, with their new names. -/
theorem ren_place (nv : ℕ) :
    S.ren nv (End.tangle S.place) = End.leg nv S.la ∧
      S.ren nv (End.tangle (S.place + 1)) = End.leg nv S.lb ∧
      S.ren nv (End.tangle S.endsA) = End.leg nv S.lS := by
  have hA' : S.endsA = S.bd.length + 2 * (S.below + 1 + S.above) := rfl
  have hP : S.place = S.bd.length + 2 * S.below := rfl
  refine ⟨?_, ?_, ?_⟩ <;> rw [S.ren_tangle]
  · exact if_pos rfl
  · rw [if_neg (by omega), if_pos rfl]
  · rw [if_neg (by omega), if_neg (by omega), if_pos rfl]

variable {Q : Diagram Unit} {m : Mark}

/-- VI at the new vertex. -/
theorem flipSum_vertex (hA : A.HasSkeleton) (hAb : A.boundary = S.bdA) (hb : b.Valid)
    (hbb : b.boundary = S.bdB) (hQ : Q.Valid) (hm : m ∈ Q.marks) (hw : m ≠ Mark.wen)
    {B : Finset ℕ} (hB : ∀ T ∈ B.powerset, SKTG.flipMark T m = m) {C : Diagram Unit}
    (hC : ∀ e, e ∈ C.starts ↔ e ∈ (juxt A b).starts)
    (hC' : ∀ e, e ∈ C.stops ↔ e ∈ (juxt A b).stops)
    (hR : (S.closing (juxt A b).vertices).Ready C)
    (hQC : Q.bindMarks (rmF m) = (S.closing (juxt A b).vertices).finish C) :
    toOpened K (flipSum K true B
        ((S.closing (juxt A b).vertices).finish (Diagram.insertAt (End.tangle S.place) m C))) -
      toOpened K (flipSum K true B ((S.closing (juxt A b).vertices).finish
        (Diagram.insertAt (End.tangle (S.place + 1)) m C))) +
      (((if S.β then 1 else -1 : ℤ) : K)) • toOpened K (flipSum K true B
        ((S.closing (juxt A b).vertices).finish
          (Diagram.insertAt (End.tangle S.endsA) m C))) = 0 := by
  obtain ⟨hox, hoy, hoN, hn⟩ := S.isOut_joined hA hAb hbb
  have hA' : S.endsA = S.bd.length + 2 * (S.below + 1 + S.above) := rfl
  have hP : S.place = S.bd.length + 2 * S.below := rfl
  set P := S.closing (juxt A b).vertices with hPdef
  set nv := (juxt A b).vertices.length
  obtain ⟨rx, ry, rN⟩ := S.ren_place nv
  have hlegs : S.la ≠ S.lb ∧ S.la ≠ S.lS ∧ S.lb ≠ S.lS := by
    have := S.legs.nodup_iff.2 (by decide)
    simp at this
    tauto
  let e : Leg → End := fun l => if l = S.la then End.tangle S.place
    else if l = S.lb then End.tangle (S.place + 1) else End.tangle S.endsA
  have ea : e S.la = End.tangle S.place := if_pos rfl
  have eb : e S.lb = End.tangle (S.place + 1) := (if_neg hlegs.1.symm).trans (if_pos rfl)
  have eS : e S.lS = End.tangle S.endsA :=
    (if_neg hlegs.2.1.symm).trans (if_neg hlegs.2.2.symm)
  have hcase : ∀ l, l = S.la ∨ l = S.lb ∨ l = S.lS := fun l => by
    have : l ∈ [S.la, S.lb, S.lS] := S.legs.mem_iff.2 (by fin_cases l <;> simp)
    simpa using this
  have hren : ∀ l, P.ren (e l) = End.leg nv l := fun l => by
    rcases hcase l with rfl | rfl | rfl
    · rw [ea]; exact rx
    · rw [eb]; exact ry
    · rw [eS]; exact rN
  have hmem : ∀ k < (juxt A b).ends, End.tangle k ∈ (juxt A b).strandEnds := fun k hk =>
    ((hasSkeleton_juxt_iff_right hA b).2 hb.1).symm.subset (mem_skeletonEnds_tangle hk)
  have hst : ∀ l, P.Stays (e l) C := fun l => by
    have h0 : P.Stays (e l) (juxt A b) := by
      refine S.stays_closing hA hAb hb hbb ?_
      rcases hcase l with rfl | rfl | rfl
      · rw [ea]; exact hmem _ (by omega)
      · rw [eb]; exact hmem _ (by omega)
      · rw [eS]; exact hmem _ (by omega)
    exact ⟨h0.1, fun x hx => h0.2 x (List.mem_append.2 ((List.mem_append.1 hx).imp (hC x).1
      (hC' x).1))⟩
  have hJsk := (hasSkeleton_juxt_iff_right hA b).2 hb.1
  have h1 : ∀ l, e l ∈ C.starts → e l ∉ C.stops := fun l h h' =>
    HasSkeleton.not_mem_stops hJsk ((hC _).1 h) ((hC' _).1 h')
  have hNQ : nv < Q.vertices.length := by
    have e' := congrArg (fun d : Diagram Unit => d.vertices.length) hQC
    have e'' : (Q.bindMarks (rmF m)).vertices = Q.vertices := rfl
    simp only [e''] at e'
    rw [e']
    simp [hPdef, closing, Closing.finish, nv, setVertices, setEnds]
  have hsum := Closing.sum_vertex (K := K) (fun X => toOpened K (flipSum K true B X)) hR hQC e
    hren hst h1 (by
      have h := congrArg (toOpened K) (flipSum_vi (K := K) (o := true) hQ hm hw hB hNQ)
      rw [map_sum, map_zero] at h
      simpa only [map_smul] using h)
  rw [Fin.sum_univ_three] at hsum
  have hp := ((S.legs.map fun l => (((if C.isOut (e l) then 1 else -1 : ℤ) : K)) •
    toOpened K (flipSum K true B (P.finish (Diagram.insertAt (e l) m C))))).sum_eq
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hp
  have ho : ∀ k, C.isOut k = (juxt A b).isOut k := fun k => by
    rw [Bool.eq_iff_iff, isOut_iff, isOut_iff]
    exact hC' k
  have h' := hp.trans ((add_assoc _ _ _).symm.trans hsum)
  rw [ea, eb, eS, ho, ho, ho, hox, hoy, hoN] at h'
  simpa [add_assoc, sub_eq_add_neg] using h'

variable (hn : 0 < S.bd.length)

include hn

/-- The second diagram's first end carries nothing, summed over its directions. -/
theorem toOpened_flipSum_end (hA : A.HasSkeleton) (hAb : A.boundary = S.bdA) (hb : b.Valid)
    (hbc : b.caps = 0) (hbw : b.WenFree) (hbb : b.boundary = S.bdB) (hQ : Q.Valid)
    (hQw : Q.WenFree) (hm : m ∈ Q.marks)
    (hQC : Q.bindMarks (rmF m) = (S.closing (juxt A b).vertices).finish (juxt A b)) :
    toOpened K (flipSum K true (shiftedChords A b) ((S.closing (juxt A b).vertices).finish
      (Diagram.insertAt (End.tangle S.endsA) m (juxt A b)))) = 0 := by
  have hA' : S.endsA = S.bd.length + 2 * (S.below + 1 + S.above) := rfl
  have hC' : S.endsC = S.bd.length + 2 * (S.inner + S.below + S.above) := rfl
  have hP : S.place = S.bd.length + 2 * S.below := rfl
  have hAe : A.ends = S.endsA := by rw [← Diagram.length_boundary, hAb, length_bdA]
  have hbe : b.ends = 1 + 2 * S.inner := by rw [← Diagram.length_boundary, hbb, length_bdB]
  have hmem : ∀ k < (juxt A b).ends, End.tangle k ∈ (juxt A b).strandEnds := fun k hk =>
    ((hasSkeleton_juxt_iff_right hA b).2 hb.1).symm.subset (mem_skeletonEnds_tangle hk)
  have hfar : ∀ i, A.ends ≤ i → End.tangle i ∉ A.strandEnds := fun i hi h =>
    absurd (tangle_lt_of_mem (hA.subset h)) (by omega)
  have hout : ∀ i < b.ends, b.isOut (End.tangle i) = S.bdB.getD i false := fun i hi => by
    rw [← getD_boundary hi, hbb]
  have h := toOpened_flipSum_boundary (K := K) (S.joinsAt_closing hA hAb hb hbb) hb hbc hbw hQ hQw
    hm hQC hbe (fun j hj => ?_) fun i hi => hfar i (by omega)
  · simp only [List.range_one, List.map_cons, List.map_nil, List.sum_singleton, Nat.zero_add,
      hAe] at h
    have he : End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) (End.tangle 0) =
        End.tangle S.endsA := congrArg End.tangle ((Nat.zero_add _).trans hAe)
    have hJsk := (hasSkeleton_juxt_iff_right hA b).2 hb.1
    unfold atEnd at h
    split_ifs at h with hs
    · rw [insertAt_eq_prependAt fun h' => HasSkeleton.not_mem_stops hJsk ?_ h']
      · exact h
      · obtain ⟨s, hsL, hse⟩ := List.mem_map.1 hs
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hsL
        refine List.mem_map.2 ⟨_, List.mem_append_right _ (List.mem_map_of_mem ht), ?_⟩
        simpa [hAe] using hse
    · rw [insertAt_eq_appendAt fun h' => hs ?_]
      · exact neg_eq_zero.1 h
      · rw [starts_juxt] at h'
        rcases List.mem_append.1 h' with h' | h'
        · exact absurd (mem_strandEnds_of_mem_starts h') (hfar _ hAe.le)
        · simpa [Diagram.starts, List.map_map, Function.comp_def, hAe] using h'
  have h2 : S.endsA + 1 + 2 * j < S.endsA + 1 + 2 * S.inner := by omega
  have hjx : (juxt A b).ends = S.endsA + 1 + 2 * S.inner := (S.isOut_joined hA hAb hbb).2.2.2
  have hperm : ∀ i < 2, (S.closing (juxt A b).vertices).ren
      (End.tangle (1 + 2 * j + i + A.ends)) = End.tangle (S.bd.length + 2 * j + i) := by
    intro i hi
    show S.ren _ _ = _
    rw [S.ren_tangle, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    refine congrArg End.tangle ?_
    rcases S.perm_cases (k := 1 + 2 * j + i + A.ends) (by omega) with
      h | h | h | h | h | h | h | h | h | h
    all_goals first
      | (exfalso; omega)
      | (rw [h.2.2]; omega)
  refine ⟨?_, ?_, S.stays_closing hA hAb hb hbb (hmem _ (by omega)),
    S.stays_closing hA hAb hb hbb (hmem _ (by omega)), S.bd.length + 2 * j, hperm 0 (by omega),
    hperm 1 (by omega), by omega, ?_, ?_⟩
  · rw [hout _ (by omega), bdB, show 1 + 2 * j = 2 * j + 1 by omega, List.getD_cons_succ,
      getD_pairs]
    exact decide_eq_true (by omega)
  · rw [hout _ (by omega), bdB, List.getD_cons_succ, getD_pairs]
    exact decide_eq_false (by omega)
  · show _ ≤ S.endsC
    omega
  · show Even (S.endsC - _)
    exact ⟨S.inner + S.below + S.above - j, by omega⟩

/-- **An arrow end slides across the place** of a stick-on, summed over the directions of the
arrows of the second diagram. -/
theorem toOpened_flipSum_place (hA : A.HasSkeleton) (hAb : A.boundary = S.bdA) (hb : b.Valid)
    (hbc : b.caps = 0) (hbw : b.WenFree) (hbb : b.boundary = S.bdB) (hQ : Q.Valid)
    (hQw : Q.WenFree) (hm : m ∈ Q.marks)
    (hQC : Q.bindMarks (rmF m) = (S.closing (juxt A b).vertices).finish (juxt A b)) :
    toOpened K (flipSum K true (shiftedChords A b) ((S.closing (juxt A b).vertices).finish
      (Diagram.insertAt (End.tangle S.place) m (juxt A b)))) =
    toOpened K (flipSum K true (shiftedChords A b) ((S.closing (juxt A b).vertices).finish
      (Diagram.insertAt (End.tangle (S.place + 1)) m (juxt A b)))) := by
  have h := S.flipSum_vertex (K := K) hA hAb hb hbb hQ hm (fun e => hQw (e ▸ hm))
    (fun T hT => flipMark_eq_self_of_shiftedChords hb hQC hT) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    (S.joinsAt_closing hA hAb hb hbb).ready hQC
  rw [S.toOpened_flipSum_end hn hA hAb hb hbc hbw hbb hQ hQw hm hQC, smul_zero, add_zero] at h
  exact sub_eq_zero.1 h

/-- **An arrow end on the new edge gives zero**, summed over the directions of the arrows of
the second diagram: the words on the new edge are numbered among the chords of the first one. -/
theorem toOpened_flipSum_stub (w : List Mark) : ∀ {A : Diagram Unit}, w ≠ [] → A.HasSkeleton →
    A.boundary = S.bdA → b.Valid → b.caps = 0 → b.WenFree → b.boundary = S.bdB →
    ∀ {X : Diagram Unit}, X = (S.closing (juxt A b).vertices).finish ((juxt A b).dress
      (fun z => [z]) (fun e => if e = End.tangle S.endsA then w else []) (juxt A b).chords) →
    X.Valid → X.WenFree → toOpened K (flipSum K true (shiftedChords A b) X) = 0 := by
  induction w with
  | nil => exact fun h => absurd rfl h
  | cons m w ih =>
    intro A _ hA hAb hb hbc hbw hbb X hX hXv hXw
    set C := juxt A b with hC
    set P := S.closing C.vertices with hP
    set D := fun u : List Mark => C.dress (fun z => [z])
      (fun e => if e = End.tangle S.endsA then u else []) C.chords with hD
    have hJsk := (hasSkeleton_juxt_iff_right hA b).2 hb.1
    have hne : ∀ s ∈ C.strands, s.1 ≠ s.2.2 := fun s hs h =>
      HasSkeleton.not_mem_stops hJsk (List.mem_map_of_mem hs)
        (h ▸ List.mem_map.2 ⟨s, hs, rfl⟩)
    have hins : ∀ u, Diagram.insertAt (End.tangle S.endsA) m (D u) = D (m :: u) := fun u => by
      rw [hD, insertAt_dress _ _ _ hne]
      refine dress_congr _ (fun _ _ => rfl) fun e => ?_
      split_ifs <;> rfl
    have hX' : X = P.finish (Diagram.insertAt (End.tangle S.endsA) m (D w)) := by
      rw [hins]; exact hX
    have hNe : End.tangle S.endsA ∈ C.strandEnds :=
      hJsk.symm.subset (mem_skeletonEnds_tangle (by
        rw [(S.isOut_joined hA hAb hbb).2.2.2]
        omega))
    have hmX : m ∈ X.marks := by
      rw [hX]
      refine (P.marks_finish_perm _).mem_iff.2 ((marks_dress_perm _ _ _ _).mem_iff.2 ?_)
      exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hNe, by simp⟩)
    have hmw : m ≠ Mark.wen := fun e => hXw (e ▸ hmX)
    have hcnt := count_marks_of_valid hXv hmw hmX
    rw [hX, (P.marks_finish_perm _).count_eq, (marks_dress_perm _ _ _ _).count_eq,
      List.count_append] at hcnt
    have hle : 1 + w.count m ≤ (C.strandEnds.flatMap fun e =>
        if e = End.tangle S.endsA then m :: w else []).count m := by
      refine le_trans ?_ (((List.perm_cons_erase hNe).flatMap_right _).count_eq m).ge
      rw [List.flatMap_cons, List.count_append, if_pos rfl, List.count_cons_self]
      omega
    have hmC : m ∉ C.marks := fun h => by
      have : 0 < (C.marks.flatMap fun z => [z]).count m :=
        List.count_pos_iff.2 (List.mem_flatMap.2 ⟨m, h, by simp⟩)
      omega
    have hmw' : m ∉ w := fun h => by
      have := List.count_pos_iff.2 h
      omega
    have hQC : X.bindMarks (rmF m) = P.finish (D w) := by
      rw [hX, ← Closing.finish_bindMarks]
      refine congrArg P.finish ?_
      rw [bindMarks_dress _ (fun _ z _ => by unfold rmF; split_ifs <;> simp)]
      refine dress_congr _ (fun z hz => ?_) fun e => ?_
      · show [z].flatMap (rmF m) = [z]
        rw [List.flatMap_singleton]
        exact if_neg fun e : z = m => hmC (e ▸ hz)
      · split_ifs
        · rw [flatMap_rmF, List.filter_cons_of_neg (by simp), List.filter_eq_self]
          exact fun z hz => decide_eq_true fun e : z = m => hmw' (e ▸ hz)
        · rfl
    have hB : ∀ T ∈ (shiftedChords A b).powerset, SKTG.flipMark T m = m := by
      intro T hT
      have hin : ∀ z ∈ b.marks, Mark.map (· + A.chords.length) z ∈ C.marks := fun z hz =>
        (marks_juxt_perm A b).mem_iff.2 (List.mem_append_right _ (List.mem_map_of_mem hz))
      rcases mark_cases m with ⟨a, rfl⟩ | ⟨a, rfl⟩ | rfl
      · refine if_neg fun ha => ?_
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (Finset.mem_powerset.1 hT ha)
        exact hmC (hin _ (over_mem_marks hb (Finset.mem_range.1 hc)))
      · refine if_neg fun ha => ?_
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (Finset.mem_powerset.1 hT ha)
        exact hmC (hin _ (under_mem_marks hb (Finset.mem_range.1 hc)))
      · rfl
    rcases w with - | ⟨z₀, w₀⟩
    · have e0 : D [] = C := by
        conv_rhs => rw [← mk_eta C]
        simp [hD, dress]
      rw [e0] at hQC hX'
      rw [hX']
      exact S.toOpened_flipSum_end hn hA hAb hb hbc hbw hbb hXv hXw hmX hQC
    · set w := z₀ :: w₀ with hw
      have hwn : w ≠ [] := by simp [hw]
      have hR : P.Ready (D w) := (S.joinsAt_closing hA hAb hb hbb).ready.congr (List.Perm.of_eq (by
        simp [hD, dress, List.map_map, Function.comp_def, hC]))
      have hst : ∀ e, (e ∈ (D w).starts ↔ e ∈ C.starts) ∧ (e ∈ (D w).stops ↔ e ∈ C.stops) :=
        fun e => by simp [hD, dress, Diagram.starts, Diagram.stops]
      have h := S.flipSum_vertex (K := K) hA hAb hb hbb hXv hmX hmw hB (fun e => (hst e).1)
        (fun e => (hst e).2) hR hQC
      rw [← hX'] at h
      have hmove : ∀ k < S.endsA, toOpened K (flipSum K true (shiftedChords A b)
          (P.finish (Diagram.insertAt (End.tangle k) m (D w)))) = 0 := by
        intro k hk
        have hAe : A.ends = S.endsA := by rw [← Diagram.length_boundary, hAb, length_bdA]
        set A' := Diagram.insertAt (End.tangle k) m A with hA'
        have hA's : A'.HasSkeleton := by
          show A'.strandEnds.Perm _
          have e : A'.strandEnds = A.strandEnds := by
            simp only [hA', strandEnds, Diagram.insertAt, setStrands, strands_mk, List.flatMap_map]
            exact List.flatMap_congr fun s _ => by split_ifs <;> rfl
          rw [e]
          exact hA
        have hj : Diagram.insertAt (End.tangle k) m C = juxt A' b := by
          simp only [hC, hA', Diagram.juxt, Diagram.insertAt, setStrands, strands_mk, loops_mk,
            ends_mk, vertices_mk, caps_mk, chords_mk, List.map_append]
          congr 2
          refine (List.map_congr_left fun s hs => ?_).trans (List.map_id' _)
          obtain ⟨t, -, rfl⟩ := List.mem_map.1 hs
          have hne' : ∀ e : End,
              End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) e ≠ End.tangle k := by
            rintro (i | ⟨v, l⟩ | c) h
            · have := Sum.inl.inj h
              change i + A.ends = k at this
              omega
            · cases h
            · cases h
          rw [if_neg (hne' _), if_neg (hne' _)]
        have hjD : Diagram.insertAt (End.tangle k) m (D w) = (juxt A' b).dress (fun z => [z])
            (fun e => if e = End.tangle S.endsA then w else []) (juxt A' b).chords := by
          rw [← hj]
          simp only [hD, dress, Diagram.insertAt, setStrands, strands_mk, loops_mk, ends_mk,
            vertices_mk, caps_mk, chords_mk, List.map_map, List.flatMap_singleton']
          congr 1
          refine List.map_congr_left fun s hs => ?_
          have hk' : End.tangle k ≠ End.tangle S.endsA := fun e => by
            have := Sum.inl.inj e
            omega
          simp only [Function.comp_apply]
          by_cases h1 : s.1 = End.tangle k
          · simp [h1, hk']
          · by_cases h2 : s.2.2 = End.tangle k
            · simp [h1, h2, hk', List.append_assoc]
            · simp [h1, h2]
        have hAb' : A'.boundary = S.bdA :=
          ((boundary_insertAt (End.tangle k) m A (End.tangle k)).1).trans hAb
        have hv : A'.vertices = A.vertices := rfl
        have hP' : P = S.closing (juxt A' b).vertices := rfl
        have hY : (P.finish (Diagram.insertAt (End.tangle k) m (D w))).Valid ∧
            (P.finish (Diagram.insertAt (End.tangle k) m (D w))).WenFree := by
          have hkC : End.tangle k ∈ C.strandEnds := hJsk.symm.subset (mem_skeletonEnds_tangle (by
            rw [(S.isOut_joined hA hAb hbb).2.2.2]; omega))
          have hs' := S.stays_closing hA hAb hb hbb hkC
          have hs : P.Stays (End.tangle k) (D w) := ⟨hs'.1, fun x hx =>
            hs'.2 x (List.mem_append.2 ((List.mem_append.1 hx).imp (hst x).1.1 (hst x).2.1))⟩
          rw [Closing.finish_insertAt hR hs (fun h h' =>
            HasSkeleton.not_mem_stops hJsk ((hst _).1.1 h) ((hst _).2.1 h')), ← hQC]
          have hend : P.ren (End.tangle k) ∈ X.strandEnds := by
            rw [hX, show (P.finish (D (m :: w))).strandEnds = (D (m :: w)).strandEnds.map P.ren
              from strandEnds_mapEnds _ _, strandEnds_dress]
            exact List.mem_map_of_mem hkC
          obtain ⟨s, hs, hse⟩ := ArrowFlow.mem_strandEnds.1 hend
          refine ⟨valid_insertAt_rmF hXv hmw hmX ⟨s, hs, hse⟩, (wenFree_insertAt_iff hmw _).2
            ((wenFree_bindMarks_iff _ X fun z => ?_).2 hXw)⟩
          unfold rmF
          split_ifs with h
          · simp [h, hmw]
          · simp [eq_comm]
        exact ih hwn hA's hAb' hb hbc hbw hbb (by rw [hjD]; rfl) hY.1 hY.2
      have hA'' : S.endsA = S.bd.length + 2 * (S.below + 1 + S.above) := rfl
      have hP'' : S.place = S.bd.length + 2 * S.below := rfl
      rw [hmove _ (by omega), hmove _ (by omega), sub_zero, zero_add] at h
      cases hβ : S.β <;> simpa [hβ] using h

end WFoamB.StickShape
