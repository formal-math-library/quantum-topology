import Canon.Lemmas.WFoam.Eval.UnzipStem
import Canon.Lemmas.WFoam.RelSpan.UnzipDiscDrop
import Canon.Lemmas.WFoam.Symbol.WenPairs

/-!
# A wen at the start of a stem passes the vertex

When the edge at the stem of a vertex starts there with a wen, the twisted vertex relation and
W² take this wen past the vertex: the vertex changes its type and each of the two other edges
gets a wen next to the vertex. The unzip does not see this, since a wen of an unzipped edge goes
to both copies: the two unzipped diagrams are equal as diagrams on a skeleton.

## Main definitions

* `WFoamB.Diagram.passWen`, `WFoamB.Diagram.StemWen`.

## Main results

* `WFoamB.Diagram.StemWen.eqvGen_passWen`: the diagram is related to the one with the wen past
  the vertex.
* `WFoamB.Diagram.StemWen.same_edgeUnzipFrom`, `WFoamB.Diagram.StemWen.same_discUnzipFrom`: the
  unzip of both is the same.
-/

namespace WFoamB

open Diagram

namespace Diagram

/-- The diagram with the mark at the start of the stem of `v` removed, a wen put next to `v` on
each of the two other edges, and the type of `v` changed. -/
def passWen (v : ℕ) (d : Diagram Bool) : Diagram Bool :=
  insertAt (End.leg v 2) Mark.wen (insertAt (End.leg v 1) Mark.wen
    ((dropAt (End.leg v 0) d).setVertices (d.vertices.modify v not)))

/-- The edge at the stem of `v` starts there with a wen, goes on with the word `w` and stops at
the end `b`, off the two other legs; the two other edges stop at `v`. -/
structure StemWen (d : Diagram Bool) (v : ℕ) (w : List Mark) (b : End) : Prop where
  /-- The diagram is valid. -/
  valid : d.Valid
  /-- The vertex is one of the diagram. -/
  vertex_lt : v < d.vertices.length
  /-- The edge at the stem. -/
  strandFrom : d.strandFrom (End.leg v 0) = some (End.leg v 0, Mark.wen :: w, b)
  /-- The inner edge stops at the vertex. -/
  inner : d.isOut (End.leg v 1) = true
  /-- The outer edge stops at the vertex. -/
  outer : d.isOut (End.leg v 2) = true
  /-- The edge does not come back to the inner or the outer leg. -/
  ne_leg : ∀ l : Leg, l ≠ 0 → b ≠ End.leg v l

variable {d : Diagram Bool} {v : ℕ} {w : List Mark} {b : End}

theorem StemWen.mem_strands (h : StemWen d v w b) :
    (End.leg v 0, Mark.wen :: w, b) ∈ d.strands :=
  List.mem_of_find?_eq_some h.strandFrom

theorem StemWen.not_starts (h : StemWen d v w b) {l : Leg} (hl : l = 1 ∨ l = 2) :
    End.leg v l ∉ d.starts := fun hs => HasSkeleton.not_mem_stops h.valid.1 hs <| by
  rcases hl with rfl | rfl
  · exact isOut_iff.1 h.inner
  · exact isOut_iff.1 h.outer

/-- The strands of the diagram with the wen past the vertex: the stem loses it, and the strands
that stop at the two other legs get one at their ends. -/
theorem StemWen.strands_passWen (h : StemWen d v w b) :
    (passWen v d).strands = d.strands.map fun s =>
      if s.1 = End.leg v 0 then (s.1, w, s.2.2)
      else if s.2.2 = End.leg v 1 ∨ s.2.2 = End.leg v 2 then (s.1, s.2.1 ++ [Mark.wen], s.2.2)
      else s := by
  have hsep := ArrowFlow.sep2_of_valid h.valid
  unfold passWen insertAt dropAt setVertices setStrands
  simp only [strands_mk, List.map_map]
  refine List.map_congr_left fun s hs => ?_
  simp only [Function.comp_apply]
  by_cases h0 : s.1 = End.leg v 0
  · have e : s = (End.leg v 0, Mark.wen :: w, b) := hsep.eq_of_start hs h.mem_strands h0
    subst e
    simp [h.ne_leg 1 (by decide), h.ne_leg 2 (by decide), leg_inj]
  · have n0 : s.2.2 ≠ End.leg v 0 := fun e =>
      ArrowFlow.start_ne_stop_of_valid h.valid h.mem_strands hs e.symm
    have n1 : s.1 ≠ End.leg v 1 := fun e =>
      h.not_starts (Or.inl rfl) (List.mem_map.2 ⟨s, hs, e⟩)
    have n2 : s.1 ≠ End.leg v 2 := fun e =>
      h.not_starts (Or.inr rfl) (List.mem_map.2 ⟨s, hs, e⟩)
    by_cases e1 : s.2.2 = End.leg v 1
    · simp [h0, n1, n2, e1, leg_inj]
    · by_cases e2 : s.2.2 = End.leg v 2
      · simp [h0, n1, n2, e2, leg_inj]
      · simp [h0, n0, n1, n2, e1, e2]

/-- The skeleton with the type of the vertex changed is kept. -/
theorem sameEnds_passWen (v : ℕ) (d : Diagram Bool) :
    SameEnds (d.setVertices (d.vertices.modify v not)) (passWen v d) := by
  refine SameEnds.trans (B := (dropAt (End.leg v 0) d).setVertices (d.vertices.modify v not))
    ⟨rfl, rfl, rfl, ?_⟩ ((sameEnds_insertAt _ _ _).trans (sameEnds_insertAt _ _ _))
  unfold dropAt setStrands setVertices
  rw [strands_mk, strands_mk, List.map_map]
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> rfl

/-- Putting a wen next to an end where an edge stops keeps a diagram valid. -/
theorem Valid.insertAt_wen {D : Diagram Bool} (hD : D.Valid) {ε : End} (hε : ε ∈ D.stops) :
    (Diagram.insertAt ε Mark.wen D).Valid := by
  refine ⟨(sameEnds_insertAt ε Mark.wen D).hasSkeleton hD.1, ?_⟩
  have hp := (marks_insertAt_perm_of_stop (HasSkeleton.nodup_strandEnds hD.1) hε Mark.wen).filter
    fun x => decide (x ≠ Mark.wen)
  rw [List.filter_cons_of_neg (by simp)] at hp
  exact hp.trans hD.2

theorem StemWen.nextTo (h : StemWen d v w b) : NextTo Mark.wen (End.leg v 0) d :=
  ⟨_, h.mem_strands, Or.inl ⟨rfl, rfl⟩⟩

theorem StemWen.valid_passWen (h : StemWen d v w b) : (passWen v d).Valid := by
  have h0 : ((dropAt (End.leg v 0) d).setVertices (d.vertices.modify v not)).Valid :=
    (valid_setVertices _ _ (by rw [List.length_modify]; rfl)).2 (h.valid.dropAt_wen h.nextTo)
  have hstop : ∀ l, l = 1 ∨ l = 2 →
      End.leg v l ∈ ((dropAt (End.leg v 0) d).setVertices (d.vertices.modify v not)).stops := by
    intro l hl
    have e : ((dropAt (End.leg v 0) d).setVertices (d.vertices.modify v not)).stops = d.stops := by
      change (dropAt (End.leg v 0) d).stops = _
      rw [dropAt_eq_edit, stops_edit id (dropStrand_ends _)]
    rw [e]
    rcases hl with rfl | rfl
    exacts [isOut_iff.1 h.inner, isOut_iff.1 h.outer]
  refine (h0.insertAt_wen (hstop 1 (Or.inl rfl))).insertAt_wen ?_
  rw [(sameEnds_insertAt _ _ _).stops_eq]
  exact hstop 2 (Or.inr rfl)

theorem StemWen.strandFrom_passWen (h : StemWen d v w b) :
    (passWen v d).strandFrom (End.leg v 0) = some (End.leg v 0, w, b) := by
  refine strandFrom_eq_some_of_mem (s := (End.leg v 0, w, b))
    (HasSkeleton.nodup_starts h.valid_passWen.1) ?_
  rw [h.strands_passWen]
  exact List.mem_map.2 ⟨_, h.mem_strands, by rw [if_pos rfl]⟩

/-- **The wen passes the vertex** by the twisted vertex relation and W². -/
theorem StemWen.eqvGen_passWen (h : StemWen d v w b) :
    Relation.EqvGen WenRel d (passWen v d) := by
  have hT : (twist (potOf false [v] []) d).Valid := h.valid.twist _
  have h1 : Relation.EqvGen WenRel (twist (potOf false [v] []) d) d := by
    have hr := reflTransGen_twist_potOf h.valid false [] List.nodup_nil (by simp) [v]
      (List.nodup_singleton v) (by simp [h.vertex_lt])
    rw [twist_potOf_false] at hr
    exact Relation.EqvGen.reflTransGen_le_eqvGen WenRel _ _ hr
  refine (h1.symm _ _).trans _ _ _ (eqvGen_of_cancelWens_eq hT h.valid_passWen ?_)
  have hsep := ArrowFlow.sep2_of_valid h.valid
  have hv : twistTypes (potOf false [v] []) d.vertices = d.vertices.modify v not := by
    refine List.ext_getElem (by rw [length_twistTypes, List.length_modify]) fun i h1 h2 => ?_
    rw [length_twistTypes] at h1
    rw [getElem_twistTypes _ _ h1, potOf_leg, List.getElem_modify]
    by_cases hi : i = v
    · subst hi; simp
    · simp [hi, Ne.symm hi]
  have hs : (twist (potOf false [v] []) d).strands.map (fun s => (s.1, cancelWens s.2.1, s.2.2)) =
      (passWen v d).strands.map fun s => (s.1, cancelWens s.2.1, s.2.2) := by
    rw [h.strands_passWen]
    change ((twistEnds _ d).strands.map _) = _
    unfold twistEnds setStrands
    rw [strands_mk, List.map_map, List.map_map]
    refine List.map_congr_left fun s hs => ?_
    simp only [Function.comp_apply]
    have hoff : ∀ ε : End, (∀ l, ε ≠ End.leg v l) → potOf false [v] [] ε = false := by
      intro ε hε
      induction ε using End.cases' with
      | tangle i => rfl
      | leg u l =>
        rw [potOf_leg]
        exact decide_eq_false fun e => hε l (by rw [List.mem_singleton.1 e])
      | cap k => rfl
    by_cases h0 : s.1 = End.leg v 0
    · have e : s = (End.leg v 0, Mark.wen :: w, b) := hsep.eq_of_start hs h.mem_strands h0
      subst e
      have hb : ∀ l, b ≠ End.leg v l := fun l e => by
        by_cases hl : l = 0
        · subst hl
          exact ArrowFlow.start_ne_stop_of_valid h.valid h.mem_strands h.mem_strands e.symm
        · exact h.ne_leg l hl e
      rw [if_pos rfl]
      simp [potOf_leg, hoff b hb, cancelWens_pair]
    · have n0 : ∀ l, s.1 ≠ End.leg v l := fun l e => by
        by_cases hl : l = 0
        · exact h0 (hl ▸ e)
        · refine h.not_starts ?_ (List.mem_map.2 ⟨s, hs, e⟩)
          revert hl; fin_cases l <;> simp
      rw [if_neg h0, hoff _ n0]
      by_cases e12 : s.2.2 = End.leg v 1 ∨ s.2.2 = End.leg v 2
      · rw [if_pos e12]
        rcases e12 with e | e <;> simp [e, potOf_leg]
      · rw [if_neg e12, hoff _ fun l e => ?_]
        · simp
        · fin_cases l
          · exact ArrowFlow.start_ne_stop_of_valid h.valid h.mem_strands hs e.symm
          · exact e12 (Or.inl e)
          · exact e12 (Or.inr e)
  unfold mapWords setLoops setStrands
  simp only [ends_mk, vertices_mk, caps_mk, strands_mk, chords_mk]
  rw [hs]
  change Diagram.mk d.ends (twistTypes _ d.vertices) d.caps _ _ d.chords = _
  rw [hv]
  rfl

/-- The copies of a mark do not change when a wen at the start of the doubled edge passes the
vertex. -/
theorem unzipMark_wen_cons (signs : List Bool) (t : Bool) (w : List Mark) (o : Bool) (x : Mark) :
    unzipMark signs (!t) w o x = unzipMark signs t (Mark.wen :: w) o x := by
  have hp : ∀ z, z ≠ Mark.wen → ((!t) != wenParityTo w z) =
      (t != wenParityTo (Mark.wen :: w) z) := by
    intro z hz
    have e : wenParityTo (Mark.wen :: w) z = !wenParityTo w z := by
      unfold wenParityTo
      rw [List.takeWhile_cons_of_pos (by simpa using hz.symm)]
      rw [show ∀ l, wenCount (Mark.wen :: l) = wenCount l + 1 from fun _ => List.count_cons_self,
        ← decide_not, decide_eq_decide]
      omega
    rw [e]
    cases t <;> cases wenParityTo w z <;> rfl
  rcases x with (k | k) | ⟨⟩
  · change unzipMark _ _ _ _ (Mark.over k) = unzipMark _ _ _ _ (Mark.over k)
    rw [unzipMark_over, unzipMark_over, hp _ (under_ne_wen k)]
    simp [under_ne_wen]
  · change unzipMark _ _ _ _ (Mark.under k) = unzipMark _ _ _ _ (Mark.under k)
    rw [unzipMark_under, unzipMark_under, hp _ (over_ne_wen k)]
    simp [over_ne_wen]
  · rfl

/-- Erasing the stem after its first mark is removed leaves the other edges. -/
theorem StemWen.setStrands_erase_dropAt (h : StemWen d v w b) {τ : Type}
    (φ : List Mark → List Mark) (cs : List τ) :
    ((dropAt (End.leg v 0) d).reword φ cs).setStrands
        (((dropAt (End.leg v 0) d).reword φ cs).strands.erase (End.leg v 0, φ w, b)) =
      (d.reword φ cs).setStrands
        ((d.reword φ cs).strands.erase (End.leg v 0, φ (Mark.wen :: w), b)) := by
  have hD : (dropAt (End.leg v 0) d).strandFrom (End.leg v 0) = some (End.leg v 0, w, b) := by
    rw [dropAt_eq_edit, strandFrom_edit id (dropStrand_ends _), h.strandFrom]
    simp [dropStrand]
  have e1 := erase_strandFrom_reword φ cs hD
  have e2 := erase_strandFrom_reword φ cs h.strandFrom
  rw [← e1, ← e2]
  refine congrArg (fun D => Diagram.reword φ cs D) ?_
  have hsep := ArrowFlow.sep2_of_valid h.valid
  have hst : (dropAt (End.leg v 0) d).strands.erase (End.leg v 0, w, b) =
      d.strands.erase (End.leg v 0, Mark.wen :: w, b) := by
    have ex := map_erase_of_find? (dropStrand (End.leg v 0))
      (fun s : Strand => decide (s.1 = End.leg v 0)) d.strands _ (by
        simp only [(dropStrand_ends _ _).1]
        exact h.strandFrom)
    have hdrop : dropStrand (End.leg v 0) (End.leg v 0, Mark.wen :: w, b) =
        (End.leg v 0, w, b) := by simp [dropStrand]
    rw [hdrop] at ex
    rw [dropAt_eq_edit, strands_edit, ← ex]
    conv_rhs => rw [← List.map_id' (d.strands.erase (End.leg v 0, Mark.wen :: w, b))]
    refine List.map_congr_left fun s hs => ?_
    have hs' := List.mem_of_mem_erase hs
    have n1 : s.1 ≠ End.leg v 0 := fun e => by
      have := hsep.eq_of_start hs' h.mem_strands e
      subst this
      exact (List.Nodup.not_mem_erase (List.Nodup.of_map (fun t : Strand => t.1)
        (HasSkeleton.nodup_starts h.valid.1))) hs
    have n2 : s.2.2 ≠ End.leg v 0 := fun e =>
      ArrowFlow.start_ne_stop_of_valid h.valid h.mem_strands hs' e.symm
    simp [dropStrand, n1, n2]
  unfold setStrands
  rw [hst]
  rfl

/-- Changing the type of the vertex of an unzipped edge between two vertices does not change
the unzip. -/
theorem edgeUnzipWith_setVertices_modify {B : Diagram Bool} {v' : ℕ} (hvv : v ≠ v') {s : Strand}
    (hs : B.strandFrom (End.leg v 0) = some s) (wi wo : List Mark) :
    edgeUnzipWith v v' wi wo (B.setVertices (B.vertices.modify v not)) =
      edgeUnzipWith v v' wi wo B := by
  have hsome : (B.strandFrom (End.leg v 0)).isSome := by rw [hs]; rfl
  have hrest : edgeRest v (B.setVertices (B.vertices.modify v not)) =
      (edgeRest v B).setVertices (B.vertices.modify v not) := by
    unfold edgeRest
    rw [hs, show (B.setVertices (B.vertices.modify v not)).strandFrom (End.leg v 0) = some s
      from hs]
    rfl
  have hrv : (edgeRest v B).vertices = B.vertices := by
    unfold edgeRest
    rw [hs]
    rfl
  have hdel : ((B.vertices.modify v not).eraseIdx (max v v')).eraseIdx (min v v') =
      (B.vertices.eraseIdx (max v v')).eraseIdx (min v v') := by
    rcases Nat.lt_or_gt_of_ne hvv with hlt | hlt
    · rw [max_eq_right hlt.le, min_eq_left hlt.le,
        eraseIdx_modify_of_ne not B.vertices hvv]
      have e : shiftDown [v'] v = v := by simp [shiftDown, hlt.le]
      rw [e, eraseIdx_modify_self]
    · rw [max_eq_left hlt.le, eraseIdx_modify_self]
  rw [edgeUnzipWith_eq_edgeGlue hsome, edgeUnzipWith_eq_edgeGlue
    (d := B.setVertices (B.vertices.modify v not)) hsome, hrest, edgeGlue_setVertices, hdel,
    ← hrv, ← vertices_edgeGlue v v' wi wo (edgeRest v B)]
  generalize edgeGlue v v' wi wo (edgeRest v B) = G
  rfl

/-- Changing the type of the vertex of an unzipped capped edge does not change the unzip. -/
theorem discUnzipWith_setVertices_modify {B : Diagram Bool} {c : ℕ} {s : Strand}
    (hs : B.strandFrom (End.leg v 0) = some s) (wi wo : List Mark) :
    discUnzipWith v c wi wo (B.setVertices (B.vertices.modify v not)) =
      discUnzipWith v c wi wo B := by
  rw [discUnzipWith_setVertices (by rw [hs]; rfl), eraseIdx_modify_self, discUnzipWith_of hs]
  rfl

/-- The unzipped diagrams before and after the wen passes the vertex, for an unzip of the stem
that does not see the type of its vertex. -/
theorem StemWen.same_unzipCopies (h : StemWen d v w b) {p : ℕ}
    {U : List Mark → List Mark → Diagram Bool → Diagram Bool}
    (hU : StemUnzip (passWen v d) v p U)
    (hUv : ∀ (B : Diagram Bool) (s : Strand), B.strandFrom (End.leg v 0) = some s →
      ∀ wi wo, U wi wo (B.setVertices (B.vertices.modify v not)) = U wi wo B) :
    Same (unzipCopies U v (passWen v d)) (unzipCopies U v d) := by
  set t := d.vertices.getD v true with ht
  set fI := unzipMark d.chords t (Mark.wen :: w) false with hfI
  set fO := unzipMark d.chords t (Mark.wen :: w) true with hfO
  set cs4 := d.chords ++ d.chords ++ d.chords ++ d.chords
  set vs := d.vertices.modify v not with hvs
  set D₀ := (dropAt (End.leg v 0) d).setVertices vs with hD₀
  set B₀ := D₀.reword (fun u => u.flatMap fI) cs4 with hB₀
  have htv : (passWen v d).vertices.getD v true = !t := by
    change vs.getD v true = _
    rw [hvs, ht, List.getD_eq_getElem _ _ (by rw [List.length_modify]; exact h.vertex_lt),
      List.getD_eq_getElem _ _ h.vertex_lt, List.getElem_modify, if_pos rfl]
  have hf : ∀ o, unzipMark d.chords (!t) w o = unzipMark d.chords t (Mark.wen :: w) o :=
    fun o => funext fun x => unzipMark_wen_cons d.chords t w o x
  have hch : (passWen v d).chords = d.chords := rfl
  rw [unzipCopies_eq h.strandFrom_passWen, unzipCopies_eq h.strandFrom, htv, hch, ← ht]
  simp only [hf, ← hfI, ← hfO]
  have hwI : (Mark.wen :: w).flatMap fI = Mark.wen :: w.flatMap fI := rfl
  have hwO : (Mark.wen :: w).flatMap fO = Mark.wen :: w.flatMap fO := rfl
  have e1 : End.leg v 1 ∉ D₀.starts := by
    change End.leg v 1 ∉ (dropAt (End.leg v 0) d).starts
    rw [dropAt_eq_edit, starts_edit id (dropStrand_ends _)]
    exact h.not_starts (Or.inl rfl)
  have e2 : End.leg v 2 ∉ (insertAt (End.leg v 1) Mark.wen D₀).starts := by
    rw [(sameEnds_insertAt _ _ _).starts_eq]
    change End.leg v 2 ∉ (dropAt (End.leg v 0) d).starts
    rw [dropAt_eq_edit, starts_edit id (dropStrand_ends _)]
    exact h.not_starts (Or.inr rfl)
  have eA : (passWen v d).reword (fun u => u.flatMap fI) cs4 =
      insertAt (End.leg v 2) Mark.wen (insertAt (End.leg v 1) Mark.wen B₀) := by
    unfold passWen
    rw [reword_insertAt_stop e2, reword_insertAt_stop e1]
    rfl
  have hP : SameEnds (passWen v d) B₀ := by
    have h0 : SameEnds D₀ (passWen v d) :=
      (sameEnds_insertAt _ _ _).trans (sameEnds_insertAt _ _ _)
    exact SameEnds.trans ⟨h0.1.symm, h0.2.1.symm, h0.2.2.1.symm, h0.2.2.2.symm⟩
      (sameEnds_reword _ _ D₀)
  rw [eA, hwI, hwO]
  refine ((hU.outer _ (hP.trans (sameEnds_insertAt _ _ B₀)) Mark.wen _ _).trans
    (hU.inner _ hP Mark.wen _ _)).trans (Same.of_eq ?_)
  have hs0 : B₀.strandFrom (End.leg v 0) = some (End.leg v 0, w.flatMap fI, b) := by
    rw [hB₀, strandFrom_reword]
    change ((dropAt (End.leg v 0) d).strandFrom (End.leg v 0)).map _ = _
    rw [dropAt_eq_edit, strandFrom_edit id (dropStrand_ends _), h.strandFrom]
    simp [dropStrand]
  have hsd : (d.reword (fun u => u.flatMap fI) cs4).strandFrom (End.leg v 0) =
      some (End.leg v 0, (Mark.wen :: w).flatMap fI, b) := by
    rw [strandFrom_reword, h.strandFrom]; rfl
  rw [← hUv _ _ hsd]
  refine hU.congr _ ((d.reword (fun u => u.flatMap fI) cs4).setVertices vs) _
    (End.leg v 0, (Mark.wen :: w).flatMap fI, b) hs0 hsd ?_ _ _
  exact congrArg (fun D : Diagram Bool => D.setVertices vs)
    (h.setStrands_erase_dropAt (fun u => u.flatMap fI) cs4)

theorem StemWen.edgeUnzippable {v' : ℕ} (h : StemWen d v w (End.leg v' 0))
    (hu : EdgeUnzippable v v' d) : EdgeUnzippable v v' (passWen v d) := by
  have hse := sameEnds_passWen v d
  obtain ⟨hvv, h1, h2, h1', h2', u, hu', hp⟩ := hu
  rw [h.strandFrom] at hu'
  cases hu'
  refine ⟨hvv, by rw [hse.isOut_eq]; exact h1, by rw [hse.isOut_eq]; exact h2,
    by rw [hse.strandFrom_isSome]; exact h1', by rw [hse.strandFrom_isSome]; exact h2',
    w, h.strandFrom_passWen, ?_⟩
  have e : wenCount (Mark.wen :: w) = wenCount w + 1 := List.count_cons_self ..
  have hv' : (passWen v d).vertices.getD v' true = d.vertices.getD v' true := by
    change (d.vertices.modify v not).getD v' true = _
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_modify]
    simp [hvv]
  have hvt : (passWen v d).vertices.getD v true = !d.vertices.getD v true := by
    change (d.vertices.modify v not).getD v true = _
    rw [List.getD_eq_getElem _ _ (by rw [List.length_modify]; exact h.vertex_lt),
      List.getD_eq_getElem _ _ h.vertex_lt, List.getElem_modify, if_pos rfl]
  rw [hv', hvt]
  rw [e] at hp
  revert hp
  cases d.vertices.getD v true <;> cases d.vertices.getD v' true <;> simp <;> omega

theorem StemWen.discUnzippable {c : ℕ} (h : StemWen d v w (End.cap c))
    (hu : DiscUnzippable v c d) : DiscUnzippable v c (passWen v d) :=
  ⟨by rw [(sameEnds_passWen v d).isOut_eq]; exact hu.1,
    by rw [(sameEnds_passWen v d).isOut_eq]; exact hu.2.1, w, h.strandFrom_passWen⟩

/-- **The unzip of an edge between two vertices does not see the wen pass its vertex.** -/
theorem StemWen.same_edgeUnzipFrom {v' : ℕ} (h : StemWen d v w (End.leg v' 0))
    (hu : EdgeUnzippable v v' d) :
    Same (edgeUnzipFrom v (passWen v d)) (edgeUnzipFrom v d) := by
  rw [edgeUnzipFrom_eq_unzipCopies (h.edgeUnzippable hu), edgeUnzipFrom_eq_unzipCopies hu]
  exact (h.same_unzipCopies (stemUnzip_edge h.valid_passWen (h.edgeUnzippable hu)
    h.strandFrom_passWen)
    fun B s hs wi wo => edgeUnzipWith_setVertices_modify hu.1 hs wi wo).compact

/-- **The unzip of a capped edge does not see the wen pass its vertex.** -/
theorem StemWen.same_discUnzipFrom {c : ℕ} (h : StemWen d v w (End.cap c))
    (hu : DiscUnzippable v c d) :
    Same (discUnzipFrom v (passWen v d)) (discUnzipFrom v d) := by
  rw [discUnzipFrom_eq_unzipCopies (h.discUnzippable hu), discUnzipFrom_eq_unzipCopies hu]
  exact (h.same_unzipCopies (stemUnzip_disc h.valid_passWen (h.discUnzippable hu) (wenCount w))
    fun B s hs wi wo => discUnzipWith_setVertices_modify hs wi wo).compact

end Diagram

end WFoamB
