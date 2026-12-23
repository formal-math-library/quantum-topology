import Canon.Lemmas.WFoam.SKTG.OpenedSwitch
import Canon.Lemmas.WFoam.RelSpan.EdgeGlue

/-!
# The unzip of an edge on the diagrams with the closed components cut open

The unzip of an edge between two vertices does not move the tangle ends, so an arrow end that
slides across a pair of ends slides across it in every term of the unzip: the unzip of arrow
diagrams acts on the diagrams with the closed components cut open.

## Main results

* `WFoamB.Diagram.SameEdges.edgeUnzippable`: the edges that can be unzipped.
* `WFoamB.ArrowSpace.exists_openedEdgeUnzip`: the unzip, as a linear map.
-/

namespace WFoamB

open Diagram ArrowFlow

namespace Diagram

variable {σ τ : Type}

/-- Diagrams without wens on one skeleton have the same edges to unzip. -/
theorem SameEdges.edgeUnzippable {d : Diagram σ} {d' : Diagram τ} (h : SameEdges d d')
    (hd' : d'.HasSkeleton) (hw : d.WenFree) (hw' : d'.WenFree) {v v' : ℕ}
    (hu : EdgeUnzippable v v' d) : EdgeUnzippable v v' d' := by
  obtain ⟨h0, h1, h2, h3, h4, w, hs, hp⟩ := hu
  obtain ⟨w', hs'⟩ := h.exists_strandFrom hd' hs
  have hz : ∀ {υ : Type} {x : Diagram υ}, x.WenFree → ∀ {s : Strand} {e : End},
      x.strandFrom e = some s → wenCount s.2.1 = 0 := fun {υ x} hx {s e} he =>
    List.count_eq_zero.2 fun hm => hx (Diagram.mem_marks.2
      (Or.inl ⟨s, List.mem_of_find?_eq_some he, hm⟩))
  refine ⟨h0, (h.isOut_eq _).trans h1, (h.isOut_eq _).trans h2,
    (h.isSome_strandFrom _).trans h3, (h.isSome_strandFrom _).trans h4, w', hs', ?_⟩
  rw [h.2.1, hz hw' hs']
  rwa [hz hw hs] at hp

end Diagram

namespace ArrowSpace

variable {K : Type*} [Field K]

/-- The unzip of arrow diagrams on a diagram with an edge between two vertices to unzip. -/
theorem aux_unzip_of_edge {D : Diagram Unit} (hD : D.Valid) {v v' : ℕ}
    (hu : EdgeUnzippable v v' D) {w : List Mark}
    (hs : D.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0)) :
    aux K true (Sum.inl (Sum.inr (Sum.inl (End.leg v 0)))) (of K true D) =
      ((ArrowOp.splitWord w).map fun p => of K true (edgeUnzipWith v v' p.1 p.2 D)).sum := by
  rw [aux_of K true _ hD]
  show ((ArrowOp.unzip (End.leg v 0) D).map _).sum = _
  have e : ArrowOp.unzip (End.leg v 0) D = ArrowOp.unzipFrom v D := by
    unfold ArrowOp.unzip
    show (if (0 : Leg) = 0 then _ else _) = _
    rw [if_pos rfl, hs]
  rw [e, ArrowOp.unzipFrom_of_leg hs, if_pos ⟨rfl, hu⟩, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun p _ => by simp)

/-- An arrow end put last before a tangle end stays there when an edge is unzipped. -/
theorem edgeUnzipWith_appendAt_tangle {B : Diagram Unit} (hB : B.HasSkeleton) {v v' : ℕ}
    (hu : EdgeUnzippable v v' B) {i : ℕ} (hi : End.tangle i ∈ B.stops) (m : Mark)
    (wi wo : List Mark) :
    edgeUnzipWith v v' wi wo (appendAt (End.tangle i) m B) =
      appendAt (End.tangle i) m (edgeUnzipWith v v' wi wo B) := by
  obtain ⟨-, -, -, -, -, w, hs, -⟩ := id hu
  have hne : ∀ (a : ℕ) (l : Leg), End.tangle i ≠ End.leg a l := fun a l e => by cases e
  have hZ := EdgeCut.of_edgeUnzippable hB hu
  have hsome : (B.strandFrom (End.leg v 0)).isSome := by rw [hs]; rfl
  have h1 : End.tangle i ∉ B.starts := fun h => hB.not_mem_stops h hi
  have h1' : (insertAt (End.tangle i) m B).strandFrom (End.leg v 0) =
      some (End.leg v 0, w, End.leg v' 0) := by
    rw [insertAt_eq_edit, strandFrom_edit id (insertStrand_ends _ m), hs]
    unfold insertStrand
    simp only [Option.map_some]
    rw [if_neg (Ne.symm (hne _ _)), if_neg (Ne.symm (hne _ _))]
  have hm : End.tangle i ∈ (edgeRest v B).stops := by
    unfold edgeRest
    rw [hs]
    obtain ⟨t, ht, hte⟩ := List.mem_map.1 hi
    exact List.mem_map.2 ⟨t, (List.mem_erase_of_ne fun e => hne v' 0 (by rw [← hte, e])).2 ht, hte⟩
  have h1r : End.tangle i ∉ (edgeRest v B).starts := fun h => hZ.2.2.2.1 _ h hm
  rw [← insertAt_eq_appendAt h1, edgeUnzipWith_eq_edgeGlue (by rw [h1']; rfl),
    edgeUnzipWith_eq_edgeGlue hsome, edgeRest_insertAt, insertAt_eq_appendAt h1r]
  exact edgeGlue_appendAt hZ (fun l => ⟨hne v l, hne v' l⟩) m wi wo

/-- An arrow end put first after a tangle end stays there when an edge is unzipped. -/
theorem edgeUnzipWith_prependAt_tangle {B : Diagram Unit} (hB : B.HasSkeleton) {v v' : ℕ}
    (hu : EdgeUnzippable v v' B) {i : ℕ} (hi : End.tangle i ∈ B.starts) (m : Mark)
    (wi wo : List Mark) :
    edgeUnzipWith v v' wi wo (prependAt (End.tangle i) m B) =
      prependAt (End.tangle i) m (edgeUnzipWith v v' wi wo B) := by
  obtain ⟨-, -, -, -, -, w, hs, -⟩ := id hu
  have hne : ∀ (a : ℕ) (l : Leg), End.tangle i ≠ End.leg a l := fun a l e => by cases e
  have hZ := EdgeCut.of_edgeUnzippable hB hu
  have hsome : (B.strandFrom (End.leg v 0)).isSome := by rw [hs]; rfl
  have h1 : End.tangle i ∉ B.stops := fun h => hB.not_mem_stops hi h
  have h1' : (insertAt (End.tangle i) m B).strandFrom (End.leg v 0) =
      some (End.leg v 0, w, End.leg v' 0) := by
    rw [insertAt_eq_edit, strandFrom_edit id (insertStrand_ends _ m), hs]
    unfold insertStrand
    simp only [Option.map_some]
    rw [if_neg (Ne.symm (hne _ _)), if_neg (Ne.symm (hne _ _))]
  have hm : End.tangle i ∈ (edgeRest v B).starts := by
    unfold edgeRest
    rw [hs]
    obtain ⟨t, ht, hte⟩ := List.mem_map.1 hi
    exact List.mem_map.2 ⟨t, (List.mem_erase_of_ne fun e => hne v 0 (by rw [← hte, e])).2 ht, hte⟩
  have h1r : End.tangle i ∉ (edgeRest v B).stops := fun h => hZ.2.2.2.1 _ hm h
  rw [← insertAt_eq_prependAt h1, edgeUnzipWith_eq_edgeGlue (by rw [h1']; rfl),
    edgeUnzipWith_eq_edgeGlue hsome, edgeRest_insertAt, insertAt_eq_prependAt h1r]
  exact edgeGlue_prependAt hZ (fun l => ⟨hne v l, hne v' l⟩) m wi wo

/-- **The unzip of an edge** between two vertices acts on the diagrams with the closed
components cut open as the unzip of arrow diagrams. -/
theorem exists_openedEdgeUnzip {F : Diagram Unit} (hFw : F.WenFree) {v v' : ℕ}
    (hu : EdgeUnzippable v v' F) :
    ∃ U : Opened K →ₗ[K] Opened K, ∀ D : Diagram Unit, D.Valid → D.WenFree → SameEdges F D →
      U (toOpened K (of K true D)) = toOpened K
        (aux K true (Sum.inl (Sum.inr (Sum.inl (End.leg v 0)))) (of K true D)) := by
  have hq : ∀ D D' : Diagram Unit, SameEdges D D' → (SameEdges F D' ↔ SameEdges F D) :=
    fun D D' h => ⟨fun h' => h'.trans h.symm, fun h' => h'.trans h⟩
  obtain ⟨U, hU⟩ := exists_opened_desc (M := Opened K) _ hq
    (toOpened K ∘ₗ aux K true (Sum.inl (Sum.inr (Sum.inl (End.leg v 0)))))
    fun D hD hw hDq k h0 hk hev h1 h2 m hm => by
      have hmw : m ≠ Mark.wen := fun e => hw (e ▸ hm)
      set B := D.bindMarks (rmF m) with hBdef
      have hBs : SameEdges D B := sameEdges_bindMarks _ D
      have hB : B.HasSkeleton := by
        show B.strandEnds.Perm _
        rw [hBdef, strandEnds_bindMarks]
        exact hD.1
      have hBw : B.WenFree := (wenFree_bindMarks_iff _ D fun z => by
        unfold rmF
        split_ifs with h
        · simp [h, hmw]
        · simp [eq_comm]).2 hw
      have hBu := (hDq.trans hBs).edgeUnzippable hB hFw hBw hu
      have hstop : End.tangle k ∈ B.stops := hBs.stops_perm.mem_iff.2 (isOut_iff.1 h1)
      have hstart : End.tangle (k + 1) ∈ B.starts := by
        have hmem : End.tangle (k + 1) ∈ D.strandEnds :=
          hD.1.mem_iff.2 (by simpa [skeletonEnds] using Or.inl ⟨k + 1, by omega, rfl⟩)
        simp only [strandEnds, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
          or_false] at hmem
        obtain ⟨t, ht, e | e⟩ := hmem
        · exact hBs.starts_perm.mem_iff.2 (List.mem_map.2 ⟨t, ht, e.symm⟩)
        · exact absurd (isOut_iff.2 (List.mem_map.2 ⟨t, ht, e.symm⟩))
            (Bool.eq_false_iff.1 h2)
      obtain ⟨e1, e2⟩ := slide_eq_insertAt hD h1 h2 m
      obtain ⟨-, -, -, -, -, w, hs, -⟩ := id hBu
      have hX : ∀ X : Diagram Unit, X.Valid → X.WenFree → SameEdges B X →
          X.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0) →
          toOpened K (aux K true (Sum.inl (Sum.inr (Sum.inl (End.leg v 0)))) (of K true X)) =
            ((ArrowOp.splitWord w).map fun p =>
              toOpened K (of K true (edgeUnzipWith v v' p.1 p.2 X))).sum :=
          fun X hv hxw hxs he => by
        rw [aux_unzip_of_edge hv (hxs.edgeUnzippable hv.1 hBw hxw hBu) he, map_list_sum,
          List.map_map]
        rfl
      have hk1 : ∃ t ∈ D.strands, t.1 = End.tangle k ∨ t.2.2 = End.tangle k :=
        (List.mem_map.1 (isOut_iff.1 h1)).imp fun t ht => ⟨ht.1, Or.inr ht.2⟩
      have hk2 : ∃ t ∈ D.strands, t.1 = End.tangle (k + 1) ∨ t.2.2 = End.tangle (k + 1) :=
        (List.mem_map.1 (hBs.starts_perm.mem_iff.1 hstart)).imp fun t ht => ⟨ht.1, Or.inl ht.2⟩
      have hv1 : (appendAt (End.tangle k) m B).Valid :=
        e1 ▸ valid_insertAt_rmF hD hmw hm hk1
      have hv2 : (prependAt (End.tangle (k + 1)) m B).Valid :=
        e2 ▸ valid_insertAt_rmF hD hmw hm hk2
      have hw1 : (appendAt (End.tangle k) m B).WenFree :=
        e1 ▸ (wenFree_insertAt_iff hmw B).2 hBw
      have hw2 : (prependAt (End.tangle (k + 1)) m B).WenFree :=
        e2 ▸ (wenFree_insertAt_iff hmw B).2 hBw
      have hsA : (appendAt (End.tangle k) m B).strandFrom (End.leg v 0) =
          some (End.leg v 0, w, End.leg v' 0) := by
        rw [e1, insertAt_eq_edit, strandFrom_edit id (insertStrand_ends _ m), hs]
        simp [insertStrand, End.leg, End.tangle]
      have hsP : (prependAt (End.tangle (k + 1)) m B).strandFrom (End.leg v 0) =
          some (End.leg v 0, w, End.leg v' 0) := by
        rw [e2, insertAt_eq_edit, strandFrom_edit id (insertStrand_ends _ m), hs]
        simp [insertStrand, End.leg, End.tangle]
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        hX _ hv1 hw1 (sameEdges_appendAt _ m _) hsA, hX _ hv2 hw2 (sameEdges_prependAt _ m _) hsP]
      refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
      rw [edgeUnzipWith_appendAt_tangle hB hBu hstop,
        edgeUnzipWith_prependAt_tangle hB hBu hstart]
      set Y := edgeUnzipWith v v' p.1 p.2 B with hY
      have hYv : (appendAt (End.tangle k) m Y).Valid := by
        rw [hY, ← edgeUnzipWith_appendAt_tangle hB hBu hstop]
        exact valid_edgeUnzipWith hv1
          ((sameEdges_appendAt _ m B).edgeUnzippable hv1.1 hBw hw1 hBu) hsA hp
      have hsome : (B.strandFrom (End.leg v 0)).isSome := by rw [hs]; rfl
      have hZ := EdgeCut.of_edgeUnzippable hB hBu
      have hYm : Y.marks.Perm (p.1 ++ (p.2 ++ (edgeRest v B).marks)) := by
        rw [hY, edgeUnzipWith_eq_edgeGlue hsome]
        exact marks_edgeGlue_perm v v' p.1 p.2 _
      have hYB : ∀ z ∈ Y.marks, z ∈ B.marks := fun z hz => by
        have hwB : ∀ z ∈ w, z ∈ B.marks := fun z hz =>
          Diagram.mem_marks.2 (Or.inl ⟨_, List.mem_of_find?_eq_some hs, hz⟩)
        rcases List.mem_append.1 (hYm.mem_iff.1 hz) with h | h
        · exact hwB z ((ArrowOp.mem_of_mem_splitWord hp z).1 (Or.inl h))
        rcases List.mem_append.1 h with h | h
        · exact hwB z ((ArrowOp.mem_of_mem_splitWord hp z).1 (Or.inr h))
        unfold edgeRest at h
        rw [hs] at h
        rcases Diagram.mem_marks.1 h with ⟨s, hsm, hx⟩ | hx
        · exact Diagram.mem_marks.2 (Or.inl ⟨s, List.mem_of_mem_erase hsm, hx⟩)
        · exact Diagram.mem_marks.2 (Or.inr hx)
      have hmB : m ∉ B.marks := fun h => by
        rw [hBdef, marks_bindMarks] at h
        obtain ⟨z, -, hz⟩ := List.mem_flatMap.1 h
        unfold rmF at hz
        split_ifs at hz with he <;> simp_all
      have hrm : (appendAt (End.tangle k) m Y).bindMarks (rmF m) = Y := by
        have hf : ∀ l : List Mark, (∀ z ∈ l, z ∈ Y.marks) → l.flatMap (rmF m) = l :=
          fun l hl => by
            rw [flatMap_rmF]
            exact List.filter_eq_self.2 fun x hx =>
              decide_eq_true fun e => hmB (hYB _ (e ▸ hl x hx))
        conv_rhs => rw [← mk_eta Y]
        simp only [Diagram.appendAt, Diagram.bindMarks, setStrands, setLoops, strands_mk,
          loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk, List.map_map]
        congr 1
        · refine (List.map_congr_left fun s hs' => ?_).trans (List.map_id _)
          simp only [Function.comp_apply, id]
          have := hf s.2.1 fun z hz => Diagram.mem_marks.2 (Or.inl ⟨s, hs', hz⟩)
          split_ifs <;> simp [List.flatMap_append, this, rmF]
        · refine (List.map_congr_left fun s hs' => ?_).trans (List.map_id _)
          exact hf s fun z hz => Diagram.mem_marks.2 (Or.inr ⟨s, hs', hz⟩)
      have hne : ∀ i a (l : Leg), End.tangle i ≠ End.leg a l := fun i a l e => by cases e
      have hrest : ∀ i, (End.tangle i ∈ B.stops → End.tangle i ∈ (edgeRest v B).stops) ∧
          (End.tangle i ∈ (edgeRest v B).stops → End.tangle i ∈ B.stops) := fun i => by
        unfold edgeRest
        rw [hs]
        have := (mem_erase_ends hB (List.mem_of_find?_eq_some hs) (End.tangle i)).2
        exact ⟨fun h => this.2 ⟨h, hne i v' 0⟩, fun h => (this.1 h).1⟩
      have hout : ∀ i, (appendAt (End.tangle k) m Y).isOut (End.tangle i) =
          B.isOut (End.tangle i) := fun i => by
        rw [(sameEdges_appendAt _ m Y).isOut_eq, hY, edgeUnzipWith_eq_edgeGlue hsome,
          ← show End.map id (shiftDown [v, v']) id (End.tangle i) = End.tangle i from rfl,
          isOut_edgeGlue hZ fun l => ⟨hne i v l, hne i v' l⟩]
        rw [Bool.eq_iff_iff, isOut_iff, isOut_iff]
        exact ⟨(hrest i).2, (hrest i).1⟩
      have hends : (appendAt (End.tangle k) m Y).ends = D.ends :=
        ((sameEdges_appendAt _ m Y).1.trans (by
          rw [hY]
          exact (counts_edgeUnzipWith hs v' p.1 p.2).1)).trans hBs.1
      have hYw : (appendAt (End.tangle k) m Y).WenFree := by
        have hk' : End.tangle k ∉ Y.starts := fun h =>
          HasSkeleton.not_mem_stops hYv.1 ((sameEdges_appendAt _ m Y).starts_perm.mem_iff.2 h)
            (isOut_iff.1 ((hout k).trans ((hBs.isOut_eq _).trans h1)))
        rw [← insertAt_eq_appendAt hk']
        exact (wenFree_insertAt_iff hmw Y).2 fun h => hBw (hYB _ h)
      have hmem : m ∈ (appendAt (End.tangle k) m Y).marks := by
        obtain ⟨t, ht, hte⟩ := List.mem_map.1 ((sameEdges_appendAt _ m Y).stops_perm.mem_iff.1
          (isOut_iff.1 ((hout k).trans ((hBs.isOut_eq _).trans h1))))
        refine Diagram.mem_marks.2 (Or.inl ⟨_, List.mem_map.2 ⟨t, ht, rfl⟩, ?_⟩)
        rw [if_pos hte]
        simp
      have := toOpened_slide K hYv hYw h0 (hends ▸ hk) (hends ▸ hev)
        ((hout k).trans ((hBs.isOut_eq _).trans h1))
        ((hout _).trans ((hBs.isOut_eq _).trans h2)) hmem
      rwa [hrm] at this
  exact ⟨U, fun D _ hw hDq => hU D hw hDq⟩

end ArrowSpace

end WFoamB
