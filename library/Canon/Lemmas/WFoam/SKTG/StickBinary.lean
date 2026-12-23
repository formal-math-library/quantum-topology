import Canon.Lemmas.WFoam.SKTG.StickKill
import Canon.Lemmas.WFoam.SKTG.OpenedBinary
import Canon.Lemmas.WFoam.SKTG.UnionShape

/-!
# The stick-on on the diagrams with the closed components cut open

The stick-on by wiring diagrams does not see the slides across the pairs of its two inputs, nor
across the place of the stick-on when the second input is the image of a chord diagram under
`α`. So it gives a bilinear map of the diagrams with the closed components cut open.

## Main definitions

* `WFoamB.StickShape.stickMap`: the wiring diagrams applied beside the vertex.

## Main results

* `WFoamB.StickShape.stickMap_of`, `WFoamB.StickShape.stickMap_orientSum`.
* `WFoamB.StickShape.stickMap_slide_fst`, `WFoamB.StickShape.stickMap_slide_snd`,
  `WFoamB.StickShape.stickMap_slide_place`.
* `WFoamB.StickShape.exists_openedStick`: the bilinear map, for a place at an edge.
-/

namespace WFoamB.StickShape

open Diagram ChordRel ArrowFlow ArrowSpace
open IsFoamOf (toFoam)

variable (K : Type*) [Field K] (S : StickShape)

/-- The stick-on of the two diagrams side by side at a bare vertex, read modulo slides. -/
noncomputable def stickMap : Raw K true →ₗ[K] Opened K :=
  toOpened K ∘ₗ S.stickRewire K ∘ₗ
    (ArrowSpace.juxt K true).flip (ArrowSpace.of K true (S.vertexDiagram [] [] [] []))

variable {K} {A b E : Diagram Unit} {m : Mark}

/-- **The stick-on of two diagrams.** -/
theorem stickMap_of (hA : A.Valid) (hAb : A.boundary = S.bdA) (hb : b.Valid)
    (hbb : b.boundary = S.bdB) :
    ((S.closing (Diagram.juxt A b).vertices).finish (Diagram.juxt A b)).Valid ∧
      S.stickMap K (ArrowSpace.juxt K true (of K true A) (of K true b)) =
        toOpened K (of K true
          ((S.closing (Diagram.juxt A b).vertices).finish (Diagram.juxt A b))) := by
  have h := S.stickRewire_of (K := K) hA hAb hb hbb S.valid_bareVertex
  rw [S.marked_nil] at h
  refine ⟨h.1, ?_⟩
  unfold stickMap
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.flip_apply, h.2]

/-- Two marked diagrams closed up in one way are valid and free of wens with the inputs. -/
theorem wenFree_finish (hA : A.WenFree) (hb : b.WenFree) :
    ((S.closing (Diagram.juxt A b).vertices).finish (Diagram.juxt A b)).WenFree := fun h => by
  rcases List.mem_append.1 ((marks_juxt_perm A b).subset
    ((Closing.marks_finish_perm _ _).subset h)) with h | h
  · exact hA h
  · obtain ⟨z, hz, e⟩ := List.mem_map.1 h
    exact hb ((Mark.map_eq_wen _ z).1 e ▸ hz)

/-- The new number of an end of a pair. -/
theorem ren_pair {nv k : ℕ} (hk : k < S.endsA + 1 + 2 * S.inner) (hx : k ≠ S.place)
    (hy : k ≠ S.place + 1) (hN : k ≠ S.endsA) :
    S.ren nv (End.tangle k) = End.tangle (S.perm k) ∧ S.perm k < S.endsC :=
  ⟨by rw [S.ren_tangle, if_neg hx, if_neg hy, if_neg hN], (S.perm_joined hk).2.2.2 hx hy hN⟩

/-- A slide of either input across a pair becomes a slide of the result. -/
theorem toOpened_finish_slide {C : Diagram Unit} {vs : List Bool}
    (hC : (S.closing vs).Ready C) {i k : ℕ}
    (hx : (S.closing vs).Stays (End.tangle i) C) (hy : (S.closing vs).Stays (End.tangle (i + 1)) C)
    (hix : S.ren vs.length (End.tangle i) = End.tangle k)
    (hiy : S.ren vs.length (End.tangle (i + 1)) = End.tangle (k + 1))
    (h1 : C.isOut (End.tangle i) = true) (h2 : C.isOut (End.tangle (i + 1)) = false)
    (hv : ((S.closing vs).finish (appendAt (End.tangle i) m C)).Valid)
    (hw : ((S.closing vs).finish (appendAt (End.tangle i) m C)).WenFree)
    (h0 : 0 < k) (hk : k + 2 ≤ S.endsC) (he : Even (S.endsC - k)) :
    toOpened K (of K true ((S.closing vs).finish (appendAt (End.tangle i) m C))) =
      toOpened K (of K true ((S.closing vs).finish (prependAt (End.tangle (i + 1)) m C))) := by
  rw [Closing.finish_appendAt hC hx] at hv hw ⊢
  rw [Closing.finish_prependAt hC hy]
  rw [show (S.closing vs).ren = S.ren vs.length from rfl, hix] at hv hw
  rw [show (S.closing vs).ren = S.ren vs.length from rfl, hix, hiy]
  exact toOpened_slide_of_appendAt K hv hw h0 hk he
    (by rw [← hix]; exact (Closing.isOut_finish hC hx).trans h1)
    (by rw [← hiy]; exact (Closing.isOut_finish hC hy).trans h2)

/-- The two sides of a slide have one boundary. -/
theorem boundary_appendAt_prependAt (e : End) (m : Mark) (E : Diagram Unit) :
    (appendAt e m E).boundary = E.boundary ∧ (prependAt e m E).boundary = E.boundary :=
  ⟨(sameEdges_appendAt e m E).boundary_eq, (sameEdges_prependAt e m E).boundary_eq⟩

/-- Diagrams on one skeleton have their skeleta together. -/
theorem hasSkeleton_of_sameEdges {d d' : Diagram Unit} (h : SameEdges d d')
    (hd : d.HasSkeleton) : d'.HasSkeleton := by
  show d'.strandEnds.Perm _
  have e : d'.skeletonEnds = d.skeletonEnds := by
    simp only [skeletonEnds, h.1, h.2.1, h.2.2.1]
  rw [e]
  refine List.Perm.trans ?_ hd
  rw [List.perm_iff_count]
  intro x
  rw [count_strandEnds, count_strandEnds, h.starts_perm.count_eq, h.stops_perm.count_eq]

/-- A mark put first on the edge that starts at an end is added to the marks. -/
theorem marks_prependAt_perm {D : Diagram Unit} {e : End} (hn : D.starts.Nodup)
    (h : e ∈ D.starts) (m : Mark) : (prependAt e m D).marks.Perm (m :: D.marks) := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
  have hp := List.perm_cons_erase hs
  have hn' : ((s :: D.strands.erase s).map fun t : Strand => t.1).Nodup :=
    (hp.map fun t : Strand => t.1).nodup_iff.1 hn
  rw [List.map_cons, List.nodup_cons] at hn'
  have hid : (D.strands.erase s).map
      (fun t : Strand => if t.1 = s.1 then (t.1, m :: t.2.1, t.2.2) else t) = D.strands.erase s :=
    (List.map_congr_left fun t ht => if_neg fun e =>
      hn'.1 (List.mem_map.2 ⟨t, ht, e⟩)).trans (List.map_id' _)
  have h1 : ((prependAt s.1 m D).strands.map fun t : Strand => t.2.1).flatten.Perm
      (m :: (D.strands.map fun t : Strand => t.2.1).flatten) := by
    refine (((hp.map _).map _).flatten).trans ?_
    rw [List.map_cons, if_pos rfl, hid]
    refine List.Perm.trans ?_ ((hp.map _).flatten.cons m).symm
    simp only [List.map_cons, List.flatten_cons]
    exact List.Perm.refl _
  simp only [Diagram.marks, Diagram.words, List.flatten_append]
  exact h1.append_right _

/-- The other side of a slide is valid as well. -/
theorem valid_prependAt_of_appendAt {k : ℕ} (hE : E.HasSkeleton)
    (h1 : E.isOut (End.tangle k) = true) (h2 : E.isOut (End.tangle (k + 1)) = false)
    (hk : k + 1 < E.ends) (hv : (appendAt (End.tangle k) m E).Valid) :
    (prependAt (End.tangle (k + 1)) m E).Valid := by
  have hs : End.tangle (k + 1) ∈ E.starts := by
    obtain ⟨s, hs, hse⟩ := List.mem_flatMap.1 (hE.symm.subset (mem_skeletonEnds_tangle hk))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hse
    rcases hse with hse | hse
    · exact List.mem_map.2 ⟨s, hs, hse.symm⟩
    · rw [isOut_iff.2 (List.mem_map.2 ⟨s, hs, hse.symm⟩)] at h2
      cases h2
  refine ⟨hasSkeleton_of_sameEdges (sameEdges_prependAt _ m E) hE, ?_⟩
  refine ((List.Perm.filter _ ?_)).trans hv.2
  refine List.Perm.trans ?_
    (marks_appendAt_perm (HasSkeleton.nodup_stops hE) (isOut_iff.1 h1) m).symm
  exact marks_prependAt_perm (HasSkeleton.nodup_starts hE) hs m

/-- Directing the arrows of the second diagram is done before the juxtaposition. -/
theorem juxt_mapMarks_flipMark (hA : A.Valid) (T : Finset ℕ) :
    (Diagram.juxt A b).mapMarks (SKTG.flipMark (T.image (· + A.chords.length))) =
      Diagram.juxt A (b.mapMarks (SKTG.flipMark T)) := by
  have h := Diagram.juxt_flipMark (b := b) (T₂ := T) hA (Finset.empty_subset _)
  rwa [Finset.empty_union, show A.mapMarks (SKTG.flipMark ∅) = A from ?_] at h
  have hid : SKTG.flipMark ∅ = id := funext fun z => by
    rcases mark_cases z with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl <;> rfl
  conv_rhs => rw [← mk_eta A]
  simp [Diagram.mapMarks, hid, setStrands, setLoops]

/-- **The stick-on of an image of a chord diagram.** -/
theorem stickMap_orientSum (hA : A.Valid) (hAb : A.boundary = S.bdA) (hb : b.Valid)
    (hbb : b.boundary = S.bdB) :
    S.stickMap K (ArrowSpace.juxt K true (of K true A)
        (ArrowSpace.mk K true (Orientation.orientSum K b))) =
      toOpened K (flipSum K true (shiftedChords A b)
        ((S.closing (Diagram.juxt A b).vertices).finish (Diagram.juxt A b))) := by
  rw [flipSum, if_pos (S.stickMap_of (K := K) hA hAb hb hbb).1, shiftedChords,
    Finset.powerset_image, Finset.sum_image
      (Finset.image_injective (add_left_injective _)).injOn,
    Orientation.mk_orientSum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [(S.stickMap_of hA hAb (Orientation.valid_flip hb T)
    ((sameEdges_mapMarks _ b).boundary_eq.trans hbb)).2, ← juxt_mapMarks_flipMark hA T,
    ChordRel.mapMarks_eq_bindMarks, Closing.finish_bindMarks, ← ChordRel.mapMarks_eq_bindMarks]
  rfl

/-- A mark put last at an end without marks of a dressing is put before or after it. -/
theorem dress_appendAt {g : End → List Mark} {cs : List Unit} {e : End} (hg : g e = []) :
    (appendAt e m E).dress (fun z => [z]) g cs = appendAt e m (E.dress (fun z => [z]) g cs) := by
  simp only [Diagram.appendAt, dress, setStrands, strands_mk, loops_mk, ends_mk, vertices_mk,
    caps_mk, chords_mk, List.map_map]
  refine congrArg (fun s => Diagram.mk _ _ _ s _ _) (List.map_congr_left fun s _ => ?_)
  by_cases h : s.2.2 = e <;> simp [h, hg]

/-- A mark put first at an end without marks of a dressing is put before or after it. -/
theorem dress_prependAt {g : End → List Mark} {cs : List Unit} {e : End} (hg : g e = []) :
    (prependAt e m E).dress (fun z => [z]) g cs = prependAt e m (E.dress (fun z => [z]) g cs) := by
  simp only [Diagram.prependAt, dress, setStrands, strands_mk, loops_mk, ends_mk, vertices_mk,
    caps_mk, chords_mk, List.map_map]
  refine congrArg (fun s => Diagram.mk _ _ _ s _ _) (List.map_congr_left fun s _ => ?_)
  by_cases h : s.1 = e <;> simp [h, hg]

/-- Closing up with the marks of a vertex without wens makes no wen. -/
theorem wenFree_finish_marked {wx wy ws : List Mark} {cs : List Unit} (hA : A.WenFree)
    (hb : b.WenFree) (hV : (S.vertexDiagram wx wy ws cs).WenFree) :
    ((S.closing (Diagram.juxt A b).vertices).finish (S.marked A b wx wy ws cs)).WenFree := by
  intro h
  have h := (marks_dress_perm _ _ _ _).subset ((Closing.marks_finish_perm _ _).subset h)
  rcases List.mem_append.1 h with h | h
  · obtain ⟨y, hy, hy'⟩ := List.mem_flatMap.1 h
    obtain rfl := List.mem_singleton.1 hy'
    rcases List.mem_append.1 ((marks_juxt_perm A b).subset hy) with h | h
    · exact hA h
    · obtain ⟨y, hy, e⟩ := List.mem_map.1 h
      exact hb ((Mark.map_eq_wen _ y).1 e ▸ hy)
  · obtain ⟨e, -, he⟩ := List.mem_flatMap.1 h
    have key : ∀ w : List Mark, (∀ z ∈ w, z ∈ wx ++ wy ++ ws) →
        Mark.wen ∉ w.map (Mark.map (· + (Diagram.juxt A b).chords.length)) := fun w hw h => by
      obtain ⟨y, hy, e'⟩ := List.mem_map.1 h
      have hy' := hw y hy
      rw [(Mark.map_eq_wen _ y).1 e'] at hy'
      refine hV ?_
      cases hβ : S.β <;> simpa [vertexDiagram, Diagram.marks, Diagram.words, hβ, or_assoc] using hy'
    unfold words at he
    split_ifs at he <;> (try rw [List.mem_reverse] at he)
    · exact key wx (fun z hz => by simp [hz]) he
    · exact key wy (fun z hz => by simp [hz]) he
    · exact key ws (fun z hz => by simp [hz]) he
    · exact key ws (fun z hz => by simp [hz]) he
    · simp at he

variable (hn : 0 < S.bd.length)

include hn

/-- **A slide of the first input survives.** -/
theorem stickMap_slide_fst (hE : E.HasSkeleton) (hEb : E.boundary = S.bdA) (hb : b.Valid)
    (hbw : b.WenFree) (hbb : b.boundary = S.bdB) {k : ℕ} (h0 : 0 < k) (hk : k + 2 ≤ S.endsA)
    (hev : Even (S.endsA - k)) (h1 : E.isOut (End.tangle k) = true)
    (h2 : E.isOut (End.tangle (k + 1)) = false) (hne : k ≠ S.place)
    (hv : (appendAt (End.tangle k) m E).Valid) (hw : (appendAt (End.tangle k) m E).WenFree) :
    S.stickMap K (ArrowSpace.juxt K true (of K true (appendAt (End.tangle k) m E)) (of K true b)) =
      S.stickMap K (ArrowSpace.juxt K true (of K true (prependAt (End.tangle (k + 1)) m E))
        (of K true b)) := by
  have hA' : S.endsA = S.bd.length + 2 * (S.below + 1 + S.above) := rfl
  have hC' : S.endsC = S.bd.length + 2 * (S.inner + S.below + S.above) := rfl
  have hP : S.place = S.bd.length + 2 * S.below := rfl
  have hEe : E.ends = S.endsA := by rw [← Diagram.length_boundary, hEb, length_bdA]
  obtain ⟨-, -, -, hJe⟩ := S.isOut_joined hE hEb hbb
  have hp := valid_prependAt_of_appendAt hE h1 h2 (by omega) hv
  obtain ⟨hb1, hb2⟩ := boundary_appendAt_prependAt (End.tangle k) m E
  have hb3 := (boundary_appendAt_prependAt (End.tangle (k + 1)) m E).2
  rw [(S.stickMap_of hv (hb1.trans hEb) hb hbb).2, (S.stickMap_of hp (hb3.trans hEb) hb hbb).2]
  have hsh : ∀ i, i < E.ends →
      End.tangle i ∉ b.stops.map (End.map (· + E.ends) (· + E.vertices.length) (· + E.caps)) ∧
      End.tangle i ∉ b.starts.map (End.map (· + E.ends) (· + E.vertices.length) (· + E.caps)) := by
    intro i hi
    constructor <;>
      · intro h
        obtain ⟨z, -, hz⟩ := List.mem_map.1 h
        rcases z with j | ⟨v, l⟩ | c
        · have := Sum.inl.inj hz
          change j + E.ends = i at this
          omega
        · cases hz
        · cases hz
  have ha : (appendAt (End.tangle k) m E).vertices = E.vertices := rfl
  rw [ChordRel.juxt_appendAt (hsh k (by omega)).1,
    ChordRel.juxt_prependAt (hsh (k + 1) (by omega)).2]
  have hv' := (S.stickMap_of (K := K) hv (hb1.trans hEb) hb hbb).1
  have hw' := S.wenFree_finish hw hbw
  rw [ChordRel.juxt_appendAt (hsh k (by omega)).1] at hv' hw'
  have hJsk := (hasSkeleton_juxt_iff_right hE b).2 hb.1
  have hmem : ∀ i < (Diagram.juxt E b).ends, End.tangle i ∈ (Diagram.juxt E b).strandEnds :=
    fun i hi => hJsk.symm.subset (mem_skeletonEnds_tangle hi)
  have hev' := Nat.even_iff.1 hev
  obtain ⟨r1, l1⟩ := S.ren_pair (nv := (Diagram.juxt E b).vertices.length) (k := k) (by omega)
    hne (by omega) (by omega)
  obtain ⟨r2, l2⟩ := S.ren_pair (nv := (Diagram.juxt E b).vertices.length) (k := k + 1) (by omega)
    (by omega) (by omega) (by omega)
  have hp2 : S.perm (k + 1) = S.perm k + 1 ∧ 0 < S.perm k ∧ S.perm k % 2 = S.endsC % 2 := by
    rcases S.perm_cases (k := k) (by omega) with h | h | h | h | h | h | h | h | h | h <;>
      rcases S.perm_cases (k := k + 1) (by omega) with
        h' | h' | h' | h' | h' | h' | h' | h' | h' | h'
    all_goals omega
  rw [hp2.1] at r2 l2
  exact S.toOpened_finish_slide (S.joinsAt_closing hE hEb hb hbb).ready
    (S.stays_closing hE hEb hb hbb (hmem _ (by omega)))
    (S.stays_closing hE hEb hb hbb (hmem _ (by omega))) r1 r2
    (by rw [← getD_boundary (by omega), S.boundary_juxt_eq hE hEb hbb,
          List.getD_append _ _ _ _ (by rw [length_bdA]; omega), ← hEb, getD_boundary (by omega)]
        exact h1)
    (by rw [← getD_boundary (by omega), S.boundary_juxt_eq hE hEb hbb,
          List.getD_append _ _ _ _ (by rw [length_bdA]; omega), ← hEb, getD_boundary (by omega)]
        exact h2)
    hv' hw' hp2.2.1 (by omega) (Nat.even_iff.2 (by omega))

/-- **A slide of the second input survives**, with marks at the vertex. -/
theorem toOpened_stickRewire_slide_snd {wx wy ws : List Mark} {cs : List Unit}
    (hV : (S.vertexDiagram wx wy ws cs).Valid) (hVw : (S.vertexDiagram wx wy ws cs).WenFree)
    (hA : A.Valid) (hAw : A.WenFree) (hAb : A.boundary = S.bdA)
    (hE : E.HasSkeleton) (hEb : E.boundary = S.bdB) {k : ℕ} (h0 : 0 < k)
    (hk : k + 2 ≤ 1 + 2 * S.inner) (hev : Even (1 + 2 * S.inner - k))
    (h1 : E.isOut (End.tangle k) = true) (h2 : E.isOut (End.tangle (k + 1)) = false)
    (hv : (appendAt (End.tangle k) m E).Valid) (hw : (appendAt (End.tangle k) m E).WenFree) :
    toOpened K (S.stickRewire K (ArrowSpace.juxt K true (ArrowSpace.juxt K true (of K true A)
        (of K true (appendAt (End.tangle k) m E))) (of K true (S.vertexDiagram wx wy ws cs)))) =
      toOpened K (S.stickRewire K (ArrowSpace.juxt K true (ArrowSpace.juxt K true (of K true A)
        (of K true (prependAt (End.tangle (k + 1)) m E)))
        (of K true (S.vertexDiagram wx wy ws cs)))) := by
  have hA' : S.endsA = S.bd.length + 2 * (S.below + 1 + S.above) := rfl
  have hC' : S.endsC = S.bd.length + 2 * (S.inner + S.below + S.above) := rfl
  have hP : S.place = S.bd.length + 2 * S.below := rfl
  have hEe : E.ends = 1 + 2 * S.inner := by rw [← Diagram.length_boundary, hEb, length_bdB]
  have hAe : A.ends = S.endsA := by rw [← Diagram.length_boundary, hAb, length_bdA]
  have hp := valid_prependAt_of_appendAt hE h1 h2 (by omega) hv
  obtain ⟨hb1, -⟩ := boundary_appendAt_prependAt (End.tangle k) m E
  have hb3 := (boundary_appendAt_prependAt (End.tangle (k + 1)) m E).2
  rw [(S.stickRewire_of (K := K) hA hAb hv (hb1.trans hEb) hV).2,
    (S.stickRewire_of (K := K) hA hAb hp (hb3.trans hEb) hV).2]
  have hsh : ∀ i, End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) (End.tangle i) ∉
      A.strandEnds := fun i h => by
    have := tangle_lt_of_mem (hA.1.subset h)
    change i + A.ends < _ at this
    omega
  have hap := juxt_appendAt_right (b := E) (e := End.tangle k) (A := A)
    (fun h => hsh k (mem_strandEnds_of_mem_stops h)) m
  have hpr := juxt_prependAt_right (b := E) (e := End.tangle (k + 1)) (A := A)
    (fun h => hsh (k + 1) (mem_strandEnds_of_mem_starts h)) m
  have hv' := (S.stickRewire_of (K := K) hA hAb hv (hb1.trans hEb) hV).1
  have hw' := S.wenFree_finish_marked hAw hw hVw
  unfold marked at hv' hw' ⊢
  rw [hap] at hv' hw' ⊢
  rw [hpr]
  have hJsk := (hasSkeleton_juxt_iff_right hA.1 E).2 hE
  have hmem : ∀ i < (Diagram.juxt A E).ends, End.tangle i ∈ (Diagram.juxt A E).strandEnds :=
    fun i hi => hJsk.symm.subset (mem_skeletonEnds_tangle hi)
  have hJe : (Diagram.juxt A E).ends = S.endsA + (1 + 2 * S.inner) := by
    show A.ends + E.ends = _
    omega
  have hev' := Nat.even_iff.1 hev
  obtain ⟨r1, l1⟩ := S.ren_pair (nv := (Diagram.juxt A E).vertices.length) (k := k + A.ends)
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨r2, l2⟩ := S.ren_pair (nv := (Diagram.juxt A E).vertices.length) (k := k + A.ends + 1)
    (by omega) (by omega) (by omega) (by omega)
  have hp2 : S.perm (k + A.ends + 1) = S.perm (k + A.ends) + 1 ∧ 0 < S.perm (k + A.ends) ∧
      S.perm (k + A.ends) % 2 = S.endsC % 2 := by
    rcases S.perm_cases (k := k + A.ends) (by omega) with h | h | h | h | h | h | h | h | h | h <;>
      rcases S.perm_cases (k := k + A.ends + 1) (by omega) with
        h' | h' | h' | h' | h' | h' | h' | h' | h' | h'
    all_goals omega
  rw [hp2.1] at r2 l2
  have hg : ∀ fx fy fs : List Mark, ∀ i, S.endsA < i →
      S.words fx fy fs (End.tangle i) = [] := fun fx fy fs i hi => by
    rw [S.words_tangle, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have e1 : End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) (End.tangle k) =
      End.tangle (k + A.ends) := rfl
  have e2 : End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) (End.tangle (k + 1)) =
      End.tangle (k + A.ends + 1) := congrArg End.tangle (Nat.add_right_comm k 1 A.ends)
  rw [e1] at hv' hw' ⊢
  rw [e2]
  rw [dress_appendAt (hg _ _ _ _ (by omega))] at hv' hw' ⊢
  rw [dress_prependAt (hg _ _ _ _ (by omega))]
  have hskA : (Diagram.juxt A E).boundary = S.bdA ++ S.bdB := S.boundary_juxt_eq hA.1 hAb hEb
  have hJr : (S.closing (Diagram.juxt A E).vertices).Ready (Diagram.juxt A E) := by
    refine ⟨HasSkeleton.nodup_starts hJsk, HasSkeleton.nodup_stops hJsk, ?_, ?_⟩ <;>
      simp [closing]
  have hEsk : (E.skeleton : Diagram Unit).Valid := by
    refine ⟨?_, by simp [Diagram.skeleton, Diagram.marks, Diagram.words, List.map_map,
      Function.comp_def]⟩
    exact hasSkeleton_of_sameEdges (sameEdges_skeleton E) hE
  have hst : ∀ i < (Diagram.juxt A E).ends,
      (S.closing (Diagram.juxt A E).vertices).Stays (End.tangle i) (Diagram.juxt A E) := by
    intro i hi
    have hse : ((Diagram.juxt A (E.skeleton : Diagram Unit)).starts =
        (Diagram.juxt A E).starts) ∧ ((Diagram.juxt A (E.skeleton : Diagram Unit)).stops =
        (Diagram.juxt A E).stops) := by
      simp [Diagram.juxt, Diagram.skeleton, Diagram.starts, Diagram.stops, List.map_map,
        Function.comp_def]
    have h := S.stays_closing hA.1 hAb hEsk ((sameEdges_skeleton E).boundary_eq.trans hEb)
      (((hasSkeleton_juxt_iff_right hA.1 _).2 hEsk.1).symm.subset (mem_skeletonEnds_tangle
        (k := i) hi))
    refine ⟨h.1, fun x hx => h.2 x ?_⟩
    rwa [hse.1, hse.2]
  set cs' := (Diagram.juxt A E).chords ++ cs
  set g := S.words (wx.map (Mark.map (· + (Diagram.juxt A E).chords.length)))
    (wy.map (Mark.map (· + (Diagram.juxt A E).chords.length)))
    (ws.map (Mark.map (· + (Diagram.juxt A E).chords.length)))
  set X := (Diagram.juxt A E).dress (fun z => [z]) g cs'
  have hX : X.starts = (Diagram.juxt A E).starts ∧ X.stops = (Diagram.juxt A E).stops := by
    simp [X, dress, Diagram.starts, Diagram.stops, List.map_map, Function.comp_def]
  have hXo : ∀ e, X.isOut e = (Diagram.juxt A E).isOut e := fun e => by
    rw [Bool.eq_iff_iff, isOut_iff, isOut_iff, hX.2]
  have hXr : (S.closing (Diagram.juxt A E).vertices).Ready X :=
    ⟨hX.1 ▸ hJr.1, hX.2 ▸ hJr.2.1, hJr.2.2.1, fun e he => hX.1 ▸ hX.2 ▸ hJr.2.2.2 e he⟩
  have hXs : ∀ i < (Diagram.juxt A E).ends,
      (S.closing (Diagram.juxt A E).vertices).Stays (End.tangle i) X := fun i hi =>
    ⟨(hst i hi).1, fun x hx => (hst i hi).2 x (by rwa [← hX.1, ← hX.2])⟩
  exact S.toOpened_finish_slide hXr (hXs _ (by omega)) (hXs _ (by omega)) r1 r2
    (by rw [hXo, ← getD_boundary (by omega), hskA,
          List.getD_append_right _ _ _ _ (by rw [length_bdA]; omega), length_bdA,
          show k + A.ends - S.endsA = k by omega, ← hEb, getD_boundary (by omega)]
        exact h1)
    (by rw [hXo, ← getD_boundary (by omega), hskA,
          List.getD_append_right _ _ _ _ (by rw [length_bdA]; omega), length_bdA,
          show k + A.ends + 1 - S.endsA = k + 1 by omega, ← hEb, getD_boundary (by omega)]
        exact h2)
    hv' hw' hp2.2.1 (by omega) (Nat.even_iff.2 (by omega))

/-- **A slide of the second input survives.** -/
theorem stickMap_slide_snd (hA : A.Valid) (hAw : A.WenFree) (hAb : A.boundary = S.bdA)
    (hE : E.HasSkeleton) (hEb : E.boundary = S.bdB) {k : ℕ} (h0 : 0 < k)
    (hk : k + 2 ≤ 1 + 2 * S.inner) (hev : Even (1 + 2 * S.inner - k))
    (h1 : E.isOut (End.tangle k) = true) (h2 : E.isOut (End.tangle (k + 1)) = false)
    (hv : (appendAt (End.tangle k) m E).Valid) (hw : (appendAt (End.tangle k) m E).WenFree) :
    S.stickMap K (ArrowSpace.juxt K true (of K true A) (of K true (appendAt (End.tangle k) m E))) =
      S.stickMap K (ArrowSpace.juxt K true (of K true A)
        (of K true (prependAt (End.tangle (k + 1)) m E))) :=
  S.toOpened_stickRewire_slide_snd hn S.valid_bareVertex (by
      cases hβ : S.β <;> simp [Diagram.WenFree, vertexDiagram, Diagram.marks, Diagram.words, hβ])
    hA hAw hAb hE hEb h0 hk hev h1 h2 hv hw

/-- **A slide across the place survives**, for a second input summed over its directions. -/
theorem stickMap_slide_place (hE : E.HasSkeleton) (hEb : E.boundary = S.bdA) (hb : b.Valid)
    (hbc : b.caps = 0) (hbw : b.WenFree) (hbb : b.boundary = S.bdB)
    (hv : (appendAt (End.tangle S.place) m E).Valid)
    (hw : (appendAt (End.tangle S.place) m E).WenFree) :
    S.stickMap K (ArrowSpace.juxt K true (of K true (appendAt (End.tangle S.place) m E))
        (ArrowSpace.mk K true (Orientation.orientSum K b))) =
      S.stickMap K (ArrowSpace.juxt K true (of K true (prependAt (End.tangle (S.place + 1)) m E))
        (ArrowSpace.mk K true (Orientation.orientSum K b))) := by
  obtain ⟨hox, hoy, -, hJe⟩ := S.isOut_joined hE hEb hbb
  have hP : S.place = S.bd.length + 2 * S.below := rfl
  have hA' : S.endsA = S.bd.length + 2 * (S.below + 1 + S.above) := rfl
  have hEe : E.ends = S.endsA := by rw [← Diagram.length_boundary, hEb, length_bdA]
  have ho : ∀ k < E.ends, E.isOut (End.tangle k) = (Diagram.juxt E b).isOut (End.tangle k) :=
    fun k hk => by
      rw [← getD_boundary hk, ← getD_boundary (d := Diagram.juxt E b) (by omega),
        S.boundary_juxt_eq hE hEb hbb, List.getD_append _ _ _ _ (by rw [length_bdA]; omega), hEb]
  have h1 : E.isOut (End.tangle S.place) = true := (ho _ (by omega)).trans hox
  have h2 : E.isOut (End.tangle (S.place + 1)) = false := (ho _ (by omega)).trans hoy
  have hp := valid_prependAt_of_appendAt hE h1 h2 (by omega) hv
  obtain ⟨hb1, -⟩ := boundary_appendAt_prependAt (End.tangle S.place) m E
  have hb3 := (boundary_appendAt_prependAt (End.tangle (S.place + 1)) m E).2
  rw [S.stickMap_orientSum hv (hb1.trans hEb) hb hbb,
    S.stickMap_orientSum hp (hb3.trans hEb) hb hbb]
  have hsh : ∀ i, i < E.ends →
      End.tangle i ∉ b.stops.map (End.map (· + E.ends) (· + E.vertices.length) (· + E.caps)) ∧
      End.tangle i ∉ b.starts.map (End.map (· + E.ends) (· + E.vertices.length) (· + E.caps)) := by
    intro i hi
    constructor <;>
      · intro h
        obtain ⟨z, -, hz⟩ := List.mem_map.1 h
        rcases z with j | ⟨v, l⟩ | c
        · have := Sum.inl.inj hz
          change j + E.ends = i at this
          omega
        · cases hz
        · cases hz
  have hJsk := (hasSkeleton_juxt_iff_right hE b).2 hb.1
  have hXv := (S.stickMap_of (K := K) hv (hb1.trans hEb) hb hbb).1
  have hXw := S.wenFree_finish hw hbw
  rw [ChordRel.juxt_appendAt (hsh _ (by omega)).1] at hXv hXw ⊢
  rw [ChordRel.juxt_prependAt (hsh _ (by omega)).2]
  set C := Diagram.juxt E b with hC
  change ((S.closing C.vertices).finish (appendAt (End.tangle S.place) m C)).Valid at hXv
  change ((S.closing C.vertices).finish (appendAt (End.tangle S.place) m C)).WenFree at hXw
  have e1 : appendAt (End.tangle S.place) m C = Diagram.insertAt (End.tangle S.place) m C :=
    (insertAt_eq_appendAt (fun h => HasSkeleton.not_mem_stops hJsk h (isOut_iff.1 hox)) _).symm
  have e2 : prependAt (End.tangle (S.place + 1)) m C =
      Diagram.insertAt (End.tangle (S.place + 1)) m C :=
    (insertAt_eq_prependAt (fun h => Bool.eq_false_iff.1 hoy (isOut_iff.2 h)) _).symm
  have hmX : m ∈ (appendAt (End.tangle S.place) m C).marks :=
    (marks_appendAt_perm (HasSkeleton.nodup_stops hJsk) (isOut_iff.1 hox) m).symm.subset
      List.mem_cons_self
  have hmC : m ∉ C.marks := fun h => by
    have hm' := (Closing.marks_finish_perm (S.closing C.vertices) _).mem_iff.2 hmX
    have hc := count_marks_of_valid hXv (fun e => hXw (e ▸ hm')) hm'
    rw [(Closing.marks_finish_perm (S.closing C.vertices) _).count_eq,
      (marks_appendAt_perm (HasSkeleton.nodup_stops hJsk) (isOut_iff.1 hox) m).count_eq,
      List.count_cons_self] at hc
    have := List.count_pos_iff.2 h
    omega
  have hQC : ((S.closing C.vertices).finish (appendAt (End.tangle S.place) m C)).bindMarks
      (rmF m) = (S.closing C.vertices).finish C := by
    rw [← Closing.finish_bindMarks, e1, bindMarks_rmF_insertAt_self, Closing.finish_bindMarks,
      ← Closing.finish_bindMarks]
    refine congrArg _ ?_
    conv_rhs => rw [← mk_eta C]
    have hid : ∀ w ∈ C.words, w.flatMap (rmF m) = w := fun w hw =>
      VertexArrows.flatMap_rmF_of_notMem fun h => hmC (List.mem_flatten.2 ⟨w, hw, h⟩)
    simp only [Diagram.bindMarks, setStrands, setLoops, strands_mk, ends_mk, vertices_mk,
      caps_mk, chords_mk]
    refine congrArg₂ (fun s l => Diagram.mk C.ends C.vertices C.caps s l C.chords)
      ((List.map_congr_left fun s hs => ?_).trans (List.map_id' _))
      ((List.map_congr_left fun w hw => hid w (List.mem_append_right _ hw)).trans
        (List.map_id' _))
    rw [hid _ (List.mem_append_left _ (List.mem_map_of_mem hs))]
  have h := S.toOpened_flipSum_place (K := K) hn hE hEb hb hbc hbw hbb hXv hXw
    ((Closing.marks_finish_perm _ _).mem_iff.2 hmX) hQC
  rw [e1, e2]
  exact h

/-- **The bilinear map of a stick-on at an edge.** The place is the pair that the cut makes
after the pairs of the first diagram. -/
theorem exists_openedStick {G F : Diagram Unit} (hG : G.Valid) (hF : F.HasSkeleton) {ε : End}
    (hε : (G.strandAt ε).isSome) (hab : S.above = 0)
    (hGb : G.boundary = S.bd ++ Diagram.pairs S.below) (hFb : F.boundary = S.bdB) :
    ∃ (B : Opened K →ₗ[K] Opened K →ₗ[K] Opened K)
      (J : Raw K true →ₗ[K] Opened K →ₗ[K] Opened K),
      (∀ A E : Diagram Unit, A.Valid → E.Valid → A.WenFree → E.WenFree →
        SameEdges (openEdge ε G) A → SameEdges F E →
        J (of K true A) (toOpened K (of K true E)) =
          S.stickMap K (ArrowSpace.juxt K true (of K true A) (of K true E))) ∧
      (∀ D : Diagram Unit, D.Valid → D.WenFree → SameEdges G D → ∀ y : Opened K,
        (y ∈ LinearMap.range (openedAlpha K) ∨ D.chords = []) →
          B (toOpened K (of K true D)) y = J (of K true (openEdge ε D)) y) ∧
      ∀ D : Diagram Unit, D.Valid → D.WenFree → SameEdges (openEdge ε G) D → ∀ y : Opened K,
        (y ∈ LinearMap.range (openedAlpha K) ∨ D.chords = []) →
          B (toOpened K (rewire K true (glueLastWiring _ _ (isGlueLast_append G.boundary))
            (of K true D))) y = J (of K true D) y := by
  obtain ⟨hO, hOb⟩ := hG.openEdge hε
  have hP : S.place = S.bd.length + 2 * S.below := rfl
  have hA' : S.endsA = S.bd.length + 2 * (S.below + 1 + S.above) := rfl
  have hGe : G.ends = S.place := by
    rw [← Diagram.length_boundary, hGb, List.length_append, length_pairs, hP]
  have hFe : F.ends = 1 + 2 * S.inner := by rw [← Diagram.length_boundary, hFb, length_bdB]
  have hOA : (openEdge ε G).boundary = S.bdA := by
    rw [hOb, hGb, List.append_assoc, bdA, hab, Nat.add_zero]
    simp [Diagram.pairs, List.replicate_succ']
  refine exists_openedBinary hG hε (S.stickMap K) ?_ ?_ ?_
  · intro E b hb hbw hFb' hE k h0 hk hev h1 h2 m hv hw
    refine S.stickMap_slide_fst hn (hasSkeleton_of_sameEdges hE hO.1)
      (hE.boundary_eq.trans hOA) hb hbw (hFb'.boundary_eq.trans hFb) h0 (by omega) ?_
      (by rw [hE.isOut_eq, isOut_openEdge_tangle hG hε (by omega)]; exact h1)
      (by rw [hE.isOut_eq, isOut_openEdge_tangle hG hε (by omega)]; exact h2) (by omega) hv hw
    rw [hGe] at hev hk
    rw [show S.endsA - k = S.place - k + 2 by omega]
    exact hev.add even_two
  · intro A E hA hAw hGA hFE k h0 hk hev h1 h2 m hv hw
    exact S.stickMap_slide_snd hn hA hAw (hGA.boundary_eq.trans hOA)
      (hasSkeleton_of_sameEdges hFE hF) (hFE.boundary_eq.trans hFb) h0 (by omega) (hFe ▸ hev)
      (by rw [hFE.isOut_eq]; exact h1) (by rw [hFE.isOut_eq]; exact h2) hv hw
  · intro E b hFb' hE m hv hw
    rw [hGe] at hv hw ⊢
    exact S.stickMap_slide_place hn (hasSkeleton_of_sameEdges hE hO.1)
      (hE.boundary_eq.trans hOA) (SKTG.valid_openLoops_toFoam b.2.1)
      (show b.1.caps = 0 from b.2.2.1)
      (wenFree_openLoops (SKTG.wenFree_toFoam fun h => b.2.ne_wen h rfl))
      (hFb'.boundary_eq.trans hFb) hv hw

end WFoamB.StickShape
