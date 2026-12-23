import Canon.Lemmas.WFoam.SKTG.Opened
import Canon.Lemmas.WFoam.ArrowVertexPush
import Canon.Lemmas.WFoam.WirePass
import Canon.Lemmas.WFoam.WireGlue

/-!
# Slides across a pair of ends, next to other operations

An arrow end put next to a tangle end stays next to it when the diagram is placed beside another
one, and when the tangle ends are renumbered. So the operations built from these steps send slides
across pairs of ends to slides.

## Main results

* `WFoamB.ArrowSpace.toOpened_slide_of_appendAt`: the slide relation, from the diagram without
  the arrow end.
* `WFoamB.Diagram.juxt_appendAt_right`, `WFoamB.Diagram.strandPerm_pass_appendAt`, and their
  versions for a first mark.
-/

namespace WFoamB

open Diagram ArrowFlow

namespace Diagram

variable {σ : Type}

/-- A mark put last on the edge that stops at an end is added to the marks. -/
theorem marks_appendAt_perm {D : Diagram σ} {e : End} (hn : D.stops.Nodup) (h : e ∈ D.stops)
    (m : Mark) : (appendAt e m D).marks.Perm (m :: D.marks) := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
  have hp := List.perm_cons_erase hs
  have hn' : ((s :: D.strands.erase s).map fun t : Strand => t.2.2).Nodup :=
    (hp.map fun t : Strand => t.2.2).nodup_iff.1 hn
  rw [List.map_cons, List.nodup_cons] at hn'
  have hid : (D.strands.erase s).map
      (fun t : Strand => if t.2.2 = s.2.2 then (t.1, t.2.1 ++ [m], t.2.2) else t) =
      D.strands.erase s :=
    (List.map_congr_left fun t ht => if_neg fun e =>
      hn'.1 (List.mem_map.2 ⟨t, ht, e⟩)).trans (List.map_id' _)
  have h1 : ((appendAt s.2.2 m D).strands.map fun t : Strand => t.2.1).flatten.Perm
      (m :: (D.strands.map fun t : Strand => t.2.1).flatten) := by
    refine (((hp.map _).map _).flatten).trans ?_
    rw [List.map_cons, if_pos rfl, hid]
    refine List.Perm.trans ?_ ((hp.map _).flatten.cons m).symm
    simp only [List.map_cons, List.flatten_cons, List.append_assoc]
    exact List.perm_middle
  simp only [marks, words, List.flatten_append]
  exact h1.append_right _

/-- A mark put last on an edge of the second of two juxtaposed diagrams. -/
theorem juxt_appendAt_right {A b : Diagram σ} {e : End}
    (h : End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) e ∉ A.stops) (m : Mark) :
    juxt A (appendAt e m b) =
      appendAt (End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) e)
        (Mark.map (· + A.chords.length) m) (juxt A b) := by
  have hinj : ∀ x y : End, End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) x =
      End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) y → x = y := fun x y =>
    (End.map_injective (add_left_injective _) (add_left_injective _)
      (add_left_injective _)).eq_iff.1
  simp only [juxt, appendAt, setStrands, strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk,
    chords_mk, List.map_append, List.map_map]
  congr 1
  refine congrArg₂ (· ++ ·) ((List.map_congr_left fun s hs => ?_).trans (List.map_id' _)).symm
    (List.map_congr_left fun s _ => ?_)
  · exact if_neg fun h' => h (List.mem_map.2 ⟨s, hs, h'⟩)
  · simp only [Function.comp_apply]
    by_cases h' : s.2.2 = e
    · rw [if_pos h', if_pos (congrArg _ h')]
      simp
    · rw [if_neg h', if_neg fun e' => h' (hinj _ _ e')]

/-- A mark put first on an edge of the second of two juxtaposed diagrams. -/
theorem juxt_prependAt_right {A b : Diagram σ} {e : End}
    (h : End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) e ∉ A.starts) (m : Mark) :
    juxt A (prependAt e m b) =
      prependAt (End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) e)
        (Mark.map (· + A.chords.length) m) (juxt A b) := by
  have hinj : ∀ x y : End, End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) x =
      End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) y → x = y := fun x y =>
    (End.map_injective (add_left_injective _) (add_left_injective _)
      (add_left_injective _)).eq_iff.1
  simp only [juxt, prependAt, setStrands, strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk,
    chords_mk, List.map_append, List.map_map]
  congr 1
  refine congrArg₂ (· ++ ·) ((List.map_congr_left fun s hs => ?_).trans (List.map_id' _)).symm
    (List.map_congr_left fun s _ => ?_)
  · exact if_neg fun h' => h (List.mem_map.2 ⟨s, hs, h'⟩)
  · simp only [Function.comp_apply]
    by_cases h' : s.1 = e
    · rw [if_pos h', if_pos (congrArg _ h')]
      simp
    · rw [if_neg h', if_neg fun e' => h' (hinj _ _ e')]

variable {ins : List (List Bool)} {out : List Bool}

/-- Renumbering moves a last mark with its end. -/
theorem strandPerm_pass_appendAt {π π' : ℕ → ℕ} (h : IsRenumbering ins out π π')
    {D : Diagram σ} {k : ℕ} {m : Mark} (hX : (appendAt (End.tangle k) m D).Valid)
    (hb : (appendAt (End.tangle k) m D).boundary = ins.flatten) (hk : k < out.length) :
    StrandPerm (appendAt (End.tangle (π k)) m (D.mapEnds (End.map π id id)))
      (rewire (passWiring ins out π π' h) (appendAt (End.tangle k) m D)) := by
  have he : (appendAt (End.tangle k) m D).ends = out.length := by
    rw [← length_boundary, hb, h.1]
  have := strandPerm_rewire_passWiring h hX hb
  rwa [mapEnds_appendAt (fun e hm hf => ?_)] at this
  rcases e with l | ⟨v, j⟩ | c
  · have hl : l < out.length := by
      rw [← he]
      obtain ⟨s, hs, hse⟩ := List.mem_map.1 (stops_appendAt (End.tangle k) m D ▸ hm)
      exact Diagram.HasSkeleton.lt_ends_of_mem hX.1 hs (Or.inr hse)
    have hl' : π l = π k := Sum.inl.inj hf
    exact congrArg End.tangle (by rw [← h.2.2.2.1 l hl, hl', h.2.2.2.1 k hk])
  · cases hf
  · cases hf

/-- Renumbering moves a first mark with its end. -/
theorem strandPerm_pass_prependAt {π π' : ℕ → ℕ} (h : IsRenumbering ins out π π')
    {D : Diagram σ} {k : ℕ} {m : Mark} (hX : (prependAt (End.tangle k) m D).Valid)
    (hb : (prependAt (End.tangle k) m D).boundary = ins.flatten) (hk : k < out.length) :
    StrandPerm (prependAt (End.tangle (π k)) m (D.mapEnds (End.map π id id)))
      (rewire (passWiring ins out π π' h) (prependAt (End.tangle k) m D)) := by
  have he : (prependAt (End.tangle k) m D).ends = out.length := by
    rw [← length_boundary, hb, h.1]
  have := strandPerm_rewire_passWiring h hX hb
  rwa [mapEnds_prependAt (fun e hm hf => ?_)] at this
  rcases e with l | ⟨v, j⟩ | c
  · have hl : l < out.length := by
      rw [← he]
      have hst : (prependAt (End.tangle k) m D).starts = D.starts := by
        simp only [prependAt, starts, setStrands, strands_mk, List.map_map]
        exact List.map_congr_left fun s _ => by simp only [Function.comp_apply]; split_ifs <;> rfl
      obtain ⟨s, hs, hse⟩ := List.mem_map.1 (hst ▸ hm)
      exact Diagram.HasSkeleton.lt_ends_of_mem hX.1 hs (Or.inl hse)
    have hl' : π l = π k := Sum.inl.inj hf
    exact congrArg End.tangle (by rw [← h.2.2.2.1 l hl, hl', h.2.2.2.1 k hk])
  · cases hf
  · cases hf

/-- Taking out a mark that was put last on an edge, and is nowhere else, gives the diagram
back. -/
theorem bindMarks_appendAt_rmF {E : Diagram Unit} {m : Mark} (hm : m ∉ E.marks) (e : End) :
    (appendAt e m E).bindMarks (rmF m) = E := by
  have hmid : ∀ w ∈ E.words, w.flatMap (rmF m) = w := fun w hw =>
    VertexArrows.flatMap_rmF_of_notMem fun h => hm (List.mem_flatten.2 ⟨w, hw, h⟩)
  conv_rhs => rw [← mk_eta E]
  simp only [Diagram.bindMarks, appendAt, setStrands, setLoops, strands_mk, loops_mk,
    ends_mk, vertices_mk, caps_mk, chords_mk, List.map_map]
  refine congrArg₂ (fun s l => Diagram.mk E.ends E.vertices E.caps s l E.chords)
    ((List.map_congr_left fun s hs => ?_).trans (List.map_id' _))
    ((List.map_congr_left fun w hw => hmid w (List.mem_append_right _ hw)).trans
      (List.map_id' _))
  have := hmid _ (List.mem_append_left _ (List.mem_map_of_mem hs))
  simp only [Function.comp_apply]
  split_ifs
  · simp [List.flatMap_append, this, rmF]
  · simp [this]

end Diagram

namespace ArrowSpace

variable (K : Type*) [Field K]

/-- **The slide relation** from the diagram without the arrow end. -/
theorem toOpened_slide_of_appendAt {E : Diagram Unit} {k : ℕ} {m : Mark}
    (hX : (appendAt (End.tangle k) m E).Valid) (hw : (appendAt (End.tangle k) m E).WenFree)
    (h0 : 0 < k) (hk : k + 2 ≤ E.ends) (he : Even (E.ends - k))
    (h1 : E.isOut (End.tangle k) = true) (h2 : E.isOut (End.tangle (k + 1)) = false) :
    toOpened K (of K true (appendAt (End.tangle k) m E)) =
      toOpened K (of K true (prependAt (End.tangle (k + 1)) m E)) := by
  set X := appendAt (End.tangle k) m E with hXd
  have hst : X.stops = E.stops := stops_appendAt _ _ _
  have hp : X.marks.Perm (m :: E.marks) :=
    marks_appendAt_perm (hst ▸ HasSkeleton.nodup_stops hX.1) (isOut_iff.1 h1) m
  have hmX : m ∈ X.marks := hp.symm.subset List.mem_cons_self
  have hmw : m ≠ Mark.wen := fun e => hw (e ▸ hmX)
  have hmE : m ∉ E.marks := fun hm => by
    have hc := (hp.count_eq m).symm.trans (count_marks_of_valid hX hmw hmX)
    rw [List.count_cons_self] at hc
    have := List.count_pos_iff.2 hm
    omega
  have hiso : ∀ j, X.isOut (End.tangle j) = E.isOut (End.tangle j) := fun j => by
    rw [Bool.eq_iff_iff, isOut_iff, isOut_iff, hst]
  have hrm : X.bindMarks (rmF m) = E := bindMarks_appendAt_rmF hmE _
  have := toOpened_slide K hX hw h0 hk he (by rw [hiso, h1]) (by rw [hiso, h2]) hmX
  rwa [hrm] at this

end ArrowSpace

end WFoamB
