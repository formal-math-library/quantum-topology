import Canon.Lemmas.WFoam.SKTG.OpenedRotate
import Canon.Lemmas.WFoam.SKTG.StandardValue
import Canon.Lemmas.WFoam.SKTG.ToFoamSwitch

/-!
# The opened values of isotopic diagrams of knotted graphs agree

Cutting the closed components open keeps the places of the moves: the marks next to one another
and next to the legs. So isotopic diagrams of knotted graphs give, after cutting open, congruent
foam diagrams up to the starting points of the components, hence one value modulo slides, for the
boxes of an expansion of foams.

## Main results

* `WFoamB.SKTG.cong_relabel_openLoops`.
* `WFoamB.SKTG.openedValue_eq_of_isotopic`.
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {σ : Type}

/-- The words of a diagram cut open. -/
theorem mem_words_openLoops {d : Diagram σ} {w : List Mark} :
    w ∈ (openLoops d).words ↔ w ∈ d.words := by
  simp only [words, openLoops, strands_mk, loops_mk, List.append_nil, List.map_append,
    List.mem_append, List.map_map]
  rw [show ((fun t : Strand => t.2.1) ∘ fun a : List Mark × ℕ =>
      (End.tangle (d.ends + 2 * a.2 + 1), a.1, End.tangle (d.ends + 2 * a.2))) = Prod.fst from rfl,
    List.zipIdx_map_fst, List.mem_reverse]

theorem before_openLoops {x y : Mark} {d : Diagram σ} :
    Before x y (openLoops d) ↔ Before x y d :=
  exists_congr fun _ => and_congr mem_words_openLoops Iff.rfl

theorem adjacent_openLoops {x y : Mark} {d : Diagram σ} :
    Adjacent x y (openLoops d) ↔ Adjacent x y d :=
  or_congr before_openLoops before_openLoops

/-- A mark next to an end stays there. -/
theorem NextTo.openLoops {x : Mark} {ε : End} {d : Diagram σ} (h : NextTo x ε d) :
    NextTo x ε (Diagram.openLoops d) := by
  obtain ⟨s, hs, h⟩ := h
  exact ⟨s, List.mem_append_left _ hs, h⟩

/-- The edges from the legs after cutting open. -/
theorem isSome_strandFrom_openLoops (v : ℕ) (l : Leg) (d : Diagram σ) :
    ((openLoops d).strandFrom (End.leg v l)).isSome = (d.strandFrom (End.leg v l)).isSome := by
  simp only [strandFrom, openLoops, strands_mk, List.find?_append, Option.isSome_or]
  rw [Bool.or_eq_left_iff_imp]
  intro h
  obtain ⟨s, hs, he⟩ := List.find?_isSome.1 h
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hs
  exact absurd (of_decide_eq_true he) fun e => by cases e

/-- Cutting open commutes with the removal of chords. -/
theorem openLoops_removeChords (cs : List ℕ) (d : Diagram σ) :
    openLoops (d.removeChords cs) = (openLoops d).removeChords cs := by
  let g : List Mark → List Mark := fun w =>
    w.filter fun x => decide (∀ c ∈ cs, x.chord ≠ some c)
  have key : ∀ e : Diagram σ, e.removeChords cs = compact (e.reword g e.chords) := fun e => rfl
  have hc : ∀ e : Diagram σ, openLoops (compact e) = compact (openLoops e) := fun e => by
    have hu : ((List.range e.chords.length).filter fun c =>
        decide (Mark.over c ∉ (openLoops e).marks ∧ Mark.under c ∉ (openLoops e).marks)) =
        (List.range e.chords.length).filter fun c =>
          decide (Mark.over c ∉ e.marks ∧ Mark.under c ∉ e.marks) :=
      List.filter_congr fun c _ => by
        simp only [(marks_openLoops_perm e).mem_iff]
    unfold compact
    rw [show (openLoops e).chords = e.chords from rfl, hu]
    dsimp only
    rw [← openLoops_mapMarks]
    rfl
  rw [key, key, hc, openLoops_reword]
  rfl

end Diagram

namespace SKTG

/-- Cutting open commutes with relabelling the vertices. -/
theorem openLoops_relabel {σ : Type} (T : ℕ → Bool) (d : Diagram σ) :
    openLoops (relabel T d) = relabel T (openLoops d) := by
  simp only [openLoops, relabel, mapEnds, setVertices, setStrands, strands_mk, loops_mk, ends_mk,
    vertices_mk, caps_mk, chords_mk, List.map_append, List.map_map]
  rfl

/-- Cutting open commutes with the fourth move. -/
theorem openLoops_slide (up : Bool) (v : ℕ) (l : Leg) (c : ℕ) (d : Diagram Bool) :
    openLoops (slide up v l c d) = slide up v l c (openLoops d) := by
  have hs : ∀ (X : Diagram Bool) (cs : List Bool),
      openLoops (X.setChords cs) = (openLoops X).setChords cs := fun _ _ => rfl
  have hc : (openLoops d).chords = d.chords := rfl
  have hg : ∀ k, sgn (openLoops d) k = sgn d k := fun _ => rfl
  simp only [slide, hs, hc, hg, openLoops_insertAt, openLoops_bindMarks,
    isSome_strandFrom_openLoops]

/-- **A move gives congruent foam diagrams cut open**, except for the starting points. -/
theorem cong_relabel_openLoops (T : ℕ → Bool) {d d' : Diagram Bool} (h : Move d d')
    (hr : ¬Relisted d d') :
    WFoamB.Cong ORel ofoamAux (openLoops (relabel T d)) (openLoops (relabel T d')) := by
  rw [openLoops_relabel, openLoops_relabel]
  have hd := valid_relabel T (valid_openLoops h.1.1)
  have hd' := valid_relabel T (valid_openLoops h.2.1.1)
  have hv : (openLoops d').vertices = (openLoops d).vertices := (Move.starts_eq h).1
  have e : relabel T (openLoops d') = ((openLoops d').mapEnds (flipEnd T)).setVertices
      ((List.range (openLoops d).vertices.length).map T) := by
    unfold relabel
    rw [hv]
  have hw : Mark.wen ∉ (openLoops d).marks := fun hm =>
    h.1.2.2.1 ((marks_openLoops_perm d).mem_iff.1 hm)
  have hv0 := valid_openLoops h.1.1
  rcases h with ⟨-, -, h | ⟨a, ha, b, hb, rfl⟩ | ⟨c, hc, hadj, rfl⟩ |
    ⟨a, ha, b, hb, hs, h1, h2, rfl⟩ | ⟨a, ha, b, hb, c, hc, hac, h1, h2, h3, h4, h5, rfl⟩ |
    ⟨up, v, hv', l, c, hc, hnext, rfl⟩⟩
  · exact absurd h hr
  · refine WFoamB.Cong.of _ _ ⟨hd, hd', Or.inr (Or.inl ?_)⟩
    rw [e]
    refine (Renumber.mapEnds (d := openLoops d) _ ⟨a, ha, b, hb, ?_⟩).setVertices _
    unfold swapChords
    rw [← openLoops_mapMarks]
    rfl
  · refine WFoamB.Cong.of _ _ ⟨hd, hd', Or.inr (Or.inr (Or.inl ?_))⟩
    rw [e]
    exact (MoveR1s.mapEnds (d := openLoops d) _
      ⟨c, hc, adjacent_openLoops.2 hadj, openLoops_mapMarks _ _⟩).setVertices _
  · refine WFoamB.Cong.of _ _ ⟨hd, hd', Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
    rw [e]
    exact (MoveR2.mapEnds (d := openLoops d) _ ⟨a, ha, b, hb, hs,
      adjacent_openLoops.2 h1, adjacent_openLoops.2 h2,
      openLoops_removeChords _ _⟩).setVertices _
  · refine WFoamB.Cong.of _ _ ⟨hd, hd', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))⟩
    rw [e]
    refine (MoveR3.mapEnds (d := openLoops d) _ ⟨a, ha, b, hb, c, hc, hac,
      adjacent_openLoops.2 h1,
      adjacent_openLoops.2 h2, adjacent_openLoops.2 h3,
      h4.trans ?_, h5.trans ?_, ?_⟩).setVertices _
    · rw [before_openLoops, before_openLoops]
    · rw [before_openLoops, before_openLoops]
    · unfold swapMarks
      rw [openLoops_mapMarks, openLoops_mapMarks, openLoops_mapMarks]
  · have hs : openLoops (slide up v l c d) = slide up v l c (openLoops d) := openLoops_slide ..
    rw [hs]
    exact cong_relabel_slide T hv0 hw (List.mem_range.1 hv') l
      (List.mem_range.1 hc) (by rw [legMark_def]; exact hnext.openLoops)

end SKTG

namespace ArrowSpace

open SKTG ArrowAlgebra FoamValue StrandsPush
open IsFoamOf (toFoam foamType)

variable {K : Type*} [Field K] [CharZero K]
  {Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
  (hZ : IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z)
  (hg : ∀ α x, IsGroupLike K true (Z α x)) {V : Series K 2} (hV : IsVertexValue K true Z V)
  {C : Series K 1}
  (hC : IsPlacedOnStrands K true true (Function.Embedding.refl (Fin 1)) C (capValue K true Z))

include hZ hg hV hC

/-- **Isotopic diagrams of knotted graphs have one opened value.** -/
theorem openedValue_eq_of_isotopic {d d' : Diagram Bool} (h : Isotopic d d') :
    openedValue K (BoxValues.standard (fun _ => V) C) d =
      openedValue K (BoxValues.standard (fun _ => V) C) d' := by
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  | rel d d' hm =>
    funext m
    show toOpened K (value K true _ (openLoops (relabel (foamType d) d)) m) =
      toOpened K (value K true _ (openLoops (relabel (foamType d') d')) m)
    rw [foamType_eq_of_move hm]
    have hwd : ∀ {e : Diagram Bool}, IsDiagram e → (relabel (foamType d) e).WenFree :=
      fun {e} he hm' => by
        have e' : (relabel (foamType d) e).marks = e.marks :=
          congrArg List.flatten (words_mapEnds _ e)
        rw [e'] at hm'
        exact he.2.2.1 hm'
    by_cases hr : Relisted d d'
    · refine toOpened_value_openLoops_relisted K _ (valid_relabel _ hm.1.1) (hwd hm.1) ?_ ?_ m
      · show 0 < d.ends
        rcases hm.1.2.2.2.1 with e | e <;> omega
      · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hr
        refine ⟨h1, ?_, h3, h4, h5.map _, h6⟩
        show (List.range d'.vertices.length).map _ = (List.range d.vertices.length).map _
        rw [h2]
    · have hv : (openLoops (relabel (foamType d) d)).Valid :=
        valid_openLoops (valid_relabel _ hm.1.1)
      have hv' : (openLoops (relabel (foamType d) d')).Valid :=
        valid_openLoops (valid_relabel _ hm.2.1.1)
      have hw : (openLoops (relabel (foamType d) d)).WenFree := fun e =>
        hwd hm.1 ((marks_openLoops_perm _).mem_iff.1 e)
      have hw' : (openLoops (relabel (foamType d) d')).WenFree := fun e =>
        hwd hm.2.1 ((marks_openLoops_perm _).mem_iff.1 e)
      have e := ((hZ.hasValue_standard hg hV hC hv hw).congr
        (cong_relabel_openLoops (foamType d) hm hr)).unique
          (hZ.hasValue_standard hg hV hC hv' hw')
      rw [congrFun e m]

end ArrowSpace

end WFoamB
