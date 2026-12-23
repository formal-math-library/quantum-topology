import Canon.Lemmas.WFoam.SKTG.OpenedDesc
import Canon.Lemmas.WFoam.SKTG.ToFoamUnzip

/-!
# The skeleton of a diagram with the closed components cut open

Diagrams on one skeleton have the same directions and foam types, and their foams with the
closed components cut open lie on one skeleton.

## Main results

* `WFoamB.Diagram.SameEdges.toFoam`, `WFoamB.Diagram.SameEdges.openLoops`.
* `WFoamB.SKTG.sameEdges_of_quot_eq`: graphs of one skeleton.
-/

namespace WFoamB

open Diagram
open IsFoamOf (toFoam foamType)

namespace Diagram

variable {σ τ : Type} {d : Diagram σ} {d' : Diagram τ}

theorem SameEdges.starts_perm (h : SameEdges d d') : d'.starts.Perm d.starts := by
  have := h.2.2.2.1.map Prod.fst
  simpa [Diagram.starts, Function.comp_def] using this

theorem SameEdges.stops_perm (h : SameEdges d d') : d'.stops.Perm d.stops := by
  have := h.2.2.2.1.map Prod.snd
  simpa [Diagram.stops, Function.comp_def] using this

theorem SameEdges.isOut_eq (h : SameEdges d d') (e : End) : d'.isOut e = d.isOut e := by
  rw [Bool.eq_iff_iff, isOut_iff, isOut_iff]
  exact h.stops_perm.mem_iff

theorem SameEdges.isSome_strandFrom (h : SameEdges d d') (e : End) :
    (d'.strandFrom e).isSome = (d.strandFrom e).isSome := by
  rw [Bool.eq_iff_iff, strandFrom_isSome_iff, strandFrom_isSome_iff]
  exact h.starts_perm.mem_iff

theorem SameEdges.isSome_strandAt (h : SameEdges d d') (e : End) :
    (d'.strandAt e).isSome = (d.strandAt e).isSome := by
  have key : ∀ {υ : Type} (x : Diagram υ), (x.strandAt e).isSome = true ↔
      e ∈ x.starts ∨ e ∈ x.stops := fun x => by
    simp only [strandAt, List.find?_isSome, decide_eq_true_eq, Diagram.starts, Diagram.stops,
      List.mem_map]
    exact ⟨fun ⟨t, ht, h⟩ => h.imp (fun h => ⟨t, ht, h⟩) fun h => ⟨t, ht, h⟩,
      fun h => h.elim (fun ⟨t, ht, h⟩ => ⟨t, ht, Or.inl h⟩) fun ⟨t, ht, h⟩ => ⟨t, ht, Or.inr h⟩⟩
  rw [Bool.eq_iff_iff, key, key]
  exact or_congr h.starts_perm.mem_iff h.stops_perm.mem_iff

/-- The edge between two ends is the same in two diagrams on one skeleton. -/
theorem SameEdges.exists_strandFrom (h : SameEdges d d') (hd' : d'.HasSkeleton) {a b : End}
    {w : List Mark} (hs : d.strandFrom a = some (a, w, b)) :
    ∃ w', d'.strandFrom a = some (a, w', b) := by
  have hm : (a, b) ∈ d'.strands.map fun s => (s.1, s.2.2) :=
    h.2.2.2.1.mem_iff.2 (List.mem_map.2 ⟨_, List.mem_of_find?_eq_some hs, rfl⟩)
  obtain ⟨t, ht, he⟩ := List.mem_map.1 hm
  simp only [Prod.mk.injEq] at he
  refine ⟨t.2.1, ?_⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1
    (strandFrom_isSome_iff.2 (List.mem_map.2 ⟨t, ht, he.1⟩) : (d'.strandFrom a).isSome)
  rw [hx, show x = t from List.inj_on_of_nodup_map hd'.nodup_starts
    (List.mem_of_find?_eq_some hx) ht
    ((of_decide_eq_true (List.find?_some (p := fun s : Strand => decide (s.1 = a)) hx)).trans
      he.1.symm), ← he.1, ← he.2]

theorem SameEdges.foamType_eq (h : SameEdges d d') : foamType d' = foamType d := by
  funext v
  unfold IsFoamOf.foamType
  rw [h.2.1, h.isSome_strandFrom, h.isSome_strandFrom]

/-- A renaming of the ends keeps diagrams on one skeleton on one skeleton. -/
theorem SameEdges.mapEnds {d : Diagram σ} {d' : Diagram τ} (h : SameEdges d d') (f : End → End) :
    SameEdges (d.mapEnds f) (d'.mapEnds f) := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩
  have := h.2.2.2.1.map fun p : End × End => (f p.1, f p.2)
  simpa [Diagram.mapEnds, setStrands, List.map_map, Function.comp_def] using this

/-- The foams of diagrams on one skeleton lie on one skeleton. -/
theorem SameEdges.toFoam (h : SameEdges d d') :
    SameEdges (IsFoamOf.toFoam d) (IsFoamOf.toFoam d') := by
  rw [SKTG.toFoam_eq_relabel, SKTG.toFoam_eq_relabel, h.foamType_eq]
  refine ⟨h.1, ?_, h.2.2.1, ?_, h.2.2.2.2⟩
  · show (List.range d'.vertices.length).map _ = (List.range d.vertices.length).map _
    rw [h.2.1]
  · have := h.2.2.2.1.map fun p : End × End =>
      (SKTG.flipEnd (foamType d) p.1, SKTG.flipEnd (foamType d) p.2)
    simpa [SKTG.relabel, Diagram.mapEnds, setStrands, setVertices, Function.comp_def] using this

/-- The edges of the closed components cut open depend only on their number. -/
theorem map_pairs (n : ℕ) (l : List (List Mark)) :
    (l.zipIdx.map fun a =>
      ((End.tangle (n + 2 * a.2 + 1), a.1, End.tangle (n + 2 * a.2)) : Strand)).map
        (fun s => (s.1, s.2.2)) =
      (List.range l.length).map fun j => (End.tangle (n + 2 * j + 1), End.tangle (n + 2 * j)) := by
  rw [List.map_map, List.range_eq_range', ← List.zipIdx_map_snd 0 l, List.map_map]
  rfl

/-- Cutting the closed components of diagrams on one skeleton open gives diagrams on one
skeleton. -/
theorem SameEdges.openLoops (h : SameEdges d d') :
    SameEdges (Diagram.openLoops d) (Diagram.openLoops d') := by
  have hn : d'.ends = d.ends := h.1
  have hl : d'.loops.length = d.loops.length := h.2.2.2.2
  refine ⟨?_, h.2.1, h.2.2.1, ?_, rfl⟩
  · simp only [Diagram.openLoops, ends_mk, hn, hl]
  · simp only [Diagram.openLoops, strands_mk, List.map_append]
    rw [map_pairs, map_pairs, List.length_reverse, List.length_reverse, hn, hl]
    exact h.2.2.2.1.append_right _

/-- Forgetting the marks keeps the skeleton. -/
theorem sameEdges_skeleton (d : Diagram σ) : SameEdges d (d.skeleton : Diagram τ) :=
  ⟨rfl, rfl, rfl, List.Perm.of_eq (by simp [Diagram.skeleton, Function.comp_def]),
    by simp [Diagram.skeleton]⟩

/-- Wen-free marks stay so when the closed components are cut open. -/
theorem wenFree_openLoops {d : Diagram σ} (hw : d.WenFree) : (Diagram.openLoops d).WenFree :=
  fun h => hw ((marks_openLoops_perm d).mem_iff.1 h)

end Diagram

namespace SKTG

/-- Graphs of one skeleton have the same edges. -/
theorem sameEdges_of_quot_eq {g g' : Diagram Unit}
    (h : (Quot.mk _ g : SKTG.Skeleton) = Quot.mk _ g') : SameEdges g g' := by
  refine Relation.EqvGen.rec (motive := fun a b _ => SameEdges a b) (fun a b hab => ?_)
    SameEdges.refl (fun _ _ _ e => e.symm) (fun _ _ _ _ _ e e' => e.trans e')
    (Quot.eqvGen_exact h)
  obtain ⟨h1, h2, h3, -, h5, h6⟩ := (ChordRel.relisted_iff a b).1 hab.2
  exact ⟨h1, h2, h3, h5.map _, by simpa using congrArg List.length h6⟩

/-- A diagram lies on the edges of each representative of its skeleton. -/
theorem sameEdges_of_skeleton_eq {σ : Type} {g : Diagram Unit} {d : Diagram σ}
    (h : (Quot.mk _ g : SKTG.Skeleton) = Quot.mk _ (d.skeleton : Diagram Unit)) :
    SameEdges g d :=
  (sameEdges_of_quot_eq h).trans (sameEdges_skeleton d).symm

/-- The foam of a valid diagram with the closed components cut open is valid. -/
theorem valid_openLoops_toFoam {σ : Type} {d : Diagram σ} (hd : d.Valid) :
    (openLoops (toFoam d)).Valid :=
  valid_openLoops (valid_relabel _ hd)

end SKTG

end WFoamB
