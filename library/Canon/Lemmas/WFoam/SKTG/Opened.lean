import Canon.Lemmas.WFoam.RelSpan.Stable
import Canon.Lemmas.WFoam.RelSpan.Fuse
import Canon.Lemmas.WFoam.ArrowWenFree
import Canon.WFoam.Compatible
import Canon.Lemmas.WFoam.SKTG.Graph
import Canon.Lemmas.WFoam.OrientRelation
import Canon.Lemmas.WFoam.Eval.Restrict

/-!
# Arrow diagrams with the closed components cut open

The closed components of a diagram of a knotted graph are numbered, those of an arrow diagram
are not. So a closed component is cut open at its starting point, at a pair of new tangle ends
numbered after the others, the first component at the last pair. In the arrow diagrams modulo
the slides of an arrow end across such a pair the starting point does not matter. The images
of the chord diagrams under `α` and the values of foam diagrams are compared there.

## Main definitions

* `WFoamB.Diagram.openLoops`: the closed components cut open.
* `WFoamB.ArrowSpace.slides`, `WFoamB.ArrowSpace.Opened`, `WFoamB.ArrowSpace.toOpened`: arrow
  diagrams modulo slides across the pairs.
* `WFoamB.ArrowSpace.openedAlpha`, `WFoamB.ArrowSpace.openedValue`: `α` of a chord diagram and
  the value of the foam of a diagram, in that quotient.

## Main results

* `WFoamB.ArrowSpace.toOpened_slide`: the slide relation.
-/

namespace WFoamB

open Diagram SKTG IsFoamOf ArrowFlow

namespace Diagram

variable {σ : Type}

/-- The closed components cut open at their starting points: the component number `i` of `L`
at the pair of new ends number `L - 1 - i`, of which the first stops it and the second starts
it. -/
def openLoops (d : Diagram σ) : Diagram σ :=
  mk (d.ends + 2 * d.loops.length) d.vertices d.caps
    (d.strands ++ d.loops.reverse.zipIdx.map fun a =>
      (End.tangle (d.ends + 2 * a.2 + 1), a.1, End.tangle (d.ends + 2 * a.2))) [] d.chords

theorem openLoops_of_loops_eq_nil {d : Diagram σ} (h : d.loops = []) : openLoops d = d := by
  conv_rhs => rw [← mk_eta d]
  simp [openLoops, h]

/-- Opening the closed components keeps the marks. -/
theorem marks_openLoops_perm (d : Diagram σ) : (openLoops d).marks.Perm d.marks := by
  simp only [marks, words, openLoops, strands_mk, loops_mk, List.append_nil, List.map_append,
    List.flatten_append, List.map_map]
  refine List.Perm.append_left _ ?_
  rw [show ((fun t : Strand => t.2.1) ∘ fun a : List Mark × ℕ =>
    (End.tangle (d.ends + 2 * a.2 + 1), a.1, End.tangle (d.ends + 2 * a.2))) = Prod.fst from rfl,
    List.zipIdx_map_fst]
  exact (List.reverse_perm _).flatten

/-- Opening the closed components commutes with changes of the marks. -/
theorem openLoops_bindMarks (f : Mark → List Mark) (d : Diagram σ) :
    openLoops (d.bindMarks f) = (openLoops d).bindMarks f := by
  simp only [openLoops, Diagram.bindMarks, setStrands, setLoops, strands_mk, loops_mk, ends_mk,
    vertices_mk, caps_mk, chords_mk, List.length_map, List.map_append, List.map_map,
    ← List.map_reverse, List.zipIdx_map]
  rfl

end Diagram

namespace ArrowSpace

variable (K : Type*) [Field K]

/-- The slides of an arrow end across a pair of tangle ends after the first one, an even number
of ends before the last, of which the first is a stop and the second a start. -/
noncomputable def slides : Submodule K (Raw K true) :=
  Submodule.span K {x | ∃ (D : Diagram Unit) (k : ℕ) (m : Mark), D.Valid ∧ D.WenFree ∧
    0 < k ∧ k + 2 ≤ D.ends ∧ Even (D.ends - k) ∧ D.isOut (End.tangle k) = true ∧
    D.isOut (End.tangle (k + 1)) = false ∧ m ∈ D.marks ∧
    x = of K true (appendAt (End.tangle k) m (D.bindMarks (rmF m))) -
      of K true (prependAt (End.tangle (k + 1)) m (D.bindMarks (rmF m)))}

/-- The arrow diagrams modulo slides across the pairs of ends. -/
abbrev Opened : Type _ :=
  Raw K true ⧸ slides K

/-- The quotient map. -/
noncomputable def toOpened : Raw K true →ₗ[K] Opened K :=
  (slides K).mkQ

/-- An arrow end slides across a pair. -/
theorem toOpened_slide {D : Diagram Unit} (hD : D.Valid) (hw : D.WenFree) {k : ℕ} (h0 : 0 < k)
    (hk : k + 2 ≤ D.ends) (he : Even (D.ends - k)) (h1 : D.isOut (End.tangle k) = true)
    (h2 : D.isOut (End.tangle (k + 1)) = false) {m : Mark} (hm : m ∈ D.marks) :
    toOpened K (of K true (appendAt (End.tangle k) m (D.bindMarks (rmF m)))) =
      toOpened K (of K true (prependAt (End.tangle (k + 1)) m (D.bindMarks (rmF m)))) := by
  rw [← sub_eq_zero, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).2
    (Submodule.subset_span ⟨D, k, m, hD, hw, h0, hk, he, h1, h2, hm, rfl⟩)

/-- `α` of a chord diagram with the closed components cut open. -/
noncomputable def openedAlpha : (ChordRel.Diag →₀ K) →ₗ[K] Opened K :=
  Finsupp.linearCombination K fun d : ChordRel.Diag =>
    toOpened K (mk K true (Orientation.orientSum K (openLoops (toFoam d.1))))

/-- The value of the foam of a diagram of a knotted graph with the closed components cut
open. -/
noncomputable def openedValue (X : BoxValues K) (d : Diagram Bool) (m : ℕ) : Opened K :=
  toOpened K (value K true X (openLoops (toFoam d)) m)

end ArrowSpace

end WFoamB
