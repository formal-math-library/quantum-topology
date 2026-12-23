/-
Renumbering the crossings of a Gauss diagram.
-/
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.DiagramOf
import Canon.Lemmas.WFoam.SKTG.Isotopy.Named

/-!
# Renumbered Gauss diagrams

Gauss diagrams that differ in the numbers of the crossings describe the same diagram in the plane.

## Main results

* `RefinedNotions.TrivalentIsotopy.isRewritten_relabel`: the crossings get other numbers.
* `RefinedNotions.TrivalentIsotopy.isRewritten_of_numbers`: the crossings of a diagram are numbered.
-/

namespace RefinedNotions.TrivalentIsotopy

open WFoamB WFoamB.Diagram WFoamB.SKTG

/-- The marks at crossings with other numbers. -/
theorem map_allMarks {f : ℕ → ℕ} {m n : ℕ} (h : ((List.range m).map f).Perm (List.range n)) :
    ((allMarks m).map (Mark.map f)).Perm (allMarks n) := by
  have h1 := h.flatMap_right fun c => [Mark.over c, Mark.under c]
  rw [List.flatMap_map] at h1
  rw [allMarks, List.map_flatMap]
  exact h1

/-- A diagram whose crossings get other numbers, with their signs carried along, describes the same
diagram in the plane. -/
theorem isRewritten_relabel {e : Diagram Bool} (he : e.Valid) {f : ℕ → ℕ} {l : List Bool}
    (h' : (e.relabel f l).Valid) (hl : ∀ c < e.chords.length, l[f c]? = e.chords[c]?) :
    IsRewritten e (e.relabel f l) :=
  Relation.ReflTransGen.mono (fun _ _ => Or.inr) _ _ (reflTransGen_renumber_relabel he h' hl)

/-- A numbering of the crossings of a diagram gives the same diagram in the plane. -/
theorem isRewritten_of_numbers {f : ℕ → ℕ} {d e : Diagram Bool} (hd : d.Valid)
    (h : Numbers f (sgn d) d e) : IsRewritten d e := by
  rw [← h.relabel_eq]
  refine isRewritten_relabel hd (h.relabel_eq.symm ▸ h.valid) fun c hc => ?_
  have hn : c ∈ names d := Or.inl (hd.mem_marks hc).1
  have h1 := h.sgn_eq c hn
  unfold sgn at h1
  rw [List.getD_eq_getElem _ _ (h.lt hn), List.getD_eq_getElem _ _ hc] at h1
  rw [List.getElem?_eq_getElem (h.lt hn), List.getElem?_eq_getElem hc, h1]

end RefinedNotions.TrivalentIsotopy
