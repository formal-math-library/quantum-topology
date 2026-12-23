import Canon.Lemmas.WFoam.SKTG.Isotopy.Double
import Canon.Lemmas.WFoam.SKTG.Isotopy.Reverse
import Canon.Lemmas.WFoam.SKTG.Isotopy.Within

/-!
# Unzips of a diagram written differently

A diagram may list its edges in another order, start its closed components elsewhere or number its
crossings differently; its unzip is the same, up to such changes.

## Main results

* `WFoamB.SKTG.isotopic_unzipFrom_of_relisted`, `WFoamB.SKTG.isotopic_unzipFrom_of_numbers`.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram ChordRel

variable {s : ℕ → Bool} {d e e' : Diagram Bool} {v v' : ℕ}

/-- Moves keep the edges that can be unzipped. -/
theorem Move.unzipAt_iff (h : Move e e') (v v' : ℕ) : UnzipAt v v' e' ↔ UnzipAt v v' e := by
  have h1 := fun l => (h.shape.2.1.map Prod.fst).mem_iff (a := End.leg v' l)
  unfold UnzipAt Unzippable
  rw [h.shape.1, h.isOut_eq, h.isOut_eq, h.shape.2.1.mem_iff]
  simp only [List.map_map] at h1
  rw [strandFrom_isSome_iff, strandFrom_isSome_iff, strandFrom_isSome_iff, strandFrom_isSome_iff]
  exact and_congr_left fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr (h1 1) (h1 2)

/-- The unzip respects writing diagrams differently. -/
theorem isotopic_unzipFrom_of_relisted (he : IsDiagram e) (he' : IsDiagram e') (h : Relisted e e')
    (hu : UnzipAt v v' e) (hP : IsDiagram (unzipFrom v e)) :
    Isotopic (unzipFrom v e) (unzipFrom v e') := by
  have hu' := (Move.unzipAt_iff ⟨he, he', Or.inl h⟩ v v').2 hu
  obtain ⟨f, hf⟩ := numbers_unzipNamed (numbers_self he.1) he hu
  obtain ⟨f', hf'⟩ := numbers_unzipNamed (numbers_self he'.1) he' hu'
  have hs : sgn e' = sgn e := by
    unfold sgn
    rw [h.2.2.2.1]
  rw [hs] at hf'
  have hF := (find_eq he.1.1 h.2.2.2.2.1 (End.leg v 0)).2.1
  have hw : edgeWord v e' = edgeWord v e := by
    unfold edgeWord
    rw [hF]
  have hr : Relisted (edgeRest v e) (edgeRest v e') := by
    unfold edgeRest
    rw [hF]
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hu.isSome
    rw [hs]
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.erase s, h.2.2.2.2.2⟩
  refine (Leads.isotopic (leads_of_relisted ?_) hf hP hf').2
  unfold unzipNamed
  rw [hw, h.1, h.2.1]
  refine Closing.relisted_finish _ ?_ (ready_unzipPre ?_ _ _ _ _)
  · have hZ := relisted_bindMarks hr
      (double (sgn e) (e.vertices.getD v true) (edgeWord v e) false)
    exact ⟨hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2.1, (hZ.2.2.2.2.1.cons _).cons _, hZ.2.2.2.2.2⟩
  · have hc := hu.edgeCut he.1.1 fun hm => he.2.2.1 (mem_marks_of_mem_edgeWord hm)
    have h1 : ∀ (φ : Mark → List Mark) (Z : Diagram Bool), (Z.bindMarks φ).starts = Z.starts ∧
        (Z.bindMarks φ).stops = Z.stops := fun φ Z =>
      ⟨by simp [starts, Diagram.bindMarks, setStrands, setLoops, Function.comp_def],
        by simp [stops, Diagram.bindMarks, setStrands, setLoops, Function.comp_def]⟩
    unfold EdgeCut at hc ⊢
    rwa [(h1 _ _).1, (h1 _ _).2]

/-- Numbering the crossings differently. -/
theorem isotopic_unzipFrom_of_numbers {f f' : ℕ → ℕ} (he : IsDiagram e) (he' : IsDiagram e')
    (hf : Numbers f s d e) (hf' : Numbers f' s d e') (hu : UnzipAt v v' e) (hu' : UnzipAt v v' e')
    (hP : IsDiagram (unzipFrom v e)) : Isotopic (unzipFrom v e) (unzipFrom v e') := by
  obtain ⟨g, hg⟩ := numbers_unzipNamed hf he hu
  obtain ⟨g', hg'⟩ := numbers_unzipNamed hf' he' hu'
  exact (hg.isotopic hg' hP).2

end WFoamB.SKTG
