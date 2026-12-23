import Canon.Lemmas.WFoam.SKTG.Isotopy.UnzipNext
import Canon.Lemmas.WFoam.SKTG.Isotopy.UnzipSlide

/-!
# Unzips respect isotopy

An unzip of an edge, applied to isotopic diagrams, gives isotopic diagrams.

## Main results

* `WFoamB.SKTG.Isotopic.unzip`: the unzip respects isotopy.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram ChordRel

variable {d e e' : Diagram Bool} {v v' : ℕ}

/-- The diagram is returned unchanged when there is no edge to unzip. -/
theorem unzipFrom_of_forall_not (h : ∀ v', ¬ UnzipAt v v' e) : unzipFrom v e = e := by
  unfold unzipFrom
  split
  · rename_i a w v' l hs
    refine if_neg fun hl => ?_
    obtain ⟨rfl, hu⟩ := hl
    have ha : a = End.leg v 0 := of_decide_eq_true (List.find?_some (p := fun s : Strand =>
      decide (s.1 = End.leg v 0)) hs)
    exact h v' ⟨hu, List.mem_map.2 ⟨_, List.mem_of_find?_eq_some hs, ha ▸ rfl⟩⟩
  · rfl

/-- A move keeps the start of the edge that stops at a given end. -/
theorem Move.map_strandInto (h : Move d e) (ε : End) :
    (e.strandInto ε).map Prod.fst = (d.strandInto ε).map Prod.fst := by
  have key : ∀ d : Diagram Bool, (d.strandInto ε).map Prod.fst =
      ((d.strands.map fun t => (t.1, t.2.2)).find? fun p => decide (p.2 = ε)).map Prod.fst :=
    fun d => by
      rw [List.find?_map, Option.map_map]
      rfl
  rw [key, key]
  refine congrArg (Option.map Prod.fst)
    (find?_eq_of_perm h.shape.2.1.symm fun a ha b hb pa pb => ?_).symm
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hb
  rw [eq_of_at h.1.1.1 ht hu (Or.inr (of_decide_eq_true pa)) (Or.inr (of_decide_eq_true pb))]

/-- **The fourth move and the unzip.** -/
theorem isotopic_unzipFrom_of_slide (he : IsDiagram e) (h : Slide e e') (hu : UnzipAt v v' e) :
    Isotopic (unzipFrom v e) (unzipFrom v e') := by
  obtain ⟨up, u, hul, l, c, hc, hn, rfl⟩ := h
  have h0 : ∀ {e : Diagram Bool} {up : Bool} {c : ℕ}, IsDiagram e → UnzipAt v v' e →
      u < e.vertices.length → c < e.chords.length → NextTo (legMark up c) (End.leg u 0) e →
      Isotopic (unzipFrom v e) (unzipFrom v (slide up u 0 c e)) := fun he hu hul hc hn =>
    isotopic_unzipFrom_slide he hu hul hc hn fun _ => rfl
  have h1 : ∀ {e : Diagram Bool} {up : Bool} {c : ℕ}, IsDiagram e → UnzipAt v v' e →
      u < e.vertices.length → c < e.chords.length → NextTo (legMark up c) (End.leg u 1) e →
      Isotopic (unzipFrom v e) (unzipFrom v (slide up u 1 c e)) :=
    isotopic_unzipFrom_of_next h0
  have h2 : ∀ {e : Diagram Bool} {up : Bool} {c : ℕ}, IsDiagram e → UnzipAt v v' e →
      u < e.vertices.length → c < e.chords.length → NextTo (legMark up c) (End.leg u 2) e →
      Isotopic (unzipFrom v e) (unzipFrom v (slide up u 2 c e)) :=
    isotopic_unzipFrom_of_next h1
  have hul := List.mem_range.1 hul
  have hc := List.mem_range.1 hc
  have hl : ∀ l : Leg, l = 0 ∨ l = 1 ∨ l = 2 := by decide
  rcases hl l with rfl | rfl | rfl
  exacts [h0 he hu hul hc hn, h1 he hu hul hc hn, h2 he hu hul hc hn]

/-- The unzip of the edge at a vertex respects the moves. -/
theorem Move.isotopic_unzipFrom (h : Move e e') (v : ℕ) :
    Isotopic (unzipFrom v e) (unzipFrom v e') := by
  by_cases hu : ∃ v', UnzipAt v v' e
  · obtain ⟨v', hu⟩ := hu
    have hu' := (h.unzipAt_iff v v').2 hu
    have hP := h.1.unzipFrom v
    obtain ⟨he, he', h | h | h | h | h | h⟩ := h
    · exact isotopic_unzipFrom_of_relisted he he' h hu hP
    · obtain ⟨f, hf⟩ := numbers_renumber he.1 he'.1 h (s := sgn e) fun _ _ => rfl
      exact isotopic_unzipFrom_of_numbers he he' (numbers_self he.1) hf hu hu' hP
    · exact isotopic_unzipFrom_of_moveR1s he he' h hu hP (he'.unzipFrom v)
    · exact isotopic_unzipFrom_of_moveR2 he he' h hu hu' hP
    · exact isotopic_unzipFrom_of_moveR3 he he' h hu hP
    · exact isotopic_unzipFrom_of_slide he h hu
  · rw [unzipFrom_of_forall_not fun v' hv => hu ⟨v', hv⟩,
      unzipFrom_of_forall_not fun v' hv => hu ⟨v', (h.unzipAt_iff v v').1 hv⟩]
    exact .rel _ _ h

/-- The unzip of the edge at an end respects the moves. -/
theorem Move.isotopic_unzip (h : Move e e') (ε : End) : Isotopic (unzip ε e) (unzip ε e') := by
  rcases ε with i | ⟨v, l⟩ | c
  · exact .rel _ _ h
  · have h1 : (e'.strandFrom (End.leg v 0)).isSome = (e.strandFrom (End.leg v 0)).isSome := by
      rw [Bool.eq_iff_iff, strandFrom_isSome_iff, strandFrom_isSome_iff]
      have := (h.shape.2.1.map Prod.fst).mem_iff (a := End.leg v 0)
      rwa [List.map_map, List.map_map] at this
    have h2 := h.map_strandInto (End.leg v 0)
    show Isotopic (unzip (End.leg v l) e) (unzip (End.leg v l) e')
    by_cases hl : l = 0
    · simp only [unzip, if_pos hl]
      rcases hs : e.strandFrom (End.leg v 0) with _ | t <;>
        rcases hs' : e'.strandFrom (End.leg v 0) with _ | t' <;> rw [hs, hs'] at h1
      · rcases ht : e.strandInto (End.leg v 0) with _ | ⟨a, w, b⟩ <;>
          rcases ht' : e'.strandInto (End.leg v 0) with _ | ⟨a', w', b'⟩ <;> rw [ht, ht'] at h2
        · exact .rel _ _ h
        · cases h2
        · cases h2
        · obtain rfl : a' = a := Option.some.inj h2
          rcases a' with i | ⟨v', l'⟩ | c
          · exact .rel _ _ h
          · dsimp only
            split_ifs
            · exact h.isotopic_unzipFrom v'
            · exact .rel _ _ h
          · exact .rel _ _ h
      · cases h1
      · cases h1
      · exact h.isotopic_unzipFrom v
    · simp only [unzip, if_neg hl]
      exact .rel _ _ h
  · exact .rel _ _ h

/-- **The unzip respects isotopy.** -/
theorem Isotopic.unzip (h : Isotopic e e') (ε : End) : Isotopic (unzip ε e) (SKTG.unzip ε e') := by
  induction h with
  | rel _ _ h => exact h.isotopic_unzip ε
  | refl _ => exact .refl _
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans _ _ _ h'

end WFoamB.SKTG
