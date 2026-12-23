import Canon.Lemmas.WFoam.ChordRel.Region

/-!
# Maps of chord diagrams that carry relations to relations

A map of chord diagrams that keeps the chords and vertices of its argument, renumbered by
shifts, that commutes with changes of their marks and that lets a chord end next to a vertex
stay there up to the relations sends the relations of chord diagrams to relations
(`WFoamB.ChordRel.IsNatural.respectsOn`).
-/

namespace WFoamB.ChordRel

open Diagram SKTG ArrowFlow ArrowOp

/-- Renaming the marks is replacing each by a word with one letter. -/
theorem mapMarks_eq_bindMarks {σ : Type} (g : Mark → Mark) (d : Diagram σ) :
    d.mapMarks g = d.bindMarks fun z => [g z] := by
  have e : ∀ w : List Mark, w.flatMap (fun z => [g z]) = w.map g := fun w => by
    induction w with
    | nil => rfl
    | cons z t ih => rw [List.flatMap_cons, List.map_cons, ih]; rfl
  simp [Diagram.mapMarks, Diagram.bindMarks, e]

variable {K : Type*} [Field K]

/-- The conditions on a map `core` of chord diagrams: it puts the chord `c` and the vertex `v`
of a diagram at `c + o` and `v + p`, the marks `others` besides those of the diagram being
those of other chords; it commutes with changes of the marks of the diagram, keeps the
directions at its vertices, and does not distinguish two writings of a diagram, nor a chord end
next to a vertex of the argument from one next to that vertex of the value, up to the
relations. -/
structure IsNatural (K : Type*) [Field K] (P : Diagram Unit → Prop)
    (core : Diagram Unit → Diagram Unit) (o p : ℕ) (others : Diagram Unit → List Mark) : Prop where
  /-- The condition depends on the shape only. -/
  congr : ∀ d d', P d → SameShape d d' → P d'
  /-- The values are chord diagrams. -/
  chord : ∀ d, P d → IsChordDiagram d → IsChordDiagram (core d)
  /-- The shifted chords are chords of the value. -/
  length_chords : ∀ d, P d → IsChordDiagram d →
    o + d.chords.length ≤ (core d).chords.length
  /-- The shifted vertices are vertices of the value. -/
  length_vertices : ∀ d, P d → IsChordDiagram d →
    p + d.vertices.length ≤ (core d).vertices.length
  /-- The shifted marks are marks of the value. -/
  mem_marks : ∀ d, P d → IsChordDiagram d → ∀ z ∈ d.marks,
    Mark.map (· + o) z ∈ (core d).marks
  /-- The other marks belong to other chords. -/
  others_far : ∀ d, P d → IsChordDiagram d → ∀ z ∈ others d,
    ∃ c, z.chord = some c ∧ (c < o ∨ o + d.chords.length ≤ c)
  /-- Changes of the marks are carried over. -/
  bind : ∀ d, P d → IsChordDiagram d → ∀ f f' : Mark → List Mark,
    (∀ z ∈ d.marks, f' (Mark.map (· + o) z) = (f z).map (Mark.map (· + o))) →
      (∀ z ∈ others d, f' z = [z]) → core (d.bindMarks f) = (core d).bindMarks f'
  /-- Two writings have one class. -/
  relisted : ∀ d d', P d → IsChordDiagram d → IsChordDiagram d' → Relisted d d' →
    cls K (core d) = cls K (core d')
  /-- The directions at the vertices are kept. -/
  isOut : ∀ d, P d → IsChordDiagram d → ∀ v l, v < d.vertices.length →
    (core d).isOut (End.leg (v + p) l) = d.isOut (End.leg v l)
  /-- A chord end next to a vertex stays there, up to the relations. -/
  insert : ∀ d, P d → IsChordDiagram d → ∀ m ∈ d.marks, ∀ v l, v < d.vertices.length →
    cls K (core (Diagram.insertAt (End.leg v l) m (d.bindMarks (rmF m)))) =
      cls K (Diagram.insertAt (End.leg (v + p) l) (Mark.map (· + o) m)
        (core (d.bindMarks (rmF m))))

variable {P : Diagram Unit → Prop} {core : Diagram Unit → Diagram Unit} {o p : ℕ}
  {others : Diagram Unit → List Mark}

/-- The other marks are no shifted marks of the diagram. -/
theorem IsNatural.others_ne (h : IsNatural K P core o p others) {d : Diagram Unit} (hP : P d)
    (hd : IsChordDiagram d) {z : Mark} (hz : z ∈ others d) {x : Mark} (hx : x ∈ d.marks) :
    z ≠ Mark.map (· + o) x := by
  obtain ⟨c, hc, hfar⟩ := h.others_far d hP hd z hz
  intro e
  rcases mark_cases x with ⟨c', rfl⟩ | ⟨c', rfl⟩ | rfl
  rotate_left 2
  · exact absurd rfl (hd.ne_wen hx)
  all_goals
    have hlt : c' < d.chords.length := hd.1.chord_lt hx rfl
    subst e
    have : c' + o = c := Option.some.inj hc
    omega

/-- A natural map sends relations to relations. -/
theorem IsNatural.respectsOn (h : IsNatural K P core o p others) :
    RespectsOn K P fun d => cls K (core d) where
  rewrite d d' hP hd hd' hr := by
    rcases hr with hr | ⟨σ, rfl⟩ | ⟨c, rfl⟩
    · exact h.relisted d d' hP hd hd' hr
    · let σ' : ℕ → ℕ := fun c =>
        if o ≤ c ∧ c < o + d.chords.length then σ (c - o) + o else c
      have e : core (d.mapMarks (Mark.map σ)) = (core d).mapMarks (Mark.map σ') := by
        rw [mapMarks_eq_bindMarks, mapMarks_eq_bindMarks]
        refine h.bind d hP hd _ _ (fun z hz => ?_) fun z hz => ?_
        · rcases mark_cases z with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
          · have := hd.1.chord_lt hz (c := c) rfl
            show [Mark.over (σ' (c + o))] = [Mark.over (σ c + o)]
            simp only [σ']
            rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel]
          · have := hd.1.chord_lt hz (c := c) rfl
            show [Mark.under (σ' (c + o))] = [Mark.under (σ c + o)]
            simp only [σ']
            rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel]
          · rfl
        · obtain ⟨c, hc, hfar⟩ := h.others_far d hP hd z hz
          rcases mark_cases z with ⟨c', rfl⟩ | ⟨c', rfl⟩ | rfl
          · obtain rfl : c' = c := Option.some.inj hc
            show [Mark.over (σ' c')] = [Mark.over c']
            simp only [σ']
            rw [if_neg fun h' => by omega]
          · obtain rfl : c' = c := Option.some.inj hc
            show [Mark.under (σ' c')] = [Mark.under c']
            simp only [σ']
            rw [if_neg fun h' => by omega]
          · rfl
      exact (respects_cls K).rewrite _ _ trivial (h.chord d hP hd)
        (h.chord _ (h.congr d _ hP (sameShape_mapMarks _ d)) hd') (Or.inr (Or.inl ⟨σ', e⟩))
    · by_cases hc : c < d.chords.length
      · let g : Mark → Mark := fun z => if z = Mark.over c then Mark.under c
          else if z = Mark.under c then Mark.over c else z
        let g' : Mark → Mark := fun z => if z = Mark.over (c + o) then Mark.under (c + o)
          else if z = Mark.under (c + o) then Mark.over (c + o) else z
        have e : core (d.mapMarks g) = (core d).mapMarks g' := by
          rw [mapMarks_eq_bindMarks, mapMarks_eq_bindMarks]
          refine h.bind d hP hd _ _ (fun z hz => ?_) fun z hz => ?_
          · have inj : Function.Injective (Mark.map (· + o)) :=
              Mark.map_injective (add_left_injective o)
            have a1 : Mark.over (c + o) = Mark.map (· + o) (Mark.over c) := rfl
            have a2 : Mark.under (c + o) = Mark.map (· + o) (Mark.under c) := rfl
            simp only [g, g', a1, a2, inj.eq_iff, List.map_cons, List.map_nil]
            split_ifs <;> rfl
          · have b1 := h.others_ne hP hd hz (over_mem_marks hd.1 hc)
            have b2 := h.others_ne hP hd hz (under_mem_marks hd.1 hc)
            show [g' z] = [z]
            simp only [g']
            rw [if_neg (show z ≠ Mark.over (c + o) from b1),
              if_neg (show z ≠ Mark.under (c + o) from b2)]
        exact (respects_cls K).rewrite _ _ trivial (h.chord d hP hd)
          (h.chord _ (h.congr d _ hP (sameShape_mapMarks g d)) hd') (Or.inr (Or.inr ⟨c + o, e⟩))
      · have e : d.swapMarks (Mark.over c) (Mark.under c) = d := by
          unfold swapMarks
          rw [mapMarks_eq_reword, reword_congr (ψ := id) fun w hw => ?_]
          · simp [reword]
          · refine (List.map_congr_left fun z hz => ?_).trans (List.map_id w)
            have hzm : z ∈ d.marks := List.mem_flatten.2 ⟨w, hw, hz⟩
            rw [if_neg fun e : z = Mark.over c => hc (hd.1.chord_lt hzm (by rw [e]; rfl)),
              if_neg fun e : z = Mark.under c => hc (hd.1.chord_lt hzm (by rw [e]; rfl))]
            rfl
        rw [e]
  fourT d a b hP hd ha hb hab := by
    have hle := h.length_chords d hP hd
    have key : ∀ m', m' ∈ d.marks → ∀ β, core (ArrowRel.reattach d (Mark.under a) m' β) =
        ArrowRel.reattach (core d) (Mark.under (a + o)) (Mark.map (· + o) m') β := by
      intro m' hm' β
      rw [reattach_eq, reattach_eq]
      have inj : Function.Injective (Mark.map (· + o)) :=
        Mark.map_injective (add_left_injective o)
      have a1 : Mark.under (a + o) = Mark.map (· + o) (Mark.under a) := rfl
      refine h.bind d hP hd _ _ (fun z _ => ?_) fun z hz => ?_
      · rw [a1]
        unfold reF
        simp only [inj.eq_iff]
        split_ifs <;> simp
      · exact reF_of_ne (h.others_ne hP hd hz (under_mem_marks hd.1 ha))
          (h.others_ne hP hd hz hm') β
    rw [evalTerms_fourTTerms, key _ (over_mem_marks hd.1 hb), key _ (over_mem_marks hd.1 hb),
      key _ (under_mem_marks hd.1 hb), key _ (under_mem_marks hd.1 hb)]
    exact (evalTerms_fourTTerms (K := K) (cls K) (core d) (a + o) (b + o)).symm.trans
      ((respects_cls K).fourT (core d) (a + o) (b + o) trivial (h.chord d hP hd) (by omega)
        (by omega) (by omega))
  vi d v m hP hd hv hm := by
    have hle := h.length_vertices d hP hd
    have e : core (d.bindMarks (rmF m)) = (core d).bindMarks (rmF (Mark.map (· + o) m)) := by
      have inj : Function.Injective (Mark.map (· + o)) :=
        Mark.map_injective (add_left_injective o)
      refine h.bind d hP hd _ _ (fun z _ => ?_) fun z hz => ?_
      · unfold rmF
        simp only [inj.eq_iff]
        split_ifs <;> rfl
      · exact rmF_of_ne (h.others_ne hP hd hz hm)
    refine Eq.trans ?_ ((respects_cls K).vi (core d) (v + p) (Mark.map (· + o) m) trivial
      (h.chord d hP hd) (by omega) (h.mem_marks d hP hd m hm))
    rw [evalTerms_viTerms, evalTerms_viTerms]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h.insert d hP hd m hm v l hv, e, h.isOut d hP hd v l hv]

end WFoamB.ChordRel
