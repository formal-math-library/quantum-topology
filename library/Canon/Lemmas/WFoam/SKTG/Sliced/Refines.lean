import Canon.Lemmas.WFoam.SKTG.Isotopy.Moves
import Canon.Lemmas.WFoam.SKTG.Sliced.Links

/-!
# Pieces with further marks

The pieces of a Gauss diagram are cut further when marks are put on them, and the finer pieces are
those of a Gauss diagram with these marks.

## Main definitions

* `WFoamB.SKTG.Sliced.Refines`: some pieces are cut at further marks.

## Main results

* `WFoamB.SKTG.Sliced.Refines.exists_diagram`.
-/

namespace WFoamB.SKTG.Sliced

open WFoamB.Diagram

/-- The pieces in the last list arise from those in the list before when marks with the given names
are put on them. -/
inductive Refines : List ℕ → List (Port × Port) → List (Port × Port) → Prop
  | perm {L Λ : List (Port × Port)} (h : L.Perm Λ) : Refines [] L Λ
  | cut {ms : List ℕ} {L Λ R : List (Port × Port)} {p q : Port} {j : ℕ}
    (h : Refines ms L ((p, q) :: R))
    (hΛ : ((p, .inl (.over j, false)) :: (.inl (.over j, true), q) :: R).Perm Λ) :
    Refines (j :: ms) L Λ

namespace Refines

variable {ms ms' : List ℕ} {L L' Λ Λ' R : List (Port × Port)}

theorem mem_marks_of_mem_links {D : Diagram Bool} {l : Port × Port} (hl : l ∈ links D) {x : Mark}
    {b : Bool} (h : .inl (x, b) = l.1 ∨ .inl (x, b) = l.2) : x ∈ D.marks := by
  have := (links_places_perm D).subset (List.mem_flatMap.2 ⟨l, hl, by simpa using h⟩)
  simp at this
  obtain ⟨a, ha, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := this <;> exact ha

theorem perm_right (h : Refines ms L Λ) (hΛ : Λ.Perm Λ') : Refines ms L Λ' := by
  cases h with
  | perm h => exact .perm (h.trans hΛ)
  | cut h h' => exact .cut h (h'.trans hΛ)

theorem trans (h : Refines ms L Λ) (h' : Refines ms' Λ Λ') : Refines (ms' ++ ms) L Λ' := by
  induction h' with
  | perm h' => exact h.perm_right h'
  | cut _ h' ih => exact .cut (ih h) h'

theorem perm_left (hL : L.Perm L') (h : Refines ms L' Λ) : Refines ms L Λ := by
  simpa using (Refines.perm hL).trans h

theorem append (h : Refines ms L Λ) (R : List (Port × Port)) : Refines ms (L ++ R) (Λ ++ R) := by
  induction h with
  | perm h => exact .perm (h.append_right R)
  | cut _ h' ih => exact .cut ih (h'.append_right R)

/-- **The finer pieces are those of a diagram with further marks.** -/
theorem exists_diagram {D : Diagram Bool} (h : Refines ms L Λ) (hL : (links D).Perm L)
    (hn : ms.Nodup) (hD : ∀ j ∈ ms, j ∉ names D) :
    ∃ D', without ms D' = D ∧ (links D').Perm Λ ∧
      (∀ x ∈ D'.marks, x ∈ D.marks ∨ ∃ j ∈ ms, x = .over j) ∧
        ∀ w ∈ D'.loops, w = [] ∨ ∃ x ∈ w, x ∈ D.marks := by
  induction h with
  | perm h =>
    refine ⟨D, ?_, hL.trans h, fun x hx => Or.inl hx, fun w hw => ?_⟩
    · rw [without, ← mapWords_eq_reword]
      exact mapWords_eq_self fun w _ => List.filter_eq_self.2 fun x _ => by simp
    · rcases w with - | ⟨x, t⟩
      exacts [.inl rfl, .inr ⟨x, List.mem_cons_self, mem_marks_of_mem_words
        (List.mem_append_right _ hw) List.mem_cons_self⟩]
  | @cut ms L Λ R p q j _ h' ih =>
    rw [List.nodup_cons] at hn
    rw [List.forall_mem_cons] at hD
    obtain ⟨D', rfl, h₁, h₂, hl⟩ := ih hL hn.2 hD.2
    have h₃ : ∀ x ∈ D'.marks, x.chord ≠ some j := fun x hx e => by
      rcases h₂ x hx with h | ⟨k, hk, rfl⟩
      · exact hD.1 (mem_names h e)
      · exact hn.1 (Option.some.inj e ▸ hk)
    obtain ⟨D'', rfl, h₄⟩ := exists_insert h₁ (x := .over j) fun h => h₃ _ h rfl
    have h₅ : ∀ x ∈ D''.marks, x = .over j ∨ x ∈ (D''.mapWords (List.filter (· ≠ .over j))).marks :=
      fun x hx => by
        by_cases hxj : x = .over j
        · exact Or.inl hxj
        · refine Or.inr ?_
          refine (marks_filterWords (fun x => decide (x ≠ .over j)) D'').symm ▸ ?_
          exact List.mem_filter.2 ⟨hx, decide_eq_true hxj⟩
    refine ⟨D'', ?_, h₄.trans h', fun x hx => ?_, fun w hw => ?_⟩
    · rw [without, without, mapWords_eq_reword, reword_reword, chords_reword]
      refine reword_congr (fun w hw => ?_) _
      rw [List.filter_filter]
      refine List.filter_congr fun x hx => ?_
      rcases h₅ x (mem_marks_of_mem_words hw hx) with rfl | h
      · simp [Mark.chord]
      · have h₆ := h₃ x h
        have h₇ : x ≠ .over j := fun e => h₆ (e ▸ rfl)
        simp [h₆, h₇]
    · rcases h₅ x hx with rfl | h
      · exact Or.inr ⟨j, List.mem_cons_self, rfl⟩
      · exact (h₂ x h).imp_right fun ⟨k, hk, e⟩ => ⟨k, List.mem_cons_of_mem _ hk, e⟩
    · rcases hl _ (List.mem_map_of_mem hw) with h | ⟨x, hx, h⟩
      · rcases w with - | ⟨x, t⟩
        · exact .inl rfl
        have h₆ : ∀ y ∈ x :: t, y = .over j := by simpa using h
        have h₇ : (.inl (.over j, true), .inl (.over j, false)) ∈ links D'' := by
          refine List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hw, ?_⟩)
          rw [h₆ x List.mem_cons_self]
          rcases t with - | ⟨y, t⟩
          · exact List.mem_cons_self
          · rw [h₆ y (by simp)]
            exact List.mem_cons_self
        have h₈ : ∀ l ∈ (p, q) :: R, ∀ b, .inl (.over j, b) ≠ l.1 ∧ .inl (.over j, b) ≠ l.2 :=
          fun l hl b => by
            have h₉ : .over j ∉ (D''.mapWords (List.filter (· ≠ .over j))).marks :=
              fun h => h₃ _ h rfl
            exact ⟨fun e => h₉ (mem_marks_of_mem_links (h₁.symm.subset hl) (.inl e)),
              fun e => h₉ (mem_marks_of_mem_links (h₁.symm.subset hl) (.inr e))⟩
        rcases List.mem_cons.1 (h₄.subset h₇) with e | e
        · exact absurd (congrArg Prod.fst e) (h₈ _ List.mem_cons_self true).1
        rcases List.mem_cons.1 e with e | e
        · exact absurd (congrArg Prod.snd e) (h₈ _ List.mem_cons_self false).2
        · exact absurd rfl (h₈ _ (List.mem_cons_of_mem _ e) true).1
      · exact .inr ⟨x, List.mem_of_mem_filter hx, h⟩

end Refines

end WFoamB.SKTG.Sliced
