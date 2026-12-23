import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.IteratedCone

/-!
# The vertices of a cube of letters on a family of objects

## Main results

* `StatementNotions.WebsterWilliamson.Edge.exists_vertex_obj_iso`: let a letter map the members of a
  family of objects to members of the family. Then so do the vertices of the cube of a list of
  letters.
-/

universe v u

open CategoryTheory

noncomputable section

namespace StatementNotions.WebsterWilliamson.Edge

variable {D : Type u} [Category.{v} D] {κ : Type*} [DecidableEq κ] {E : Finset κ → D}
  {l : κ → Letter D} {ε : κ → Bool}

/-- The number of the letters of a vertex. -/
theorem card_eq_card_tail_add {m : ℕ} (T : Finset (Fin (m + 1))) :
    T.card = (tail.obj T).card + if head.obj T then 1 else 0 := by
  have h : (tail.obj T).map (Fin.succEmb m) = T.erase 0 := by
    ext b
    cases b using Fin.cases <;> simp [tail, Monotone.functor, Fin.succ_ne_zero]
  rw [← Finset.card_map (Fin.succEmb m), h]
  by_cases h0 : 0 ∈ T
  · rw [if_pos (show head.obj T = true from decide_eq_true h0), Finset.card_erase_add_one h0]
  · rw [if_neg (by simp [head, Monotone.functor, h0]), Finset.erase_eq_of_notMem h0, add_zero]

/-- The vertices of a cube on a family of objects. A letter adds its index to the set, on one side
of its edge. -/
theorem exists_vertex_obj_iso (hl : ∀ a, 1 + (l a).shift = if ε a then 1 else 0)
    (h : ∀ a S, a ∉ S → Nonempty ((bif ε a then (l a).source else (l a).target).obj (E S) ≅
      E (insert a S)))
    (h' : ∀ a S, a ∉ S → Nonempty ((bif ε a then (l a).target else (l a).source).obj (E S) ≅ E S))
    (L : List κ) (hL : L.Nodup) (S : Finset κ) (hS : ∀ a ∈ L, a ∉ S)
    (T : Finset (Fin (L.map l).length)) :
    ∃ S', (S'.card : ℤ) - 2 * (S'.filter fun a ↦ ε a).card +
      ((L.map l).length + ((L.map l).map Letter.shift).sum) =
        S.card - 2 * (S.filter fun a ↦ ε a).card + T.card ∧
      Nonempty (((vertex (L.map l)).obj T).obj (E S) ≅ E S') := by
  induction L generalizing S with
  | nil =>
    refine ⟨S, ?_, ⟨Iso.refl _⟩⟩
    rw [Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty (α := Fin 0) T)]
    simp
  | cons a L ih =>
    have ha : a ∉ S := hS a List.mem_cons_self
    have hT := card_eq_card_tail_add (m := (L.map l).length) T
    obtain ⟨S₁, h₁, h₂, ⟨e⟩⟩ : ∃ S₁, (∀ c ∈ L, c ∉ S₁) ∧
        (S₁.card : ℤ) - 2 * (S₁.filter fun a ↦ ε a).card = S.card -
          2 * (S.filter fun a ↦ ε a).card + (if head.obj T then 1 else 0) - (if ε a then 1 else 0) ∧
        Nonempty (((l a).side.obj (head.obj T)).obj (E S) ≅ E S₁) := by
      have hL' : ∀ c ∈ L, c ∉ insert a S := fun c hc ↦ by
        rw [Finset.mem_insert, not_or]
        exact ⟨fun h ↦ (List.nodup_cons.1 hL).1 (h ▸ hc), hS c (List.mem_cons_of_mem _ hc)⟩
      have h₁ := h a S ha
      have h₂ := h' a S ha
      rcases hε : ε a <;> rcases hh : head.obj T <;> rw [hε] at h₁ h₂
      · exact ⟨S, fun c hc ↦ hS c (List.mem_cons_of_mem _ hc), by simp, h₂⟩
      · exact ⟨insert a S, hL', by simp [Finset.filter_insert, hε, ha]; ring, h₁⟩
      · exact ⟨insert a S, hL', by simp [Finset.filter_insert, hε, ha]; ring, h₁⟩
      · exact ⟨S, fun c hc ↦ hS c (List.mem_cons_of_mem _ hc), by simp, h₂⟩
    obtain ⟨S', h₃, ⟨e'⟩⟩ := ih (List.nodup_cons.1 hL).2 S₁ h₁ (tail.obj T)
    refine ⟨S', ?_, ⟨((vertex (L.map l)).obj (tail.obj T)).mapIso e ≪≫ e'⟩⟩
    have h₄ : (((a :: L).map l).length + (((a :: L).map l).map Letter.shift).sum : ℤ) =
        1 + (l a).shift + ((L.map l).length + ((L.map l).map Letter.shift).sum) := by
      simp
      ring
    rw [← hl a] at h₂
    rw [h₄, hT]
    push_cast
    lia

end StatementNotions.WebsterWilliamson.Edge
