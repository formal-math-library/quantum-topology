/-
Readings of planar diagrams by words that come from one another.
-/
import Canon.Lemmas.WKnot.Planar.Rows

/-!
# Readings of a diagram by two words

If a word comes from another one by other names of the arrows or without some of its letters, a part
of a planar diagram that is read by the one is read by the other.
-/

namespace WKnot.PlanarSlice

variable {ι κ : Type*} {g : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} {g' : List ((κ × ℤˣ) ⊕ (κ × ℤˣ))}
  {w : List PlanarSlice} {R S : List (ℕ × Bool)} {cs : List (ι × ℤˣ)} {φ : ℕ → ℕ}
  {f : ι × ℤˣ → κ × ℤˣ}

/-- **Readings by another word.**  The number of letters passed before is changed by `φ` and the
arrows by `f`, where the letters of the arrows that are met correspond. -/
theorem Reads.map (hf : ∀ a ∈ cs, (f a).2 = a.2)
    (h : ∀ a ∈ cs, ∀ s l, g[s]? = some l → arrowOf l = a →
      φ (s + 1) = φ s + 1 ∧ g'[φ s]? = some (Sum.map f f l)) (hr : Reads g w R S cs) :
    Reads g' w (R.map (Prod.map φ id)) (S.map (Prod.map φ id)) (cs.map f) := by
  induction w generalizing R cs with
  | nil =>
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨rfl, rfl⟩
  | cons s w ih =>
    cases s with
    | min p =>
      obtain ⟨A, B, t, up, hA, rfl, hr⟩ := hr
      exact ⟨A.map (Prod.map φ id), B.map (Prod.map φ id), φ t, up, by simpa using hA, by simp,
        by simpa using ih hf h hr⟩
    | max p =>
      obtain ⟨A, B, t, up, hA, rfl, hr⟩ := hr
      exact ⟨A.map (Prod.map φ id), B.map (Prod.map φ id), φ t, up, by simpa using hA, by simp,
        by simpa using ih hf h hr⟩
    | cross p x =>
      cases x with
      | none =>
        obtain ⟨A, B, x, y, hA, rfl, hr⟩ := hr
        exact ⟨A.map (Prod.map φ id), B.map (Prod.map φ id), Prod.map φ id x, Prod.map φ id y,
          by simpa using hA, by simp, by simpa using ih hf h hr⟩
      | some b =>
        obtain ⟨A, B, s, t, up, up', a, cs, hA, rfl, rfl, hs, ht, ha, hr⟩ := hr
        have h1 := h a (by simp) s _ hs (by cases b <;> rfl)
        have h2 := h a (by simp) t _ ht (by cases b <;> rfl)
        have e1 : ∀ {s : ℕ}, φ (s + 1) = φ s + 1 → ∀ u, Prod.map φ id (below s u) = below (φ s) u :=
          fun h u => by cases u <;> simp [below, h]
        have e2 : ∀ {s : ℕ}, φ (s + 1) = φ s + 1 → ∀ u, Prod.map φ id (above s u) = above (φ s) u :=
          fun h u => by cases u <;> simp [above, h]
        refine ⟨A.map (Prod.map φ id), B.map (Prod.map φ id), φ s, φ t, up, up', f a, cs.map f,
          by simpa using hA, by simp [e1 h1.1, e1 h2.1], by simp, ?_, ?_, ?_, ?_⟩
        · rw [h1.2]; cases b <;> rfl
        · rw [h2.2]; cases b <;> rfl
        · rw [hf a (by simp), ha]
        · simpa [e2 h1.1, e2 h2.1] using
            ih (fun a ha => hf a (by simp [ha])) (fun a ha => h a (by simp [ha])) hr

/-- A reading does not depend on the names of the arrows. -/
theorem Reads.rename (hf : ∀ a ∈ cs, (f a).2 = a.2) (hr : Reads g w R S cs) :
    Reads (g.map (Sum.map f f)) w R S (cs.map f) := by
  have h := hr.map (g' := g.map (Sum.map f f)) (φ := id) hf fun a _ s l hs _ => ⟨rfl, by simp [hs]⟩
  simpa using h

end WKnot.PlanarSlice
