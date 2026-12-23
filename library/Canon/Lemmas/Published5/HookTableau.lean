/-
The two standard tableaux of the hook with three cells.
-/
import Canon.Combinatorics.Young.Diagram

/-!
# The standard tableaux of the hook with three cells

The smallest Young diagram with more than one standard tableau, for the examples of the seminormal
representations and the matrix units of the Hecke algebra.
-/

namespace Published5

namespace Hook

/-- The hook with three cells. -/
def diagram : YoungDiagram := YoungDiagram.ofRowLens [2, 1] (by decide)

/-- The cells of the hook. -/
theorem mem_diagram {c : ℕ × ℕ} : c ∈ diagram ↔ c = (0, 0) ∨ c = (0, 1) ∨ c = (1, 0) := by
  rcases c with ⟨_ | _ | i, _ | _ | j⟩ <;> simp [diagram, YoungDiagram.mem_ofRowLens]

/-- The hook has three cells. -/
theorem card_diagram : diagram.card = 3 := by decide

/-- The filling of the hook by `1` in the corner, `a` to the right of it and `b` below it. -/
def entry (a b : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, 1 => a
  | 1, 0 => b
  | _, _ => 0

/-- The standard tableau of the hook with `a` to the right of the corner and `b` below it. -/
def tableau (a b : ℕ) (h : a = 2 ∧ b = 3 ∨ a = 3 ∧ b = 2) : StandardYoungTableau diagram where
  entry := entry a b
  row_weak' {i j1 j2} hj hc := by
    rw [mem_diagram] at hc
    simp only [Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hc
    · omega
    · obtain rfl : j1 = 0 := by omega
      simp only [entry]
      omega
    · omega
  col_strict' {i1 i2 j} hi hc := by
    rw [mem_diagram] at hc
    simp only [Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hc
    · omega
    · omega
    · obtain rfl : i1 = 0 := by omega
      simp only [entry]
      omega
  zeros' {i j} hc := by
    rw [mem_diagram] at hc
    match i, j with
    | 0, 0 => simp at hc
    | 0, 1 => simp at hc
    | 1, 0 => simp at hc
    | 0, j + 2 => rfl
    | 1, j + 1 => rfl
    | i + 2, j => rfl
  bijOn' := by
    have hc : (diagram : Set (ℕ × ℕ)) = {(0, 0), (0, 1), (1, 0)} := by
      ext c
      exact mem_diagram
    rw [show diagram.cells.card = 3 from card_diagram, hc]
    refine ⟨?_, ?_, ?_⟩
    · rintro c (rfl | rfl | rfl) <;> simp only [entry, Set.mem_Icc] <;> omega
    · rintro c (rfl | rfl | rfl) d (rfl | rfl | rfl) hcd <;> simp only [entry] at hcd <;>
        first | rfl | omega
    · rintro x ⟨h1, h2⟩
      have : x = 1 ∨ x = a ∨ x = b := by omega
      rcases this with rfl | rfl | rfl
      · exact ⟨(0, 0), by simp, rfl⟩
      · exact ⟨(0, 1), by simp, rfl⟩
      · exact ⟨(1, 0), by simp, rfl⟩

/-- The tableau of the hook with rows `1 2` and `3`. -/
def rowFirst : StandardYoungTableau diagram := tableau 2 3 (Or.inl ⟨rfl, rfl⟩)

/-- The tableau of the hook with rows `1 3` and `2`. -/
def columnFirst : StandardYoungTableau diagram := tableau 3 2 (Or.inr ⟨rfl, rfl⟩)

/-- The two tableaux of the hook are different. -/
theorem columnFirst_ne_rowFirst : columnFirst ≠ rowFirst := fun h => by
  have h' : columnFirst.entry 0 1 = rowFirst.entry 0 1 := by rw [h]
  exact absurd h' (by decide)

/-- Exchanging the numbers `2` and `3` turns one tableau of the hook into the other. -/
theorem swap_rowFirst :
    (fun r c => Equiv.swap 2 3 (rowFirst.entry r c)) = columnFirst.entry := by
  funext r c
  match r, c with
  | 0, 0 => rfl
  | 0, 1 => rfl
  | 1, 0 => rfl
  | 0, c + 2 => rfl
  | 1, c + 1 => rfl
  | r + 2, c => rfl

end Hook

end Published5
