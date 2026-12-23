/-
The Macdonald functions of the diagrams of one column.
-/
import Canon.Lemmas.SymmetricFunction.TwoBoxes
import Canon.SymmetricFunction.Macdonald

/-!
# The Macdonald function of a column

A column lies above no other diagram of its size in the dominance order, so its Macdonald function
is its Schur function, the elementary symmetric function.
-/

noncomputable section

namespace SymmetricFunction

open MvPolynomial YoungDiagram

/-- A diagram of one column is determined by its size. -/
theorem mem_iff_of_rowLen_le_one {μ : YoungDiagram} (hμ : μ.rowLen 0 ≤ 1) (c : ℕ × ℕ) :
    c ∈ μ ↔ c.1 < μ.cells.card ∧ c.2 = 0 := by
  have h0 : ∀ d ∈ μ, d.2 = 0 := fun d hd => by
    have h1 : d.2 < μ.rowLen d.1 := mem_iff_lt_rowLen.1 hd
    have h2 := μ.rowLen_anti 0 d.1 (Nat.zero_le d.1)
    omega
  have hcol : μ.col 0 = μ.cells := Finset.filter_eq_self.2 h0
  rw [← hcol, ← colLen_eq_card]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h2 := h0 c h
    exact ⟨mem_iff_lt_colLen.1 (h2 ▸ h), h2⟩
  · obtain ⟨i, j⟩ := c
    obtain ⟨h1, rfl⟩ := h
    exact mem_iff_lt_colLen.2 h1

/-- A diagram of one column lies above no other in the dominance order. -/
theorem DominanceLE.eq_of_rowLen_le_one {μ ν : YoungDiagram} (h : DominanceLE ν μ)
    (hμ : μ.rowLen 0 ≤ 1) : ν = μ := by
  have hν : ν.rowLen 0 ≤ 1 := by simpa using (h.2 1).trans (by simpa using hμ)
  ext c
  rw [mem_cells, mem_cells, mem_iff_of_rowLen_le_one hν, mem_iff_of_rowLen_le_one hμ, h.1]

variable {K : Type*} [Field K] [CharZero K]

/-- The Macdonald function of a diagram of one column is its Schur function. -/
theorem isMacdonaldFunction_schur_of_rowLen_le_one (q : K) {t : K}
    (ht : ∀ k : ℕ, t ^ (k + 1) ≠ 1) {μ : YoungDiagram} (hμ : μ.rowLen 0 ≤ 1) :
    IsMacdonaldFunction q t μ (schur K μ) := by
  refine ⟨‹_›, ht, Finsupp.single μ 1, ⟨by simp, fun ν hν => ?_, fun ν hν hne =>
    absurd (hν.eq_of_rowLen_le_one hμ) hne⟩, by simp, fun c hc => Finsupp.ext fun ν => ?_⟩
  · obtain rfl : ν = μ := by simpa using Finsupp.support_single_subset hν
    exact ⟨rfl, fun _ => le_rfl⟩
  · rcases eq_or_ne ν μ with rfl | hne
    · simp [hc.1]
    · rw [Finsupp.single_eq_of_ne hne]
      exact Finsupp.notMem_support_iff.1 fun hm => hne ((hc.2.1 ν hm).eq_of_rowLen_le_one hμ)

/-- The Macdonald function of a column of two boxes is `e₂ = h₁² - h₂`. -/
theorem isMacdonaldFunction_two_boxes (q : K) {t : K} (ht : ∀ k : ℕ, t ^ (k + 1) ≠ 1) :
    IsMacdonaldFunction q t (ofRowLens [1, 1] (by decide)) (X 0 * X 0 - X 1) := by
  rw [← TwoBoxes.schur_column K]
  exact isMacdonaldFunction_schur_of_rowLen_le_one q ht TwoBoxes.column_values.2.1.le

end SymmetricFunction

end
