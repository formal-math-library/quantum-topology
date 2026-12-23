/-
Taking the rotated complement is an involution of the diagrams with fewer than `N` rows.
-/
import Canon.Homfly.SUNSkein
import Canon.Lemmas.VerlindeSL.RotatedComplementDual

/-!
# The duality of diagrams is an involution

For a diagram `μ` with fewer than `N` rows and at most `K` columns, `μ†` is again one, with the
same first row unless `μ` is empty, and `μ†† = μ`.

## Main results

* `YoungDiagram.rotatedComplement_rotatedComplement`: the involution.
* `YoungDiagram.sunDual_admissible`: the same for `μ†`, with the bounds.
-/

namespace YoungDiagram

/-- The rotated complement of the rotated complement is the diagram. -/
theorem rotatedComplement_rotatedComplement {N : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 < N) :
    (μ.rotatedComplement N).rotatedComplement N = μ := by
  have hlast : μ.rowLen (N - 1) = 0 := by
    by_contra h
    have h1 : (N - 1, 0) ∈ μ := mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h)
    have := mem_iff_lt_colLen.1 h1
    omega
  have hrow : ∀ i, ((μ.rotatedComplement N).rotatedComplement N).rowLen i = μ.rowLen i := by
    intro i
    rw [rowLen_rotatedComplement, rowLen_rotatedComplement, rowLen_rotatedComplement,
      if_pos (show 0 < N by omega), Nat.sub_zero, hlast, Nat.sub_zero]
    by_cases hi : i < N
    · rw [if_pos hi, if_pos (show N - 1 - i < N by omega), show N - 1 - (N - 1 - i) = i by omega]
      have := μ.rowLen_anti 0 i (Nat.zero_le i)
      omega
    · rw [if_neg hi]
      have := μ.rowLen_anti (N - 1) i (by omega)
      omega
  ext ⟨i, j⟩
  simp only [mem_cells, mem_iff_lt_rowLen, hrow]

/-- For a diagram with fewer than `N` rows and at most `K` columns the dual diagram `μ†` is one
again, and its dual is `μ`. -/
theorem sunDual_admissible {N K : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 < N)
    (hK : μ.rowLen 0 ≤ K) :
    (sunDual N μ).colLen 0 < N ∧ (sunDual N μ).rowLen 0 ≤ K ∧
      sunDual N (sunDual N μ) = μ :=
  ⟨(rotatedComplement_mem hμ).1, (rotatedComplement_mem hμ).2.trans hK,
    rotatedComplement_rotatedComplement hμ⟩

end YoungDiagram
