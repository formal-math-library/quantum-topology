/-
Contents and weights of Young diagrams in type A.
-/
import Canon.Lemmas.Hecke.Seminormal.TorusBundle
import Canon.Lemmas.QuantumInvariant.TorusKnot.TypeAValues
import Canon.Lemmas.RootSystem.TypeASchur

/-!
# Young diagrams in the Rosso–Jones formula of type A

Twice the content sum of a Young diagram with at most `N` rows, row by row, and the dominance of
the weight of type A given by its rows.

## Main results

* `YoungDiagram.two_mul_contentSum`: twice the content sum row by row.
* `QuantumInvariant.isDominant_typeAWeight_rowLen`: the weight of a diagram is dominant.
-/

namespace YoungDiagram

/-- Twice the sum of the contents is `∑ i, μ_i (μ_i - 1 - 2 i)`. -/
theorem two_mul_contentSum (μ : YoungDiagram) {N : ℕ} (hN : μ.colLen 0 ≤ N) :
    2 * HeckeAlgebraB.ContentRep.contentSum μ =
      ∑ i : Fin N, (μ.rowLen i : ℤ) * ((μ.rowLen i : ℤ) - 1 - 2 * (i : ℕ)) := by
  have h : ∀ x : ℕ × ℕ, x ∈ μ.cells ↔
      x.1 ∈ Finset.range N ∧ x.2 ∈ Finset.range (μ.rowLen x.1) := by
    intro x
    rw [mem_cells, Finset.mem_range, Finset.mem_range, ← mem_iff_lt_rowLen]
    refine ⟨fun hx => ⟨?_, hx⟩, fun hx => hx.2⟩
    have h1 : (x.1, 0) ∈ μ := μ.up_left_mem le_rfl (Nat.zero_le _) hx
    rw [mem_iff_lt_colLen] at h1
    omega
  rw [HeckeAlgebraB.ContentRep.contentSum, Finset.mul_sum,
    Finset.sum_finset_product _ _ (fun i => Finset.range (μ.rowLen i)) h,
    ← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range (μ.rowLen i), 2 * ((j : ℤ) - i))]
  exact Finset.sum_congr rfl fun i _ => QuantumGroup.sum_two_mul_content i _

end YoungDiagram

namespace QuantumInvariant

open QuantumGroup JacobiTrudi Finset SymmetricFunction CartanDatum

/-- The weight of a diagram is dominant. -/
theorem isDominant_typeAWeight_rowLen {r : ℕ} (μ : YoungDiagram) :
    (typeA r).IsDominant (typeAWeight r fun i => (μ.rowLen i : ℤ)) := fun i => by
  have h := μ.rowLen_anti i.val (i.val + 1) (Nat.le_succ _)
  simp only [typeAWeight_apply, Fin.val_castSucc, Fin.val_succ]
  omega

end QuantumInvariant
