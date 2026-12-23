/-
The configurations of spanning arcs at a good multiplicity.
-/
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Assembly

/-!
# The sporadic triples

A level on which all arcs of the band of the core of a good multiplicity `β i` span needs
another multiplicity `β j` to be `2` while `β i ≤ 4`, or to be `3` while `β i = 3`, so only five
triples have such levels.  In each of them the third multiplicity is at most the number of arcs
between two returns, `β i * m`.

## Main results

* `Manifold3.SeifertIsotopy.IsGoodIndex.sporadic`
* `Manifold3.SeifertIsotopy.IsGoodIndex.le_mul_of_configuration`
-/

namespace Manifold3.SeifertIsotopy

variable {β : Fin 3 → ℤ} {i j k : Fin 3}

/-- The three configurations at a good multiplicity occur only in the triples `(2, 3, 4)`,
`(2, 4, 4)`, `(2, 3, 3)`, `(2, 3, 5)` and `(3, 3, 3)`. -/
theorem IsGoodIndex.sporadic (h : IsGoodIndex β i) (h0 : 2 ≤ β 0) (h3 : ∀ l, l ≠ 0 → 3 ≤ β l)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hc : β i = 4 ∧ β j = 2 ∨ β i = 3 ∧ (β j = 2 ∨ β j = 3)) :
    β i = 4 ∧ β j = 2 ∧ (β k = 3 ∨ β k = 4) ∨ β i = 3 ∧ β j = 2 ∧ (β k = 3 ∨ β k = 5) ∨
      β i = 3 ∧ β j = 3 ∧ (β k = 2 ∨ β k = 3) := by
  have h1 := h3 1 (by decide)
  have h2 := h3 2 (by decide)
  unfold IsGoodIndex at h
  split_ifs at h with h'
  · fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | contradiction |
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at *; omega)
  · have hm := h k
    have := h j
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | contradiction |
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at *; omega)

/-- In each configuration, with `m` pairs of extrema, the third multiplicity is at most
`β i * m`. -/
theorem IsGoodIndex.le_mul_of_configuration (h : IsGoodIndex β i) (h0 : 2 ≤ β 0)
    (h3 : ∀ l, l ≠ 0 → 3 ≤ β l) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {m : ℕ}
    (hc : β i = 4 ∧ β j = 2 ∧ m = 1 ∨ β i = 3 ∧ β j = 2 ∧ m = 2 ∨ β i = 3 ∧ β j = 3 ∧ m = 1) :
    β k ≤ β i * m := by
  have := h.sporadic h0 h3 hij hik hjk (by omega)
  rcases hc with ⟨hi, hj, rfl⟩ | ⟨hi, hj, rfl⟩ | ⟨hi, hj, rfl⟩ <;> simp [hi] <;> omega

end Manifold3.SeifertIsotopy
