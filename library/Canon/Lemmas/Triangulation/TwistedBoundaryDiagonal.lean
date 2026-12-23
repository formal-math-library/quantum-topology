/-
The twisted boundary matrices of a diagonal representation.
-/
import Canon.Triangulation.TwistedBoundary

/-!
# Twisted boundary matrices of a diagonal representation

For a representation whose matrices are all diagonal, with the characters `χ₁, …, χ_k` on the
diagonal, the twisted boundary matrix is the block sum of the twisted boundary matrices of the
characters.
-/

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X) {x₀ : X}

/-- The twisted boundary matrix of a diagonal representation: the entry between the basis
vectors `p ⊗ eᵢ` and `q ⊗ eⱼ` vanishes for `i ≠ j`, and for `i = j` it is the entry between
`p` and `q` of the twisted boundary matrix of the `i`-th diagonal character. -/
theorem twistedBoundary_apply_of_diagonal {F : Type*} [Field F] {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (χ : Fin k → FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin 1) F)
    (hρ : ∀ g, (ρ g : Matrix (Fin k) (Fin k) F) =
      Matrix.diagonal fun i => (χ i g : Matrix (Fin 1) (Fin 1) F) 0 0)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (n : ℕ) (p : T.Simplex n × Fin k)
    (q : T.Simplex (n + 1) × Fin k) :
    T.twistedBoundary ρ γ n p q =
      if p.2 = q.2 then T.twistedBoundary (χ p.2) γ n (p.1, 0) (q.1, 0) else 0 := by
  unfold twistedBoundary
  split_ifs with h
  · refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs
    · rw [hρ, h, Matrix.diagonal_apply_eq]
    · rfl
  · refine Finset.sum_eq_zero fun v _ => ?_
    split_ifs
    · rw [hρ, Matrix.diagonal_apply_ne _ h, mul_zero]
    · rfl

end TriangulationB
