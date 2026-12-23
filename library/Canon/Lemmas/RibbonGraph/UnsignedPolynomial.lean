/-
The signed Bollobás–Riordan polynomial of a ribbon graph without negative edges.
-/
import Canon.Combinatorics.RibbonGraph.SignedBollobasRiordan
import Canon.Lemmas.RibbonGraph.BoundaryBound
import Mathlib.Data.Fin.VecNotation

/-!
# The signed Bollobás–Riordan polynomial without negative edges

If no edge is negative, the signed polynomial is the Bollobás–Riordan polynomial itself, with
`x + 1` for the first variable and `z ^ 2` for the third.

## Main result

* `Combinatorics.RibbonGraph.signedBollobasRiordan_empty`
-/

namespace Combinatorics.RibbonGraph

open AddMonoidAlgebra

variable {V H : Type*} [Finite V] [Finite H] (G : RibbonGraph V H)

/-- Without negative edges the signed Bollobás–Riordan polynomial is the polynomial of the ribbon
graph at `x + 1`, `y`, `z ^ 2`; here `x`, `y`, `z` have the exponents `((2, 0), 0)`, `((0, 2), 0)`,
`((0, 0), 1)`. -/
theorem signedBollobasRiordan_empty : G.signedBollobasRiordan ∅ = MvPolynomial.aeval
    (![single ((2, 0), 0) 1 + 1, single ((0, 2), 0) 1, single ((0, 0), 1) 1 ^ 2] :
      Fin 3 → AddMonoidAlgebra ℤ ((ℤ × ℤ) × ℕ)) G.bollobasRiordan := by
  classical
  have := Fintype.ofFinite G.Edge
  unfold signedBollobasRiordan bollobasRiordan
  rw [map_sum]
  refine Finset.sum_congr rfl fun F _ => ?_
  simp only [map_mul, map_pow, map_sub, map_one, MvPolynomial.aeval_X, Matrix.cons_val,
    add_sub_cancel_right, single_pow, single_mul_single, one_pow, mul_one]
  obtain ⟨g, hg⟩ := G.even_exponent F
  have hV : G.underlyingGraph.vertexSet.Finite := Set.toFinite _
  have hr := G.underlyingGraph.rank_le_rank_of_subset hV (Set.subset_univ (↑F : Set G.Edge))
  congr 1
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp
    omega
  · simp
    omega
  · simp
    omega

end Combinatorics.RibbonGraph
