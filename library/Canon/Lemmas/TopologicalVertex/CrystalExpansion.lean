/-
The topological vertex in the crystal variable as a series.
-/
import Canon.Lemmas.TopologicalVertex.Expansion
import Canon.SymmetricFunction.TopologicalVertex.Crystal
import Mathlib.RingTheory.LaurentSeries

/-!
# The crystal vertex as a series

In powers of `q^(1/2)` the vertex in the crystal variable is the sum of products of skew Schur
functions at `q^(-ν-ρ)`.

## Main results

* `TopologicalVertex.coe_crystalVertex`
-/

open scoped RatFunc

namespace TopologicalVertex

/-- **The crystal vertex is the sum of its formula for `|q| < 1`**: its Laurent series in
`t = q^(1/2)` is `q^(-(κ_λ+κ_ν)/2) s_(ν')(q^(-ρ)) ∑ s_(λ'/η)(q^(-ν-ρ)) s_(μ/η)(q^(-ν'-ρ))`. -/
theorem coe_crystalVertex (lam μ ν : YoungDiagram) :
    (crystalVertex lam μ ν : LaurentSeries ℚ) = vertexSeries lam μ ν := by
  have key : (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).comp invertVariable = expansion := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial ℚ))
      (Polynomial.ringHom_ext (fun r => by simp) ?_)
    simp [invertVariable, expansion_X]
  rw [← expansion_vertex, ← key]
  rfl

end TopologicalVertex
