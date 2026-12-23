import Canon.Models.FurtherNotions.MatrixFactorization.Cohomology
import Mathlib.Algebra.Field.Rat

/-!
# The factorizations of a vertex and of the theta graph for `n = 4`

Two edges with the label `1` leave a vertex of a MOY graph, and one edge with the label `2` enters
it. Let `x₁`, `x₂` be the variables of the thin edges and `s₁`, `s₂` the elementary symmetric
polynomials in the two variables of the thick edge. The potential of the vertex for `n = 4` is
`g₁ (x₁ + x₂ - s₁) + g₂ (x₁ x₂ - s₂)`, with polynomials `g₁` and `g₂` that are given here, and its
factorization is a Koszul factorization.

The theta graph has this vertex and another one, at which all edges are turned round.
-/

open MvPolynomial FreeFactorization

namespace KhovanovRozansky.Theta

/-- The ring `ℚ[x₁, x₂, s₁, s₂]`. -/
abbrev Ring : Type := MvPolynomial (Fin 4) ℚ

/-- The grading of `ℚ[x₁, x₂, s₁, s₂]` with `xᵢ` of degree `2` and `sᵢ` of degree `2i`. -/
noncomputable abbrev grading : ℤ → Submodule ℚ Ring :=
  weightedHomogeneousSubmodule ℚ ![2, 2, 2, 4]

/-- The differences `x₁ + x₂ - s₁` and `x₁ x₂ - s₂`. -/
noncomputable def difference : Fin 2 → Ring := ![X 0 + X 1 - X 2, X 0 * X 1 - X 3]

/-- The quotients `g₁` and `g₂`. -/
noncomputable def quotient : Fin 2 → Ring :=
  ![(X 0 + X 1) ^ 4 + (X 0 + X 1) ^ 3 * X 2 + (X 0 + X 1) ^ 2 * X 2 ^ 2 + (X 0 + X 1) * X 2 ^ 3 +
      X 2 ^ 4 - 5 * (X 0 * X 1 * ((X 0 + X 1) ^ 2 + (X 0 + X 1) * X 2 + X 2 ^ 2)) +
        5 * (X 0 * X 1) ^ 2,
    5 * (X 2 * (X 0 * X 1 + X 3)) - 5 * X 2 ^ 3]

/-- The potential of the vertex is `x₁⁵ + x₂⁵` minus the power sum of degree `5` in the variables
of the thick edge, written in `s₁` and `s₂`. -/
theorem sum_quotient_mul_difference :
    ∑ i, quotient i * difference i = X 0 ^ 5 + X 1 ^ 5 -
      (X 2 ^ 5 - 5 * (X 2 ^ 3 * X 3) + 5 * (X 2 * X 3 ^ 2)) := by
  simp only [Fin.sum_univ_two, quotient, difference, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The quotients `g₁` and `g₂` have the degrees `8` and `6`. -/
theorem quotient_mem_grading (i : Fin 2) :
    quotient i ∈ grading ((5 : ℤ) - (![-3, -1] : Fin 2 → ℤ) i) := by
  have hX := fun i => isWeightedHomogeneous_X ℚ (![2, 2, 2, 4] : Fin 4 → ℤ) i
  have ha : IsWeightedHomogeneous (![2, 2, 2, 4] : Fin 4 → ℤ) (X 0 + X 1 : Ring) 2 :=
    (hX 0).add (hX 1)
  have hp : IsWeightedHomogeneous (![2, 2, 2, 4] : Fin 4 → ℤ) (X 0 * X 1 : Ring) 4 :=
    (hX 0).mul (hX 1)
  have h5 : IsWeightedHomogeneous (![2, 2, 2, 4] : Fin 4 → ℤ) (5 : Ring) 0 :=
    isWeightedHomogeneous_C _ 5
  have hs := hX 2
  refine (mem_weightedHomogeneousSubmodule _ _ _ _).2 ?_
  fin_cases i
  · exact ((((((ha.pow 4).add ((ha.pow 3).mul hs)).add ((ha.pow 2).mul (hs.pow 2))).add
      (ha.mul (hs.pow 3))).add (hs.pow 4)).sub
      (h5.mul (hp.mul (((ha.pow 2).add (ha.mul hs)).add (hs.pow 2))))).add (h5.mul (hp.pow 2))
  · exact (h5.mul (hs.mul (hp.add (hX 3)))).sub (h5.mul (hs.pow 3))

/-- The differences `x₁ + x₂ - s₁` and `x₁ x₂ - s₂` have the degrees `2` and `4`. -/
theorem difference_mem_grading (i : Fin 2) :
    difference i ∈ grading ((![-3, -1] : Fin 2 → ℤ) i + 5) := by
  have hX := fun i => isWeightedHomogeneous_X ℚ (![2, 2, 2, 4] : Fin 4 → ℤ) i
  refine (mem_weightedHomogeneousSubmodule _ _ _ _).2 ?_
  fin_cases i
  · exact ((hX 0).add (hX 1)).sub (hX 2)
  · exact ((hX 0).mul (hX 1)).sub (hX 3)

/-- The factorization of the vertex, with the shifts `{-3}` and `{-1}`. -/
noncomputable abbrev vertex : GradedFactorization grading 5
    (X 0 ^ 5 + X 1 ^ 5 - (X 2 ^ 5 - 5 * (X 2 ^ 3 * X 3) + 5 * (X 2 * X 3 ^ 2))) :=
  (GradedFactorization.koszul 2 quotient difference ![-3, -1] quotient_mem_grading
    difference_mem_grading).congrPotential sum_quotient_mul_difference

/-- The basis `1`, `e₁`, `e₂`, `e₁ e₂` of the factorization of the vertex. -/
def vertexBasis : Fin 4 → vertex.ι :=
  (![(((), 0), 0), (((), 1), 0), (((), 0), 1), (((), 1), 1)] : Fin 4 → (Unit × Fin 2) × Fin 2)

/-- The factorization of the theta graph, with the shifts `k` and `k'` of the two vertices. -/
noncomputable abbrev factorization (k k' : Fin 2 → ℤ) :=
  (koszul 2 quotient difference k).tensor (koszul 2 quotient (-difference) k')

end KhovanovRozansky.Theta
