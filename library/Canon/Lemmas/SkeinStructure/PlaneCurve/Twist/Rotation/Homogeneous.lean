/-
The series of symmetric functions is homogeneous of the degree of the polynomial.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Degree
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.WindowQuotient

/-!
# Homogeneity of the series

For an ideal `I` of finite colength the space `I / x I` has dimension `n`, so every coefficient
of the series of a polynomial of degree `n` is homogeneous of degree `n`, and only diagrams with
`n` cells occur in it.

## Main results

* `SkeinStructure.PlaneCurve.isWeightedHomogeneous_coeff_symSeries`.
* `SkeinStructure.PlaneCurve.repr_coeff_symSeries_eq_zero`.
-/

open Module MvPolynomial
open SymmetricFunction (schurBasis partWeight)

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- Every coefficient of the series is homogeneous of the degree of the polynomial. -/
theorem isWeightedHomogeneous_coeff_symSeries (f : Polynomial (PowerSeries ℂ)) (hf : f.Monic)
    (l : ℕ) : IsWeightedHomogeneous partWeight (PowerSeries.coeff l (symSeries f)) f.natDegree := by
  rw [symSeries, orbitSeries, PowerSeries.coeff_mk]
  refine isWeightedHomogeneous_subspaceSum fun W hW => ?_
  have hW' : ∀ v ∈ W, mulY f (l + 1) f.natDegree v ∈ W := hW.2.1
  rw [idealValue, dif_pos ⟨hW', shifted_le_ker_topCoeff W⟩,
    dif_pos (shifted_le_comap_mulY hf hW')]
  have h := finrank_quotient_shifted hf hW
  convert isWeightedHomogeneous_omega _ _ using 1
  rw [finrank_fintype_fun_eq_card, Fintype.card_fin, h]

/-- Only diagrams with as many cells as the degree occur in the series. -/
theorem repr_coeff_symSeries_eq_zero (f : Polynomial (PowerSeries ℂ)) (hf : f.Monic) (l : ℕ)
    (μ : YoungDiagram) (hμ : μ.cells.card ≠ f.natDegree) :
    (schurBasis ℤ).repr (PowerSeries.coeff l (symSeries f)) μ = 0 :=
  by_contra fun h =>
    hμ (Macdonald.card_eq_of_repr_ne_zero (isWeightedHomogeneous_coeff_symSeries f hf l) h)

end SkeinStructure.PlaneCurve

end
