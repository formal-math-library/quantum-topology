/-
The vertex with a box on the middle leg and a row of two boxes on the last one.
-/
import Canon.Lemmas.SymmetricFunction.TwoBoxes
import Canon.Lemmas.TopologicalVertex.Expansion
import Canon.Lemmas.TopologicalVertex.GeneratingFunction

/-!
# A box and a row of two boxes

With legs `(∅, (1), (2))` the last leg is not its transpose and one of the others is not empty.
The box is evaluated at `q^((1,1)+ρ)`, the transposed last leg; at `q^((2)+ρ)` the value would be
different.  Below `x = q^(1/2)`.

## Main results

* `TopologicalVertex.vertex_box_row`: the vertex is `x² W_((1,1)(1))`, in closed form.
* `TopologicalVertex.vertex_box_row_ne`: it is not the value with the last leg untransposed.
* `TopologicalVertex.vertexSeries_box_row`: in series, and after a rotation of the legs.
-/

noncomputable section

namespace TopologicalVertex

open SymmetricFunction YoungDiagram

/-- One box evaluates to the first power sum. -/
theorem shiftedEval_schur_box (ν : YoungDiagram) :
    shiftedEval ν (schur ℚ (ofRowLens [1] (by decide))) = shiftedPowerSum ν 1 := by
  rw [SmallDiagrams.schur_row_eq_X ℚ (n := 0)
      (SmallDiagrams.colLen_eq fun i => by rcases i with _ | i <;> simp [mem_ofRowLens])
      (SmallDiagrams.rowLen_eq fun j => by simp [mem_ofRowLens]),
    shiftedEval, specializePowerSum, MvPolynomial.aeval_X]
  simp [completeOfPowerSum]

/-- The first power sums at the row and at the column of two boxes. -/
theorem shiftedPowerSum_two_boxes :
    shiftedPowerSum (ofRowLens [2] (by decide)) 1 =
        RatFunc.X / (RatFunc.X ^ 2 - 1) + RatFunc.X ^ 3 - RatFunc.X⁻¹ ∧
      shiftedPowerSum (ofRowLens [1, 1] (by decide)) 1 =
        RatFunc.X / (RatFunc.X ^ 2 - 1) + RatFunc.X - (RatFunc.X ^ 3)⁻¹ := by
  obtain ⟨hc, hr, -⟩ := TwoBoxes.row_values
  obtain ⟨hc', h0, h1, -⟩ := TwoBoxes.column_values
  constructor
  · rw [shiftedPowerSum, hc, Finset.sum_range_one, hr]
    norm_num [zpow_neg]
    ring
  · rw [shiftedPowerSum, hc', Finset.sum_range_succ, Finset.sum_range_one, h0, h1]
    norm_num [zpow_neg]
    ring

/-- With a box on the middle and a row of two boxes on the last leg the vertex is `x²` times the
invariant of the Hopf link in the column and the box, that is
`x⁴/((x² - 1)(x⁴ - 1)) (x/(x² - 1) + x - x⁻³)`. -/
theorem vertex_box_row :
    vertex ⊥ (ofRowLens [1] (by decide)) (ofRowLens [2] (by decide)) =
        RatFunc.X ^ 2 *
          hopfLinkW (ofRowLens [1, 1] (by decide)) (ofRowLens [1] (by decide)) ∧
      vertex ⊥ (ofRowLens [1] (by decide)) (ofRowLens [2] (by decide)) =
        RatFunc.X ^ 4 / ((RatFunc.X ^ 2 - 1) * (RatFunc.X ^ 4 - 1)) *
          (RatFunc.X / (RatFunc.X ^ 2 - 1) + RatFunc.X - (RatFunc.X ^ 3)⁻¹) := by
  have hbot : (⊥ : YoungDiagram).transpose = ⊥ := YoungDiagram.ext (by decide)
  have hk : (⊥ : YoungDiagram).kappa = 0 := by
    simp [YoungDiagram.kappa, SmallDiagrams.colLen_eq (μ := ⊥) (j := 0) (k := 0) fun i => by simp]
  have h1 : vertex ⊥ (ofRowLens [1] (by decide)) (ofRowLens [2] (by decide)) =
      RatFunc.X ^ 2 * hopfLinkW (ofRowLens [1, 1] (by decide)) (ofRowLens [1] (by decide)) := by
    rw [vertex, hk, TwoBoxes.row_values.2.2, TwoBoxes.transpose_values.1, hbot,
      finsum_eq_single _ ⊥ fun η hη => ?_, skewSchur_bot, skewSchur_bot, SmallDiagrams.schur_bot,
      map_one, one_mul, hopfLinkW]
    · norm_num
      ring
    · rw [skewSchur, if_neg fun hle => hη (le_bot_iff.1 hle), map_zero, zero_mul]
  refine ⟨h1, ?_⟩
  have hb : (⊥ : YoungDiagram).colLen 0 = 0 := SmallDiagrams.colLen_eq fun i => by simp
  have d2 := TwoBoxes.ratFunc_pow_sub_one_ne_zero 2 two_pos
  have d4 := TwoBoxes.ratFunc_pow_sub_one_ne_zero 4 (by norm_num)
  have hW : shiftedEval ⊥ (schur ℚ (ofRowLens [1, 1] (by decide))) =
      RatFunc.X ^ 2 / ((RatFunc.X ^ 2 - 1) * (RatFunc.X ^ 4 - 1)) := by
    have h := (TwoBoxes.two_mul_specializePowerSum (shiftedPowerSum ⊥)).2
    simp only [shiftedPowerSum, hb, Finset.sum_range_zero, add_zero, pow_one, mul_one] at h
    apply mul_left_cancel₀ (two_ne_zero (α := RatFunc ℚ))
    rw [shiftedEval, h]
    norm_num
    field_simp
    ring
  rw [h1, hopfLinkW, hW, shiftedEval_schur_box, shiftedPowerSum_two_boxes.2]
  ring

/-- The value is not the one with the box evaluated at the untransposed last leg. -/
theorem vertex_box_row_ne :
    vertex ⊥ (ofRowLens [1] (by decide)) (ofRowLens [2] (by decide)) ≠
      RatFunc.X ^ 4 / ((RatFunc.X ^ 2 - 1) * (RatFunc.X ^ 4 - 1)) *
        (RatFunc.X / (RatFunc.X ^ 2 - 1) + RatFunc.X ^ 3 - RatFunc.X⁻¹) := by
  rw [vertex_box_row.2]
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  intro h
  have h' := mul_left_cancel₀ (div_ne_zero (pow_ne_zero 4 hX) (mul_ne_zero
    (TwoBoxes.ratFunc_pow_sub_one_ne_zero 2 two_pos)
    (TwoBoxes.ratFunc_pow_sub_one_ne_zero 4 (by norm_num)))) h
  rw [add_sub_assoc, add_sub_assoc, add_right_inj] at h'
  have h2 : (RatFunc.X : RatFunc ℚ) ^ 6 - RatFunc.X ^ 4 - RatFunc.X ^ 2 + 1 = 0 := by
    field_simp at h'
    linear_combination -h'
  rw [← RatFunc.algebraMap_X, ← map_pow, ← map_pow, ← map_pow,
    ← map_one (algebraMap (Polynomial ℚ) (RatFunc ℚ)), ← map_sub, ← map_sub, ← map_add,
    ← map_zero (algebraMap (Polynomial ℚ) (RatFunc ℚ))] at h2
  have := congrArg (Polynomial.eval 2) (RatFunc.algebraMap_injective ℚ h2)
  norm_num at this

/-- In series the vertex is the expansion of that value, it differs from the one with the last
leg untransposed, and rotating the legs keeps it. -/
theorem vertexSeries_box_row :
    vertexSeries ⊥ (ofRowLens [1] (by decide)) (ofRowLens [2] (by decide)) =
        expansion (RatFunc.X ^ 2 *
          hopfLinkW (ofRowLens [1, 1] (by decide)) (ofRowLens [1] (by decide))) ∧
      vertexSeries ⊥ (ofRowLens [1] (by decide)) (ofRowLens [2] (by decide)) ≠
        expansion (RatFunc.X ^ 4 / ((RatFunc.X ^ 2 - 1) * (RatFunc.X ^ 4 - 1)) *
          (RatFunc.X / (RatFunc.X ^ 2 - 1) + RatFunc.X ^ 3 - RatFunc.X⁻¹)) ∧
      vertexSeries (ofRowLens [1] (by decide)) (ofRowLens [2] (by decide)) ⊥ =
        vertexSeries ⊥ (ofRowLens [1] (by decide)) (ofRowLens [2] (by decide)) := by
  refine ⟨?_, ?_, (vertexSeries_shift _ _ _).symm⟩
  · rw [← expansion_vertex, vertex_box_row.1]
  · rw [← expansion_vertex]
    exact fun h => vertex_box_row_ne (expansion.injective h)

end TopologicalVertex

end
