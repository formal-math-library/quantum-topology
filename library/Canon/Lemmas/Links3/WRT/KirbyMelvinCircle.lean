/-
The Kirby-Melvin value of the round circle at the level four.
-/
import Canon.Lemmas.WRT.WittenValue
import Canon.LinkPoly.ColoredJonesRatio
import Canon.WRT.KirbyMelvin

/-!
# The Kirby-Melvin value of the round circle at the level four

* `Published3.Links.KirbyMelvinCircle.diagramValue_four`: the circle without crossings and with the
  framing `0` has the value `2`, as surgery on it gives the product of a circle and a sphere.
* `Published3.Links.KirbyMelvinCircle.sqrt_mul_sin`: the factor `√(2/r) sin (π / r)` is `1 / 2`.
-/

namespace Published3.Links.KirbyMelvinCircle

open _root_.WRT Complex
open scoped Real

/-- The factor `√(2/r) sin (π / r)` of the normalisation is `1 / 2` for `r = 4`. -/
theorem sqrt_mul_sin : √(2 / ((4 : ℕ) : ℝ)) * Real.sin (π / ((4 : ℕ) : ℝ)) = 2⁻¹ := by
  have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
  rw [h4, Real.sin_pi_div_four, show (2 : ℝ) / 4 = 1 / 2 by norm_num, Real.sqrt_div (by norm_num),
    Real.sqrt_one]
  have hs2 : √2 ≠ 0 := by positivity
  field_simp

/-- At `r = 4` the circle without crossings and with the framing `0` has the value `2`. -/
theorem diagramValue_four (o : LinkPoly.roundCircle.Orientation) :
    IsKirbyMelvinValue.diagramValue 4 LinkPoly.roundCircle o (fun _ => 0) = 2 := by
  have hc := Diagram.PD.card_component_of_numCrossings_eq_zero LinkPoly.roundCircle rfl
  unfold IsKirbyMelvinValue.diagramValue
  rw [diagramInvariant_circle_zero _ 4 LinkPoly.roundCircle o (fun _ => 0) rfl rfl (fun _ => rfl)
      (by omega),
    rank_framedLinkingMatrix_of_loops_eq_one LinkPoly.roundCircle o (fun _ => 0) rfl rfl 0
      fun _ => rfl, hc]
  have key := sq_sqrt_mul_sin_mul_colouredStabilizer_zero (wittenRoot 4) (r := 4) (by omega)
    (isPrimitiveRoot_neg_exp (by omega)) (neg_exp_sq 4)
  have hl : LinkPoly.roundCircle.loops = 1 := rfl
  rw [sqrt_mul_sin] at key ⊢
  push_cast at key ⊢
  rw [hl, Nat.sub_zero, pow_one]
  linear_combination 2 * key

end Published3.Links.KirbyMelvinCircle
