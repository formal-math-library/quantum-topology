import Canon.Lemmas.Gauge.UnitsLieAlgebra
import Canon.Lemmas.Manifold.UnitsTranslation

/-!
# The bracket of `i` and `j` in the Lie algebra of the non-zero quaternions

The Lie algebra of the group of units of the real quaternions is the space of the quaternions
with the commutator as bracket.

* `Quaternion.k_sub_neg_k`: `k - (-k) = 2 k` in coordinates.
* `Quaternion.lie_i_unitJ`: `⁅i, j⁆ = 2 k`.
* `Quaternion.imK_lie_i_unitJ`: the coordinate of `k` in `⁅i, j⁆` is `2`.
-/

open scoped Manifold Quaternion

namespace Quaternion

/-- In coordinates, `k - (-k) = 2 k`. -/
theorem k_sub_neg_k : (equivTuple ℝ).symm ![0, 0, 0, 1] - (equivTuple ℝ).symm ![0, 0, 0, -1] =
    (equivTuple ℝ).symm ![0, 0, 0, 2] := by
  ext
  · show (0 : ℝ) - 0 = 0
    norm_num
  · show (0 : ℝ) - 0 = 0
    norm_num
  · show (0 : ℝ) - 0 = 0
    norm_num
  · show (1 : ℝ) - -1 = 2
    norm_num

/-- In the Lie algebra of the group of the non-zero quaternions, `⁅i, j⁆ = 2 k`. -/
theorem lie_i_unitJ (x y : GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) (ℍ[ℝ])ˣ)
    (hx : x = (equivTuple ℝ).symm ![0, 1, 0, 0]) (hy : y = ((unitJ : (ℍ[ℝ])ˣ) : ℍ[ℝ])) :
    ⁅x, y⁆ = (equivTuple ℝ).symm ![0, 0, 0, 2] := by
  subst hx hy
  have key : (equivTuple ℝ).symm ![0, 1, 0, 0] * ((unitJ : (ℍ[ℝ])ˣ) : ℍ[ℝ]) -
      ((unitJ : (ℍ[ℝ])ˣ) : ℍ[ℝ]) * (equivTuple ℝ).symm ![0, 1, 0, 0] =
      (equivTuple ℝ).symm ![0, 0, 0, 2] := by
    rw [i_mul_unitJ, unitJ_mul_i]
    exact k_sub_neg_k
  exact (Units.lie_eq_mul_sub_mul (R := ℍ[ℝ]) _ _).trans key

/-- In the Lie algebra of the group of the non-zero quaternions, the coordinate of `k` in
`⁅i, j⁆` is `2`. -/
theorem imK_lie_i_unitJ (x y : GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) (ℍ[ℝ])ˣ)
    (hx : x = (equivTuple ℝ).symm ![0, 1, 0, 0]) (hy : y = ((unitJ : (ℍ[ℝ])ˣ) : ℍ[ℝ])) :
    QuaternionAlgebra.imKₗ (-1) 0 (-1) (⁅x, y⁆ : GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) (ℍ[ℝ])ˣ) = 2 :=
  congrArg (QuaternionAlgebra.imKₗ (-1) 0 (-1)) (lie_i_unitJ x y hx hy)

end Quaternion
