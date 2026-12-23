import Canon.Lemmas.Manifold.UnitsTranslation

/-!
# Products of the quaternions `1` and `k` with `j`

The products `1 * j = j * 1 = j`, `k * j = -i` and `j * k = i` of real quaternions and their
differences, in coordinates, with `j` the unit `Quaternion.unitJ`.
-/

open scoped Quaternion

namespace Quaternion

/-- `1 * j = j`. -/
theorem one_mul_unitJ :
    (1 : ℍ[ℝ]) * ((unitJ : (ℍ[ℝ])ˣ) : ℍ[ℝ]) = (equivTuple ℝ).symm ![0, 0, 1, 0] :=
  one_mul _

/-- `j * 1 = j`. -/
theorem unitJ_mul_one :
    ((unitJ : (ℍ[ℝ])ˣ) : ℍ[ℝ]) * (1 : ℍ[ℝ]) = (equivTuple ℝ).symm ![0, 0, 1, 0] :=
  mul_one _

/-- `1 * j - j * 1 = 0`. -/
theorem one_mul_unitJ_sub :
    (1 : ℍ[ℝ]) * ((unitJ : (ℍ[ℝ])ˣ) : ℍ[ℝ]) - ((unitJ : (ℍ[ℝ])ˣ) : ℍ[ℝ]) * (1 : ℍ[ℝ]) = 0 := by
  rw [one_mul, mul_one, sub_self]

/-- `k * j = -i`. -/
theorem k_mul_unitJ :
    (equivTuple ℝ).symm ![0, 0, 0, 1] * ((unitJ : (ℍ[ℝ])ˣ) : ℍ[ℝ]) =
      (equivTuple ℝ).symm ![0, -1, 0, 0] := by
  rw [unitJ_val]
  ext <;> simp [-equivTuple_symm_apply, equivTuple_symm_re, equivTuple_symm_imI,
    equivTuple_symm_imJ, equivTuple_symm_imK]

/-- `j * k = i`. -/
theorem unitJ_mul_k :
    ((unitJ : (ℍ[ℝ])ˣ) : ℍ[ℝ]) * (equivTuple ℝ).symm ![0, 0, 0, 1] =
      (equivTuple ℝ).symm ![0, 1, 0, 0] := by
  rw [unitJ_val]
  ext <;> simp [-equivTuple_symm_apply, equivTuple_symm_re, equivTuple_symm_imI,
    equivTuple_symm_imJ, equivTuple_symm_imK]

/-- `k * j - j * k = -2i`. -/
theorem k_mul_unitJ_sub :
    (equivTuple ℝ).symm ![0, 0, 0, 1] * ((unitJ : (ℍ[ℝ])ˣ) : ℍ[ℝ]) -
      ((unitJ : (ℍ[ℝ])ˣ) : ℍ[ℝ]) * (equivTuple ℝ).symm ![0, 0, 0, 1] =
      (equivTuple ℝ).symm ![0, -2, 0, 0] := by
  have h2 : (-1 : ℝ) - 1 = -2 := by norm_num
  rw [k_mul_unitJ, unitJ_mul_k]
  ext <;> simp [-equivTuple_symm_apply, equivTuple_symm_re, equivTuple_symm_imI,
    equivTuple_symm_imJ, equivTuple_symm_imK, h2]

end Quaternion
