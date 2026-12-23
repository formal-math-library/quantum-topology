/-
The Kauffman bracket and the scalars of the colours at a primitive sixth root of unity.
-/
import Canon.QuantumRep.Colour
import Canon.Lemmas.Skein.Bracket.Free
import Canon.Lemmas.Skein.Augmentation

/-!
# The parameters with `A ^ 2 = A - 1`

The roots of `A ^ 2 - A + 1` are the primitive sixth roots of unity.  There the value
`-(A ^ 2 + A⁻¹ ^ 2)` of a trivial circle is `1`, the augmentation of the skein module sends every
framed link to `1`, and the Kauffman bracket of every framed link of `ℝ³` is `1`: in the skein
module of `ℝ³` every framed link has the class of the empty link.  The scalar of a colour `c` is
`1` when `c` is not `2` modulo `3`, and `-2` when it is.  Nothing here refers to the operator
space.

## Main results

* `Skein.SkeinModule.mk_eq_mk_empty_of_sq_eq_sub_one`: when `A ^ 2 = A - 1`, every framed link of
  `ℝ³` has the class of the empty link.
* `QuantumRep.peripheralValue_eq_one_of_sq_eq_sub_one`,
  `QuantumRep.peripheralValue_eq_neg_two_of_sq_eq_sub_one`: the scalars of the colours.
* `QuantumRep.exists_units_sq_eq_sub_one`: the complex numbers have such a parameter.
-/

open scoped Manifold ContDiff

namespace Skein.SkeinModule

variable {R : Type*} [CommRing R]

/-- A unit `A` with `A ^ 2 = A - 1` has `A ^ 3 = -1`. -/
theorem pow_three_eq_neg_one_of_sq_eq_sub_one {A : R} (hA : A ^ 2 = A - 1) : A ^ 3 = -1 := by
  linear_combination (A + 1) * hA

/-- A unit `A` with `A ^ 2 = A - 1` has `A + A⁻¹ = 1`. -/
theorem add_inv_eq_one_of_sq_eq_sub_one (A : Rˣ) (hA : (A : R) ^ 2 = A - 1) :
    (A : R) + ((A⁻¹ : Rˣ) : R) = 1 := by
  have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  linear_combination ((A⁻¹ : Rˣ) : R) * hA - ((A : R) - 1) * hab

/-- **At `A ^ 2 = A - 1` every framed link of `ℝ³` has the class of the empty link**: its
Kauffman bracket is the value of the augmentation, which is `1`. -/
theorem mk_eq_mk_empty_of_sq_eq_sub_one (A : Rˣ) (hA : (A : R) ^ 2 = A - 1)
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    mk (Manifold.Orientation.euclidean 3) R A L =
      mk (Manifold.Orientation.euclidean 3) R A ∅ := by
  have hA3 : (A : R) ^ 3 = -1 := pow_three_eq_neg_one_of_sq_eq_sub_one hA
  have h := congrArg (augmentation (Manifold.Orientation.euclidean 3) R A hA3)
    (mk_eq_bracket_smul A L)
  rw [augmentation_mk, map_smul, augmentation_mk_empty, add_inv_eq_one_of_sq_eq_sub_one A hA,
    one_pow, smul_eq_mul, mul_one] at h
  rw [mk_eq_bracket_smul A L, ← h, one_smul]

end Skein.SkeinModule

namespace QuantumRep

variable {K : Type*} [Field K] {A : K}

/-- When `A ^ 2 = A - 1`, the inverse of `A` is `1 - A`. -/
theorem inv_eq_one_sub_of_sq_eq_sub_one (hA : A ^ 2 = A - 1) : A⁻¹ = 1 - A :=
  inv_eq_of_mul_eq_one_right (by linear_combination -hA)

/-- When `A ^ 2 = A - 1`, the powers of `A` have the period `6`. -/
theorem pow_six_mul_add_of_sq_eq_sub_one (hA : A ^ 2 = A - 1) (m s : ℕ) :
    A ^ (6 * m + s) = A ^ s := by
  have h6 : A ^ 6 = 1 := by linear_combination (A ^ 3 - 1) * (A + 1) * hA
  rw [pow_add, pow_mul, h6, one_pow, one_mul]

/-- At `A ^ 2 = A - 1` the scalar of a colour that is not `2` modulo `3` is `1`. -/
theorem peripheralValue_eq_one_of_sq_eq_sub_one (hA : A ^ 2 = A - 1) {c : ℕ} (hc : c % 3 ≠ 2) :
    peripheralValue A c = 1 := by
  have hB : (1 - A) ^ 2 = (1 - A) - 1 := by linear_combination hA
  obtain ⟨m, hm⟩ : ∃ m, c = 3 * m + c % 3 := ⟨c / 3, (Nat.div_add_mod c 3).symm⟩
  have hr : c % 3 = 0 ∨ c % 3 = 1 := by omega
  unfold peripheralValue
  rw [inv_eq_one_sub_of_sq_eq_sub_one hA, hm]
  rcases hr with hr | hr
  · rw [hr, show 2 * (3 * m + 0) + 2 = 6 * m + 2 by ring,
      pow_six_mul_add_of_sq_eq_sub_one hA, pow_six_mul_add_of_sq_eq_sub_one hB]
    linear_combination (-2) * hA
  · rw [hr, show 2 * (3 * m + 1) + 2 = 6 * m + 4 by ring,
      pow_six_mul_add_of_sq_eq_sub_one hA, pow_six_mul_add_of_sq_eq_sub_one hB]
    linear_combination (-2) * (A ^ 2 - A + 1) * hA

/-- At `A ^ 2 = A - 1` the scalar of a colour that is `2` modulo `3` is `-2`. -/
theorem peripheralValue_eq_neg_two_of_sq_eq_sub_one (hA : A ^ 2 = A - 1) {c : ℕ}
    (hc : c % 3 = 2) : peripheralValue A c = -2 := by
  have hB : (1 - A) ^ 2 = (1 - A) - 1 := by linear_combination hA
  obtain ⟨m, hm⟩ : ∃ m, c = 3 * m + c % 3 := ⟨c / 3, (Nat.div_add_mod c 3).symm⟩
  unfold peripheralValue
  rw [inv_eq_one_sub_of_sq_eq_sub_one hA, hm, hc,
    show 2 * (3 * m + 2) + 2 = 6 * (m + 1) + 0 by ring,
    pow_six_mul_add_of_sq_eq_sub_one hA, pow_six_mul_add_of_sq_eq_sub_one hB]
  ring

/-- The complex numbers have a unit `A` with `A ^ 2 = A - 1`, a primitive sixth root of unity. -/
theorem exists_units_sq_eq_sub_one : ∃ A : ℂˣ, (A : ℂ) ^ 2 = A - 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hz : (⟨1 / 2, Real.sqrt 3 / 2⟩ : ℂ) ^ 2 = ⟨1 / 2, Real.sqrt 3 / 2⟩ - 1 := by
    apply Complex.ext
    · simp only [pow_two, Complex.mul_re, Complex.sub_re, Complex.one_re]
      linear_combination (-1 / 4 : ℝ) * h3
    · simp only [pow_two, Complex.mul_im, Complex.sub_im, Complex.one_im]
      ring
  refine ⟨Units.mk0 _ fun h0 => ?_, hz⟩
  rw [h0] at hz
  norm_num at hz

end QuantumRep
