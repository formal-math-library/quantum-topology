/-
The reduction of a hermitian element by an isotropic projection.
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Star.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module

/-!
# Reduction by an isotropic projection

In a star ring containing the rationals let `A` and `B` be hermitian, inverse to one another on
the projection `Q`, and let `E ≤ Q` be a projection with `E A E = 0`.  The range of `E` has an
isotropic complement pairing with it, the range of `S = B E - ½ E B E`; the element `A` is the sum
of `A (1 - C)`, for `C = E S⋆ A + S E A` the projection on the two ranges, and of a part that is
congruent to its negative.

## Main results

* `TopologicalFour.LTwo.IsotropicProjection.reduced_mul_mul_reduced`: the reduced element and its
  pseudo-inverse are pseudo-inverse to one another.
* `TopologicalFour.LTwo.IsotropicProjection.exists_sq_one_star_mul_mul`: the part split off is
  congruent to its negative.
-/

namespace TopologicalFour.LTwo

variable {M : Type*} [Ring M] [StarRing M] [Algebra ℚ M]

/-- Hermitian `A`, `B` inverse to one another on the projection `Q`, and a projection `E ≤ Q`
isotropic for `A`. -/
structure IsotropicProjection (A B Q E : M) : Prop where
  /-- `A` is hermitian. -/
  star_A : star A = A
  /-- `B` is hermitian. -/
  star_B : star B = B
  /-- `E` is self-adjoint. -/
  star_E : star E = E
  /-- `B` is inverse to `A` on `Q`. -/
  mul_AB : A * B = Q
  /-- `A` is inverse to `B` on `Q`. -/
  mul_BA : B * A = Q
  /-- `A` lives on `Q`. -/
  mul_AQ : A * Q = A
  /-- `B` lives on `Q`. -/
  mul_BQ : B * Q = B
  /-- `E` is idempotent. -/
  mul_EE : E * E = E
  /-- `E` lies under `Q`. -/
  mul_QE : Q * E = E
  /-- `E` is isotropic. -/
  mul_EAE : E * A * E = 0

namespace IsotropicProjection

/-- The dual of an isotropic projection: `B E - ½ E B E`. -/
def dual (B E : M) : M := B * E - (1 / 2 : ℚ) • (E * B * E)

/-- The projection on the ranges of an isotropic projection and of its dual. -/
def split (A B E : M) : M := E * star (dual B E) * A + dual B E * E * A

variable {A B Q E : M}

omit [Algebra ℚ M] in
/-- `E` lies under `Q` on the right. -/
theorem mul_EQ (h : IsotropicProjection A B Q E) : E * Q = E := by
  have hQ : star Q = Q := by
    rw [← h.mul_AB, star_mul, h.star_A, h.star_B, h.mul_BA, h.mul_AB]
  have := congrArg star h.mul_QE
  rwa [star_mul, hQ, h.star_E] at this

/-- The dual lives on `E`. -/
theorem dual_mul_E (h : IsotropicProjection A B Q E) : dual B E * E = dual B E := by
  simp only [dual, sub_mul, smul_mul_assoc, mul_assoc, h.mul_EE]

/-- The dual lies under `Q`. -/
theorem Q_mul_dual (h : IsotropicProjection A B Q E) : Q * dual B E = dual B E := by
  have hB : Q * B = B := by
    rw [← h.mul_BA, mul_assoc, h.mul_AB, h.mul_BQ]
  simp only [dual, mul_sub, mul_smul_comm, ← mul_assoc, hB, h.mul_QE]

/-- `E` pairs with its dual by the identity of `E`. -/
theorem E_A_dual (h : IsotropicProjection A B Q E) : E * A * dual B E = E := by
  have h1 : E * A * (B * E) = E := by
    rw [mul_assoc, ← mul_assoc A, h.mul_AB, h.mul_QE, h.mul_EE]
  have h2 : E * A * (E * B * E) = 0 := by
    rw [← mul_assoc, ← mul_assoc, h.mul_EAE, zero_mul, zero_mul]
  simp only [dual, mul_sub, mul_smul_comm, h1, h2, smul_zero, sub_zero]

/-- The adjoint of the dual. -/
theorem star_dual (h : IsotropicProjection A B Q E) :
    star (dual B E) = E * B - (1 / 2 : ℚ) • (E * B * E) := by
  have h1 : star ((1 / 2 : ℚ) • (E * B * E)) = (1 / 2 : ℚ) • (E * B * E) := by
    rw [← starAddEquiv_apply, map_rat_smul, starAddEquiv_apply, star_mul, star_mul, h.star_E,
      h.star_B, mul_assoc]
  rw [dual, star_sub, h1, star_mul, h.star_E, h.star_B]

/-- The dual pairs with `E` by the identity of `E`. -/
theorem star_dual_A_E (h : IsotropicProjection A B Q E) : star (dual B E) * A * E = E := by
  have := congrArg star h.E_A_dual
  rwa [star_mul, star_mul, h.star_E, h.star_A, ← mul_assoc] at this

/-- The dual is isotropic. -/
theorem star_dual_A_dual (h : IsotropicProjection A B Q E) :
    star (dual B E) * A * dual B E = 0 := by
  have h1 : E * B * A * (B * E) = E * B * E := by
    rw [mul_assoc E B A, h.mul_BA, h.mul_EQ, ← mul_assoc]
  have h2 : E * B * A * (E * B * E) = E * B * E := by
    rw [mul_assoc E B A, h.mul_BA, h.mul_EQ, ← mul_assoc, ← mul_assoc, h.mul_EE]
  have h3 : E * B * E * A * (B * E) = E * B * E := by
    rw [mul_assoc (E * B * E), ← mul_assoc A, h.mul_AB, h.mul_QE, mul_assoc, h.mul_EE]
  have h4 : E * B * E * A * (E * B * E) = 0 := by
    have h5 : E * A * (E * (B * E)) = 0 := by rw [← mul_assoc, h.mul_EAE, zero_mul]
    calc E * B * E * A * (E * B * E) = E * B * (E * A * (E * (B * E))) := by
          simp only [mul_assoc]
      _ = 0 := by rw [h5, mul_zero]
  rw [h.star_dual, dual]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, h1, h2, h3, h4]
  module

/-- The projection on the two ranges is self-adjoint for `A`. -/
theorem star_split_mul (h : IsotropicProjection A B Q E) :
    star (split A B E) * A = A * split A B E := by
  simp only [split, star_add, star_mul, star_star, h.star_E, h.star_A, add_mul, mul_add,
    mul_assoc]
  abel

/-- The four products of the two halves of `split`. -/
theorem split_halves (h : IsotropicProjection A B Q E) :
    E * star (dual B E) * A * (E * star (dual B E) * A) = E * star (dual B E) * A ∧
      E * star (dual B E) * A * (dual B E * E * A) = 0 ∧
      dual B E * E * A * (E * star (dual B E) * A) = 0 ∧
      dual B E * E * A * (dual B E * E * A) = dual B E * E * A := by
  have hE := h.star_dual_A_E
  have hS := h.star_dual_A_dual
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc _ = E * (star (dual B E) * A * E) * (star (dual B E) * A) := by simp only [mul_assoc]
      _ = _ := by rw [hE, h.mul_EE, mul_assoc]
  · calc _ = E * (star (dual B E) * A * dual B E) * (E * A) := by simp only [mul_assoc]
      _ = _ := by rw [hS, mul_zero, zero_mul]
  · calc _ = dual B E * (E * A * E) * (star (dual B E) * A) := by simp only [mul_assoc]
      _ = _ := by rw [h.mul_EAE, mul_zero, zero_mul]
  · calc _ = dual B E * (E * A * dual B E) * (E * A) := by simp only [mul_assoc]
      _ = _ := by rw [h.E_A_dual, h.dual_mul_E, ← mul_assoc (dual B E), h.dual_mul_E]

/-- The projection on the two ranges is idempotent. -/
theorem split_mul_split (h : IsotropicProjection A B Q E) :
    split A B E * split A B E = split A B E := by
  obtain ⟨h1, h2, h3, h4⟩ := h.split_halves
  simp only [split, add_mul, mul_add, h1, h2, h3, h4, add_zero, zero_add]

/-- The projection on the two ranges lies under `Q`. -/
theorem Q_mul_split (h : IsotropicProjection A B Q E) : Q * split A B E = split A B E := by
  simp only [split, mul_add, ← mul_assoc, h.mul_QE, h.Q_mul_dual]

/-- The projection on the two ranges lives on `Q`. -/
theorem split_mul_Q (h : IsotropicProjection A B Q E) : split A B E * Q = split A B E := by
  simp only [split, add_mul, mul_assoc, h.mul_AQ]

/-- The reduced element and the reduced pseudo-inverse are pseudo-inverse to one another. -/
theorem reduced_mul_mul_reduced (h : IsotropicProjection A B Q E) :
    A * (1 - split A B E) * ((1 - split A B E) * B) * (A * (1 - split A B E)) =
        A * (1 - split A B E) ∧
      (1 - split A B E) * B * (A * (1 - split A B E)) * ((1 - split A B E) * B) =
        (1 - split A B E) * B := by
  set P := 1 - split A B E with hP
  have hQP : Q * P = P * Q := by
    rw [hP, mul_sub, sub_mul, mul_one, one_mul, h.Q_mul_split, h.split_mul_Q]
  have hPP : P * P = P := by
    rw [hP]
    simp only [sub_mul, mul_sub, one_mul, mul_one, h.split_mul_split, sub_self, sub_zero]
  have hQB : Q * B = B := by
    rw [← h.mul_BA, mul_assoc, h.mul_AB, h.mul_BQ]
  constructor
  · calc A * P * (P * B) * (A * P) = A * ((P * P) * (B * A) * P) := by simp only [mul_assoc]
      _ = A * P := by
        rw [hPP, h.mul_BA, mul_assoc, hQP, ← mul_assoc P, hPP, ← hQP, ← mul_assoc, h.mul_AQ]
  · calc P * B * (A * P) * (P * B) = P * ((B * A) * (P * P) * B) := by simp only [mul_assoc]
      _ = P * B := by
        rw [hPP, h.mul_BA, hQP, mul_assoc, hQB, ← mul_assoc, hPP]

/-- The part of `A` split off is congruent to its negative by an involution. -/
theorem exists_sq_one_star_mul_mul (h : IsotropicProjection A B Q E) :
    ∃ g : M, g * g = 1 ∧ star g * (A * split A B E) * g = -(A * split A B E) := by
  obtain ⟨h1, h2, h3, h4⟩ := h.split_halves
  set u := E * star (dual B E) * A with hu
  set v := dual B E * E * A with hv
  have hsplit : split A B E = u + v := rfl
  have hsu : star u * A = A * v := by
    simp only [hu, hv, star_mul, star_star, h.star_E, h.star_A, mul_assoc]
  have hsv : star v * A = A * u := by
    simp only [hu, hv, star_mul, h.star_E, h.star_A, mul_assoc]
  refine ⟨1 - 2 • v, ?_, ?_⟩
  · simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, h4]
    abel
  · have e1 : star v * (A * (u + v)) = A * u := by
      rw [← mul_assoc, hsv, mul_assoc, mul_add, h1, h2, add_zero]
    have e2 : A * (u + v) * v = A * v := by rw [mul_assoc, add_mul, h2, h4, zero_add]
    have e3 : A * u * v = 0 := by rw [mul_assoc, h2, mul_zero]
    rw [hsplit]
    simp only [star_sub, star_one, star_nsmul, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm, e1, e2, e3, smul_zero, sub_zero]
    rw [mul_add]
    abel

end IsotropicProjection

end TopologicalFour.LTwo
