import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Polynomials
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.StepMap
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The identities behind the map of a saddle

The sum of the monomials of degree `n - 1` in three elements is the divided difference of `π` in
each pair of them. Hence the seven identities that make `η` anticommute with the differentials of
the two pairs of arcs of a saddle, for every `n`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open DiagramMatching (halfTripleSum)

variable {R : Type*} [CommRing R]

/-- The sum of the monomials of degree `n - 1` in three elements. -/
def tripleSum (n : ℕ) (u v w : R) : R :=
  ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range (n - a), u ^ a * v ^ b * w ^ (n - 1 - a - b)

lemma tripleSum_succ (n : ℕ) (u v w : R) :
    tripleSum (n + 1) u v w = arcPolynomial n v w + u * tripleSum n u v w := by
  rw [tripleSum, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.add_sub_cancel]
  rw [add_comm, arcPolynomial, tripleSum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Nat.add_sub_add_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show n - (a + 1) - b = n - 1 - a - b by omega, pow_succ]
  ring

/-- The divided difference in the second and third element. -/
lemma sub_mul_tripleSum_snd_thd (n : ℕ) (u v w : R) :
    (v - w) * tripleSum n u v w = arcPolynomial n v u - arcPolynomial n w u := by
  induction n with
  | zero => simp [tripleSum, arcPolynomial]
  | succ n ih =>
    rw [tripleSum_succ, arcPolynomial_succ n v u, arcPolynomial_succ n w u]
    linear_combination sub_mul_arcPolynomial n v w + u * ih

/-- The divided difference in the first and second element. -/
lemma sub_mul_tripleSum_fst_snd (n : ℕ) (u v w : R) :
    (u - v) * tripleSum n u v w = arcPolynomial n u w - arcPolynomial n v w := by
  induction n with
  | zero => simp [tripleSum, arcPolynomial]
  | succ n ih =>
    rw [tripleSum_succ, arcPolynomial_comm (n + 1) u w, arcPolynomial_comm (n + 1) v w,
      arcPolynomial_succ n w u, arcPolynomial_succ n w v, arcPolynomial_comm n w u,
      arcPolynomial_comm n w v]
    linear_combination u * ih

/-- The divided difference in the first and third element. -/
lemma sub_mul_tripleSum_fst_thd (n : ℕ) (u v w : R) :
    (u - w) * tripleSum n u v w = arcPolynomial n u v - arcPolynomial n w v := by
  induction n with
  | zero => simp [tripleSum, arcPolynomial]
  | succ n ih =>
    rw [tripleSum_succ, arcPolynomial_comm (n + 1) u v, arcPolynomial_comm (n + 1) w v,
      arcPolynomial_succ n v u, arcPolynomial_succ n v w, arcPolynomial_comm n v u,
      arcPolynomial_comm n v w, arcPolynomial_comm n w v]
    rw [arcPolynomial_comm n w v] at ih
    linear_combination u * ih

lemma map_tripleSum {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) (u v w : R) :
    φ (tripleSum n u v w) = tripleSum n (φ u) (φ v) (φ w) := by
  simp [tripleSum, map_sum]

section Identities

variable [Algebra ℚ R] (n : ℕ) (x : Fin 4 → R)

lemma halfTripleSum_eq (u v w : R) :
    halfTripleSum n u v w = (2⁻¹ : ℚ) • tripleSum n u v w :=
  rfl

lemma two_mul_halfTripleSum (u v w : R) :
    2 * halfTripleSum n u v w = tripleSum n u v w := by
  rw [halfTripleSum_eq, mul_smul_comm, two_mul, ← two_smul ℚ, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

lemma eq_of_two_mul_eq {a b : R} (h : 2 * a = 2 * b) : a = b := by
  have h2 : ∀ c : R, c = (2⁻¹ : ℚ) • (2 * c) := fun c => by
    rw [two_mul, ← two_smul ℚ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [h2 a, h, ← h2 b]

/-- The scalar part of `η d + d η` on `1` vanishes. -/
lemma saddle_identity_none :
    (halfTripleSum n (x 0) (x 1) (x 2) + halfTripleSum n (x 0) (x 1) (x 3)) * (x 0 - x 1) -
      (halfTripleSum n (x 0) (x 2) (x 3) + halfTripleSum n (x 1) (x 2) (x 3)) * (x 2 - x 3) =
      arcPolynomial n (x 0) (x 3) - arcPolynomial n (x 2) (x 1) := by
  refine eq_of_two_mul_eq ?_
  linear_combination (norm := ring_nf)
    (x 0 - x 1) * two_mul_halfTripleSum n (x 0) (x 1) (x 2) +
      (x 0 - x 1) * two_mul_halfTripleSum n (x 0) (x 1) (x 3) -
      (x 2 - x 3) * two_mul_halfTripleSum n (x 0) (x 2) (x 3) -
      (x 2 - x 3) * two_mul_halfTripleSum n (x 1) (x 2) (x 3) +
      sub_mul_tripleSum_fst_snd n (x 0) (x 1) (x 2) +
      sub_mul_tripleSum_fst_snd n (x 0) (x 1) (x 3) -
      sub_mul_tripleSum_snd_thd n (x 0) (x 2) (x 3) -
      sub_mul_tripleSum_snd_thd n (x 1) (x 2) (x 3) -
      arcPolynomial_comm n (x 2) (x 0) - arcPolynomial_comm n (x 1) (x 2) +
      arcPolynomial_comm n (x 3) (x 0) - arcPolynomial_comm n (x 1) (x 3)

/-- The part of `η d + d η` in both rows on `1` in both rows vanishes. -/
lemma saddle_identity_both :
    (x 2 - x 1) * (halfTripleSum n (x 0) (x 1) (x 2) + halfTripleSum n (x 1) (x 2) (x 3)) -
      (x 0 - x 3) * (halfTripleSum n (x 0) (x 2) (x 3) + halfTripleSum n (x 0) (x 1) (x 3)) =
      arcPolynomial n (x 2) (x 3) - arcPolynomial n (x 0) (x 1) := by
  refine eq_of_two_mul_eq ?_
  linear_combination (norm := ring_nf)
    (x 2 - x 1) * two_mul_halfTripleSum n (x 0) (x 1) (x 2) +
      (x 2 - x 1) * two_mul_halfTripleSum n (x 1) (x 2) (x 3) -
      (x 0 - x 3) * two_mul_halfTripleSum n (x 0) (x 2) (x 3) -
      (x 0 - x 3) * two_mul_halfTripleSum n (x 0) (x 1) (x 3) -
      sub_mul_tripleSum_snd_thd n (x 0) (x 1) (x 2) -
      sub_mul_tripleSum_fst_snd n (x 1) (x 2) (x 3) -
      sub_mul_tripleSum_fst_thd n (x 0) (x 2) (x 3) -
      sub_mul_tripleSum_fst_thd n (x 0) (x 1) (x 3) -
      arcPolynomial_comm n (x 1) (x 0) + arcPolynomial_comm n (x 2) (x 0) +
      arcPolynomial_comm n (x 3) (x 2) + arcPolynomial_comm n (x 3) (x 1)

/-- The first row of `η d + d η` on `1` in the first row vanishes. -/
lemma saddle_identity_first_fst :
    (x 0 - x 3) * (halfTripleSum n (x 0) (x 1) (x 2) + halfTripleSum n (x 0) (x 1) (x 3)) -
      (halfTripleSum n (x 0) (x 1) (x 2) + halfTripleSum n (x 1) (x 2) (x 3)) * (x 2 - x 3) =
      arcPolynomial n (x 0) (x 1) - arcPolynomial n (x 2) (x 1) := by
  refine eq_of_two_mul_eq ?_
  linear_combination (norm := ring_nf)
    (x 0 - x 2) * two_mul_halfTripleSum n (x 0) (x 1) (x 2) +
      (x 0 - x 3) * two_mul_halfTripleSum n (x 0) (x 1) (x 3) -
      (x 2 - x 3) * two_mul_halfTripleSum n (x 1) (x 2) (x 3) +
      sub_mul_tripleSum_fst_thd n (x 0) (x 1) (x 2) +
      sub_mul_tripleSum_fst_thd n (x 0) (x 1) (x 3) -
      sub_mul_tripleSum_snd_thd n (x 1) (x 2) (x 3)

/-- The second row of `η d + d η` on `1` in the first row vanishes. -/
lemma saddle_identity_first_snd :
    (x 0 - x 3) * (halfTripleSum n (x 0) (x 2) (x 3) + halfTripleSum n (x 1) (x 2) (x 3)) -
      (halfTripleSum n (x 0) (x 1) (x 2) + halfTripleSum n (x 1) (x 2) (x 3)) * (x 0 - x 1) =
      arcPolynomial n (x 2) (x 1) - arcPolynomial n (x 2) (x 3) := by
  refine eq_of_two_mul_eq ?_
  linear_combination (norm := ring_nf)
    (x 0 - x 3) * two_mul_halfTripleSum n (x 0) (x 2) (x 3) +
      (x 1 - x 3) * two_mul_halfTripleSum n (x 1) (x 2) (x 3) -
      (x 0 - x 1) * two_mul_halfTripleSum n (x 0) (x 1) (x 2) +
      sub_mul_tripleSum_fst_thd n (x 0) (x 2) (x 3) +
      sub_mul_tripleSum_fst_thd n (x 1) (x 2) (x 3) -
      sub_mul_tripleSum_fst_snd n (x 0) (x 1) (x 2) -
      2 * arcPolynomial_comm n (x 3) (x 2) + 2 * arcPolynomial_comm n (x 1) (x 2)

/-- The first row of `η d + d η` on `1` in the second row vanishes. -/
lemma saddle_identity_second_fst :
    (x 2 - x 1) * (halfTripleSum n (x 0) (x 1) (x 2) + halfTripleSum n (x 0) (x 1) (x 3)) -
      (halfTripleSum n (x 0) (x 2) (x 3) + halfTripleSum n (x 0) (x 1) (x 3)) * (x 2 - x 3) =
      arcPolynomial n (x 0) (x 3) - arcPolynomial n (x 0) (x 1) := by
  refine eq_of_two_mul_eq ?_
  linear_combination (norm := ring_nf)
    (x 2 - x 1) * two_mul_halfTripleSum n (x 0) (x 1) (x 2) +
      (x 3 - x 1) * two_mul_halfTripleSum n (x 0) (x 1) (x 3) -
      (x 2 - x 3) * two_mul_halfTripleSum n (x 0) (x 2) (x 3) -
      sub_mul_tripleSum_snd_thd n (x 0) (x 1) (x 2) -
      sub_mul_tripleSum_snd_thd n (x 0) (x 1) (x 3) -
      sub_mul_tripleSum_snd_thd n (x 0) (x 2) (x 3) -
      2 * arcPolynomial_comm n (x 1) (x 0) + 2 * arcPolynomial_comm n (x 3) (x 0)

/-- The second row of `η d + d η` on `1` in the second row vanishes. -/
lemma saddle_identity_second_snd :
    (x 2 - x 1) * (halfTripleSum n (x 0) (x 2) (x 3) + halfTripleSum n (x 1) (x 2) (x 3)) -
      (halfTripleSum n (x 0) (x 2) (x 3) + halfTripleSum n (x 0) (x 1) (x 3)) * (x 0 - x 1) =
      arcPolynomial n (x 2) (x 3) - arcPolynomial n (x 0) (x 3) := by
  refine eq_of_two_mul_eq ?_
  linear_combination (norm := ring_nf)
    (x 2 - x 0) * two_mul_halfTripleSum n (x 0) (x 2) (x 3) +
      (x 2 - x 1) * two_mul_halfTripleSum n (x 1) (x 2) (x 3) -
      (x 0 - x 1) * two_mul_halfTripleSum n (x 0) (x 1) (x 3) -
      sub_mul_tripleSum_fst_snd n (x 0) (x 2) (x 3) -
      sub_mul_tripleSum_fst_snd n (x 1) (x 2) (x 3) -
      sub_mul_tripleSum_fst_snd n (x 0) (x 1) (x 3)

end Identities

/-- The part of `η d + d η` in both rows on `1` vanishes. -/
lemma saddle_identity_none_both [Algebra ℚ R] (n : ℕ) (x : Fin 4 → R) :
    (halfTripleSum n (x 0) (x 1) (x 2) +
          halfTripleSum n (x 0) (x 1) (x 3)) * arcPolynomial n (x 2) (x 3) +
        (halfTripleSum n (x 0) (x 2) (x 3) +
          halfTripleSum n (x 1) (x 2) (x 3)) * arcPolynomial n (x 0) (x 1) =
      arcPolynomial n (x 0) (x 3) * (halfTripleSum n (x 0) (x 1) (x 2) +
          halfTripleSum n (x 1) (x 2) (x 3)) +
        arcPolynomial n (x 2) (x 1) * (halfTripleSum n (x 0) (x 2) (x 3) +
          halfTripleSum n (x 0) (x 1) (x 3)) := by
  let y : Fin 4 → MvPolynomial (Fin 4) ℚ := MvPolynomial.X
  suffices h : (halfTripleSum n (y 0) (y 1) (y 2) +
          halfTripleSum n (y 0) (y 1) (y 3)) * arcPolynomial n (y 2) (y 3) +
        (halfTripleSum n (y 0) (y 2) (y 3) +
          halfTripleSum n (y 1) (y 2) (y 3)) * arcPolynomial n (y 0) (y 1) =
      arcPolynomial n (y 0) (y 3) * (halfTripleSum n (y 0) (y 1) (y 2) +
          halfTripleSum n (y 1) (y 2) (y 3)) +
        arcPolynomial n (y 2) (y 1) * (halfTripleSum n (y 0) (y 2) (y 3) +
          halfTripleSum n (y 0) (y 1) (y 3)) by
    have h' := congrArg (MvPolynomial.aeval x) h
    simpa [y, halfTripleSum_eq, arcPolynomial, tripleSum, map_sum] using h'
  refine mul_left_cancel₀ (a := y 0 - y 3)
    (sub_ne_zero.2 fun h => absurd (MvPolynomial.X_injective h) (by decide)) ?_
  linear_combination
    arcPolynomial n (y 2) (y 3) * saddle_identity_first_fst n y +
      arcPolynomial n (y 0) (y 1) * saddle_identity_first_snd n y +
      arcPolynomial n (y 2) (y 1) * saddle_identity_both n y +
      (halfTripleSum n (y 0) (y 1) (y 2) +
        halfTripleSum n (y 1) (y 2) (y 3)) *
      (arcPolynomial_potential n (y 0) (y 2) (y 3) (y 1) -
        arcPolynomial_potential n (y 0) (y 2) (y 1) (y 3))

end Canon.LinkHomology.KhovanovRozansky
