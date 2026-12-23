import Canon.Other.Proofs.Lemmas.Algebra.Biquadratic
import Canon.Other.Proofs.Lemmas.CharacterVariety.PretzelTwoThree.Chebyshev
import Canon.Other.Proofs.Lemmas.CharacterVariety.PretzelTwoThree.Resultant
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The non-abelian factor of the `(-2, 3, 2n + 1)` pretzel knots is irreducible

With `u = S (n - 2)` in `ℂ[y]` the plane model `a + b x ^ 2 + u x ^ 4` is
irreducible in `ℂ[y][x]` for `2 ≤ |n - 1|` and `3 ∤ 2 n + 1`: the discriminant is a non-zero
square times `u ^ 2 + 4`, no square as `u` is not constant, and `a u` is no square, as the roots
of `u` are simple and `a` is not zero at them.

## Main results

* `Canon.PretzelTwoThree.irreducible_curve`
-/

noncomputable section

open Polynomial Polynomial.Chebyshev

namespace Canon.PretzelTwoThree

/-- At the variable the Chebyshev polynomials over `R[X]` take themselves as values. -/
theorem eval_X_S {R : Type*} [CommRing R] (k : ℤ) : (S R[X] k).eval X = S R k := by
  rw [← map_S (Polynomial.C : R →+* R[X]), eval_map, eval₂_C_X]

/-- The relation of two neighbouring Chebyshev values. -/
theorem sq_sub_mul_add_sq (n : ℤ) :
    S ℂ (n - 1) ^ 2 - X * S ℂ (n - 1) * S ℂ (n - 2) + S ℂ (n - 2) ^ 2 = 1 := by
  simpa [eval_X_S] using sq_add_sq_sub_eq_one n (X : ℂ[X])

/-- The polynomial `S (n - 2)` is not constant. -/
theorem natDegree_S_sub_two_ne_zero {n : ℤ} (hn : 2 ≤ |n - 1|) :
    (S ℂ (n - 2)).natDegree ≠ 0 := by
  have key : ∀ m : ℕ, m ≠ 0 → (S ℂ m).natDegree ≠ 0 := fun m hm h => hm <| by
    have := le_natDegree_of_ne_zero (p := S ℂ m) (n := m)
      (by rw [(natDegree_S_natCast_le m).2]; exact one_ne_zero)
    omega
  rcases le_abs'.1 hn with h | h
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = -n := ⟨(-n).toNat, by omega⟩
    rw [show n - 2 = -(m : ℤ) - 2 by omega, S_neg_sub_two, natDegree_neg]
    exact key m (by omega)
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = n - 2 := ⟨(n - 2).toNat, by omega⟩
    rw [← hm]
    exact key m (by omega)

theorem not_isSquare_sq_add_four {n : ℤ} (hn : 2 ≤ |n - 1|) :
    ¬IsSquare (S ℂ (n - 2) ^ 2 + 4) := by
  rintro ⟨t, ht⟩
  set u := S ℂ (n - 2)
  have h4 : (t - u) * (t + u) = C (4 : ℂ) := by rw [map_ofNat]; linear_combination -ht
  have hunit : IsUnit ((t - u) * (t + u)) := h4 ▸ isUnit_C.2 (isUnit_iff_ne_zero.2 (by norm_num))
  obtain ⟨h₁, h₂⟩ := IsUnit.mul_iff.1 hunit
  have hd := natDegree_add_le (t + u) (-(t - u))
  rw [natDegree_neg, natDegree_eq_zero_of_isUnit h₁, natDegree_eq_zero_of_isUnit h₂,
    show t + u + -(t - u) = C (2 : ℂ) * u by rw [map_ofNat]; ring,
    natDegree_C_mul two_ne_zero] at hd
  exact natDegree_S_sub_two_ne_zero hn (show u.natDegree = 0 by omega)

theorem discriminantRoot_ne_zero {n : ℤ} (h3 : ¬(3 : ℤ) ∣ 2 * n + 1) :
    discriminantRoot (S ℂ (n - 1)) (S ℂ (n - 2)) X ≠ 0 := fun h => by
  have he := congrArg (eval 1) h
  simp [discriminantRoot] at he
  exact eval_S_ne_zero_of_sq_eq_one (R := ℂ) (k := n - 2) (by omega) (one_pow 2) (by
    exact he)

theorem eval_constantForm_ne_zero {n : ℤ} (h3 : ¬(3 : ℤ) ∣ 2 * n + 1) {y : ℂ}
    (hy : (S ℂ (n - 2)).eval y = 0) :
    (constantForm (S ℂ (n - 1)) (S ℂ (n - 2)) X).eval y ≠ 0 := by
  have hv : (S ℂ (n - 1)).eval y ^ 2 = 1 := by
    simpa [hy] using congrArg (eval y) (sq_sub_mul_add_sq n)
  have hne : ∀ e : ℂ, e ^ 2 = 1 → y ≠ e := fun e he h =>
    eval_S_ne_zero_of_sq_eq_one (R := ℂ) (k := n - 2) (by omega) he (h ▸ hy)
  rw [show (constantForm (S ℂ (n - 1)) (S ℂ (n - 2)) X).eval y =
      constantForm ((S ℂ (n - 1)).eval y) ((S ℂ (n - 2)).eval y) y by simp [constantForm], hy]
  intro h
  have h' : (1 + y) ^ 2 * (1 - y) = 0 := by
    simp only [constantForm] at h
    linear_combination -(S ℂ (n - 1)).eval y * h -
      (1 + y) ^ 2 * (1 - y) * ((S ℂ (n - 1)).eval y ^ 2 + 1) * hv
  rcases mul_eq_zero.1 h' with h₁ | h₁
  · exact hne (-1) (by norm_num) (by linear_combination (pow_eq_zero_iff two_ne_zero).1 h₁)
  · exact hne 1 (by norm_num) (by linear_combination -h₁)

theorem isRelPrime_constantForm {n : ℤ} (h3 : ¬(3 : ℤ) ∣ 2 * n + 1) :
    IsRelPrime (constantForm (S ℂ (n - 1)) (S ℂ (n - 2)) X) (S ℂ (n - 2)) := fun d ha hu => by
  by_contra hd
  have hu0 : S ℂ (n - 2) ≠ 0 := fun h => by
    refine eval_S_ne_zero_of_sq_eq_one (R := ℂ) (k := n - 2) (by omega) (one_pow 2) ?_
    rw [h, eval_zero]
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root d fun h0 =>
    hd (Polynomial.isUnit_iff_degree_eq_zero.2 h0)
  exact eval_constantForm_ne_zero h3 (eval_eq_zero_of_dvd_of_eval_eq_zero hu hy)
    (eval_eq_zero_of_dvd_of_eval_eq_zero ha hy)

theorem not_isSquare_mul {n : ℤ} (hn : 2 ≤ |n - 1|) (h3 : ¬(3 : ℤ) ∣ 2 * n + 1) :
    ¬IsSquare (constantForm (S ℂ (n - 1)) (S ℂ (n - 2)) X * S ℂ (n - 2)) := by
  rintro ⟨w, hw⟩
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (S ℂ (n - 2)) fun h =>
    natDegree_S_sub_two_ne_zero hn (natDegree_eq_zero_iff_degree_le_zero.2 h.le)
  have hwy : w.eval y = 0 := by
    simpa [IsRoot.def.1 hy] using congrArg (eval y) hw
  have hd := congrArg (fun p => (derivative p).eval y) hw
  simp [IsRoot.def.1 hy, hwy] at hd
  rcases hd with h | h
  · exact eval_constantForm_ne_zero h3 hy h
  · exact eval_derivative_S_ne_zero (k := n - 2) (by
      rcases le_abs'.1 hn with h | h <;> omega) hy h

/-- The plane model of the non-abelian characters in `ℂ[y][x]`. -/
def curve (n : ℤ) : ℂ[X][X] := planeModel n X (C X)

theorem curve_eq (n : ℤ) :
    curve n = C (constantForm (S ℂ (n - 1)) (S ℂ (n - 2)) X) +
      C (squareForm (S ℂ (n - 1)) (S ℂ (n - 2)) X) * X ^ 2 + C (S ℂ (n - 2)) * X ^ 4 := by
  have h : ∀ k, (S ℂ[X][X] k).eval (C X) = C (S ℂ k) := fun k => by
    rw [← map_eval_S, eval_X_S]
  simp [curve, planeModel, h, constantForm, squareForm, map_ofNat]

/-- The non-abelian factor is irreducible. -/
theorem irreducible_curve {n : ℤ} (hn : 2 ≤ |n - 1|) (h3 : ¬(3 : ℤ) ∣ 2 * n + 1) :
    Irreducible (curve n) := by
  rw [curve_eq]
  have hu0 : S ℂ (n - 2) ≠ 0 := fun h =>
    natDegree_S_sub_two_ne_zero hn (by rw [h, natDegree_zero])
  refine irreducible_biquadratic hu0 (isRelPrime_constantForm h3) (fun h => ?_)
    (not_isSquare_mul hn h3)
  have hd := squareForm_sq_sub (S ℂ (n - 1)) (S ℂ (n - 2)) X (sq_sub_mul_add_sq n)
  rw [mul_right_comm] at h
  rw [hd] at h
  obtain ⟨t, ht⟩ := h
  have hR := discriminantRoot_ne_zero (n := n) h3
  obtain ⟨s, rfl⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).1
    (show discriminantRoot (S ℂ (n - 1)) (S ℂ (n - 2)) X ^ 2 ∣ t ^ 2 from
      ⟨S ℂ (n - 2) ^ 2 + 4, by rw [sq t, ← ht]⟩)
  exact not_isSquare_sq_add_four hn
    ⟨s, mul_left_cancel₀ (pow_ne_zero 2 hR) (by linear_combination ht)⟩

end Canon.PretzelTwoThree

end
