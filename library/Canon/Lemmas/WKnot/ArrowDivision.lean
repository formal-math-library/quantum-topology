import Canon.Lemmas.WKnot.WeightWheel
import Canon.Lemmas.WKnot.ArrowAlgebra
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Multiples of the arrow

An element of the graded completion of the space of arrow diagrams is a multiple of the
arrow exactly when the weights of its terms vanish at `X 0 = 0`.
-/

namespace WKnot

namespace ArrowSpace



/-- The substitution `X 0 = 0` in polynomials. -/
noncomputable def killArrow : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ :=
  MvPolynomial.aeval fun i : ℕ => if i = 0 then (0 : MvPolynomial ℕ ℚ) else MvPolynomial.X i

theorem killArrow_X_zero : killArrow (MvPolynomial.X 0) = 0 := by
  rw [killArrow, MvPolynomial.aeval_X, if_pos rfl]

theorem killArrow_X_succ (i : ℕ) : killArrow (MvPolynomial.X (i + 1)) = MvPolynomial.X (i + 1) := by
  rw [killArrow, MvPolynomial.aeval_X, if_neg (Nat.succ_ne_zero i)]

/-- The variable `X 0` divides the difference of a polynomial and its value at `X 0 = 0`. -/
theorem X_zero_dvd_sub_killArrow (p : MvPolynomial ℕ ℚ) :
    (MvPolynomial.X 0 : MvPolynomial ℕ ℚ) ∣ p - killArrow p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, sub_self]
    exact dvd_zero _
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p n hp =>
    rw [map_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [killArrow_X_zero, mul_zero, sub_zero]
      exact dvd_mul_left _ _
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [killArrow_X_succ, ← sub_mul]
      exact Dvd.dvd.mul_right hp _

/-- A polynomial that vanishes at `X 0 = 0` is a multiple of `X 0`. -/
theorem X_zero_dvd_of_killArrow_eq_zero {p : MvPolynomial ℕ ℚ} (h : killArrow p = 0) :
    (MvPolynomial.X 0 : MvPolynomial ℕ ℚ) ∣ p := by
  have h1 := X_zero_dvd_sub_killArrow p
  rwa [h, sub_zero] at h1

/-- The quotient by `X 0` of a polynomial that is homogeneous of degree `n`, the variable `X i`
having degree `i + 1`, has only monomials of degree `n - 1`. -/
theorem weight_add_one_eq_of_coeff_ne_zero {q : MvPolynomial ℕ ℚ} {n : ℕ}
    (h : MvPolynomial.IsWeightedHomogeneous (fun i : ℕ => i + 1) (MvPolynomial.X 0 * q) n)
    {d : ℕ →₀ ℕ} (hd : MvPolynomial.coeff d q ≠ 0) :
    Finsupp.weight (fun i : ℕ => i + 1) d + 1 = n := by
  have h1 : MvPolynomial.coeff (d + Finsupp.single 0 1) (MvPolynomial.X 0 * q) ≠ 0 := by
    rwa [mul_comm, MvPolynomial.coeff_mul_X]
  have h2 := h h1
  rw [map_add, Finsupp.weight_single] at h2
  simpa using h2

namespace Completion

/-- The weights of the terms of a multiple of the arrow vanish at `X 0 = 0`. -/
theorem killArrow_weightSystem_arrow_mul (u : Completion) (m : ℕ) :
    killArrow (weightSystem ((arrow * u) m : ArrowSpace)) = 0 := by
  have hmul : (((arrow * u) m : degreePart m) : ArrowSpace) =
      ∑ p ∈ Finset.antidiagonal m, (arrow p.1 : ArrowSpace) * (u p.2 : ArrowSpace) :=
    Completion.coe_mul_apply arrow u m
  rw [hmul, map_sum, map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [map_mul, map_mul, coe_arrow_apply]
  split_ifs with h
  · rw [weightSystem_arrowClass, killArrow_X_zero, zero_mul]
  · rw [map_zero, map_zero, zero_mul]

/-- An element whose terms have weights vanishing at `X 0 = 0` is a multiple of the
arrow. -/
theorem exists_eq_arrow_mul {b : Completion}
    (h : ∀ m, killArrow (weightSystem (b m : ArrowSpace)) = 0) :
    ∃ u : Completion, b = arrow * u := by
  have h0 : b 0 = 0 := by
    obtain ⟨q, hq⟩ := X_zero_dvd_of_killArrow_eq_zero (h 0)
    have hw := isWeightedHomogeneous_weightSystem (b 0).2
    rw [hq] at hw
    have hq0 : q = 0 := by
      by_contra hne
      obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hne
      exact Nat.succ_ne_zero _ (weight_add_one_eq_of_coeff_ne_zero hw hd)
    rw [hq0, mul_zero] at hq
    exact Subtype.ext (weightSystem_injective (hq.trans (map_zero _).symm))
  have hs : ∀ m, ∃ y : degreePart m, (b (m + 1) : ArrowSpace) = arrowClass * (y : ArrowSpace) := by
    intro m
    obtain ⟨q, hq⟩ := X_zero_dvd_of_killArrow_eq_zero (h (m + 1))
    have hw := isWeightedHomogeneous_weightSystem (b (m + 1)).2
    rw [hq] at hw
    obtain ⟨y, hy⟩ := weightSystem_surjective q
    have hqm : MvPolynomial.IsWeightedHomogeneous (fun i : ℕ => i + 1) (weightSystem y) m := by
      rw [hy]
      intro d hd
      exact Nat.succ_injective (weight_add_one_eq_of_coeff_ne_zero hw hd)
    refine ⟨⟨y, mem_degreePart_of_isWeightedHomogeneous hqm⟩, weightSystem_injective ?_⟩
    rw [hq, map_mul, weightSystem_arrowClass, hy]
  choose u' hu' using hs
  obtain ⟨u, hu⟩ : ∃ u : Completion, ∀ m,
      (b (m + 1) : ArrowSpace) = arrowClass * (u m : ArrowSpace) := ⟨u', hu'⟩
  refine ⟨u, Completion.ext fun m => Subtype.ext ?_⟩
  have hmul : (((arrow * u) m : degreePart m) : ArrowSpace) =
      ∑ p ∈ Finset.antidiagonal m, (arrow p.1 : ArrowSpace) * (u p.2 : ArrowSpace) :=
    Completion.coe_mul_apply arrow u m
  rw [hmul]
  cases m with
  | zero =>
    rw [h0, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coe_arrow_apply,
      if_neg (by decide), zero_mul]
    rfl
  | succ m =>
    rw [Finset.sum_eq_single (1, m)]
    · rw [coe_arrow_apply, if_pos rfl]
      exact hu m
    · intro p hp hne
      rw [coe_arrow_apply, if_neg, zero_mul]
      intro h1
      apply hne
      have h2 := Finset.mem_antidiagonal.1 hp
      exact Prod.ext h1 (by omega)
    · intro hn
      exact absurd (Finset.mem_antidiagonal.2 (by omega)) hn

end Completion

end ArrowSpace

end WKnot
