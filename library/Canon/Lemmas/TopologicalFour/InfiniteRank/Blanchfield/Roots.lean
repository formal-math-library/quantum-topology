/-
The primes of Laurent polynomials at the roots on the circle.
-/
import Canon.Lemmas.TopologicalFour.InfiniteRank.Base.CircleEval
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.Adjoint
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.Prime

/-!
# The primes at the roots on the circle

In the complex group algebra of the infinite cyclic group the element `t - exp (i θ)` is the prime
at the root `exp (i θ)`, and it divides the conjugate of whatever it divides.  The polynomial
`t - 1 + t⁻¹` is self-conjugate and the product of two such primes that do not divide each other.

## Main results

* `TopologicalFour.InfiniteRank.rootPrime_dvd_iff`: divisibility is vanishing at the root.
* `TopologicalFour.InfiniteRank.exists_prime_factors`: the factors of `t - 1 + t⁻¹`.
-/

open GroupRing MonoidAlgebra

noncomputable section

namespace TopologicalFour.InfiniteRank

/-- The linear polynomial `t - exp (i θ)`. -/
def rootPrime (θ : ℝ) : MonoidAlgebra ℂ (Multiplicative ℤ) :=
  single (Multiplicative.ofAdd 1) 1 - single 1 (Complex.exp (θ * Complex.I))

/-- The linear polynomial vanishes at its root. -/
theorem circleEval_rootPrime (θ φ : ℝ) :
    circleEval φ (rootPrime θ) = Complex.exp (φ * Complex.I) - Complex.exp (θ * Complex.I) := by
  simp [rootPrime, circleEval_single]

/-- The linear polynomial divides every monomial minus its value at the root. -/
theorem rootPrime_dvd_single_sub (θ : ℝ) (k : Multiplicative ℤ) (c : ℂ) :
    rootPrime θ ∣ single k c - single 1 (circleEval θ (single k c)) := by
  suffices h : ∀ n : ℤ, rootPrime θ ∣
      single (Multiplicative.ofAdd n) 1 - single 1 (Complex.exp ((n : ℂ) * θ * Complex.I)) by
    have := (h k.toAdd).mul_left (single 1 c)
    simpa [mul_sub, circleEval_single] using this
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    convert (ih.mul_left (single (Multiplicative.ofAdd 1) 1)).add
      ((dvd_refl (rootPrime θ)).mul_left (single 1 (Complex.exp ((n : ℂ) * θ * Complex.I))))
      using 1
    simp only [rootPrime, mul_sub, single_mul_single, mul_one, one_mul, ← ofAdd_add,
      ← Complex.exp_add, Int.cast_add, Int.cast_one, Int.cast_natCast, add_mul, add_comm (1 : ℤ)]
    ring_nf
  | pred n ih =>
    convert (ih.mul_left (single (Multiplicative.ofAdd (-1)) 1)).sub
      ((dvd_refl (rootPrime θ)).mul_left (single (Multiplicative.ofAdd (-1))
        (Complex.exp (((-(n : ℤ) - 1 : ℤ) : ℂ) * θ * Complex.I)))) using 1
    simp only [rootPrime, mul_sub, single_mul_single, mul_one, one_mul, ← ofAdd_add,
      ← Complex.exp_add, ← ofAdd_zero, neg_add_cancel]
    push_cast
    ring_nf

/-- The linear polynomial divides every element minus its value at the root. -/
theorem rootPrime_dvd_sub (θ : ℝ) (x : MonoidAlgebra ℂ (Multiplicative ℤ)) :
    rootPrime θ ∣ x - single 1 (circleEval θ x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    convert hf.add hg using 1
    rw [map_add, MonoidAlgebra.single_add]
    abel
  | single k c => exact rootPrime_dvd_single_sub θ k c

/-- Divisibility by the linear polynomial is vanishing at the root. -/
theorem rootPrime_dvd_iff (θ : ℝ) (x : MonoidAlgebra ℂ (Multiplicative ℤ)) :
    rootPrime θ ∣ x ↔ circleEval θ x = 0 :=
  ⟨fun ⟨y, hy⟩ => by rw [hy, map_mul, circleEval_rootPrime, sub_self, zero_mul],
    fun hx => by simpa [hx] using rootPrime_dvd_sub θ x⟩

/-- The linear polynomial is prime. -/
theorem prime_rootPrime (θ : ℝ) : Prime (rootPrime θ) := by
  refine ⟨fun h => ?_, fun h => ?_, fun x y h => ?_⟩
  · have := congrArg (fun x => x.coeff (Multiplicative.ofAdd 1)) h
    simp [rootPrime] at this
  · have := h.map (circleEval θ)
    simp [circleEval_rootPrime] at this
  · simpa only [rootPrime_dvd_iff, map_mul, mul_eq_zero] using h

/-- The value of the conjugate at a point of the circle is the conjugate value. -/
theorem circleEval_adjointElement (θ : ℝ) (x : MonoidAlgebra ℂ (Multiplicative ℤ)) :
    circleEval θ (adjointElement x) = starRingEnd ℂ (circleEval θ x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [adjointElement_add, hf, hg]
  | single k c => simp [circleEval_single, ← Complex.exp_conj]

/-- The prime at a root divides the conjugate of what it divides. -/
theorem rootPrime_dvd_adjointElement {θ : ℝ} {x : MonoidAlgebra ℂ (Multiplicative ℤ)}
    (h : rootPrime θ ∣ x) : rootPrime θ ∣ adjointElement x := by
  rw [rootPrime_dvd_iff] at h ⊢
  rw [circleEval_adjointElement, h, map_zero]

/-- **The factors of `t - 1 + t⁻¹`**: two primes, each dividing its conjugate, the second not
dividing the first, with self-conjugate product. -/
theorem exists_prime_factors :
    ∃ q q' : MonoidAlgebra ℂ (Multiplicative ℤ), Prime q ∧ Prime q' ∧ ¬ q' ∣ q ∧
      q ∣ adjointElement q ∧ q' ∣ adjointElement q' ∧ adjointElement (q * q') = q * q' ∧
      q * q' = single (Multiplicative.ofAdd 1) 1 - 1 + single (Multiplicative.ofAdd (-1)) 1 := by
  set u : MonoidAlgebra ℂ (Multiplicative ℤ) := single (Multiplicative.ofAdd (-1)) 1
  have hu : IsUnit u := IsUnit.of_mul_eq_one (single (Multiplicative.ofAdd 1) 1)
    (by simp [u, single_mul_single, one_def])
  have hassoc : Associated (rootPrime (-(Real.pi / 3))) (rootPrime (-(Real.pi / 3)) * u) :=
    (associated_mul_unit_right _ u hu)
  have hsum : Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) +
      Complex.exp ((-(Real.pi / 3) : ℝ) * Complex.I) = 1 := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three]
    push_cast
    ring
  have hprod : Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) *
      Complex.exp ((-(Real.pi / 3) : ℝ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hpq : rootPrime (Real.pi / 3) * (rootPrime (-(Real.pi / 3)) * u) =
      single (Multiplicative.ofAdd 1) 1 - 1 + single (Multiplicative.ofAdd (-1)) 1 := by
    have h : single (Multiplicative.ofAdd (1 : ℤ)) (1 : ℂ) * u = 1 := by
      simp [u, single_mul_single, one_def]
    have hs : ∀ a b : ℂ, single (1 : Multiplicative ℤ) (a + b) = single 1 a + single 1 b :=
      fun a b => MonoidAlgebra.single_add _ a b
    rw [rootPrime, rootPrime]
    calc _ = single (Multiplicative.ofAdd (1 : ℤ)) (1 : ℂ) * (single (Multiplicative.ofAdd 1) 1 * u)
          - single 1 (Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) +
              Complex.exp ((-(Real.pi / 3) : ℝ) * Complex.I)) *
            (single (Multiplicative.ofAdd 1) 1 * u) +
          single 1 (Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) *
            Complex.exp ((-(Real.pi / 3) : ℝ) * Complex.I)) * u := by
          rw [hs, show ∀ a b : ℂ, single (1 : Multiplicative ℤ) (a * b) = single 1 a * single 1 b
            from fun a b => by simp]
          ring
      _ = _ := by rw [h, hsum, hprod, ← one_def]; ring
  refine ⟨_, _, prime_rootPrime _, hassoc.prime (prime_rootPrime _), fun hd => ?_,
    rootPrime_dvd_adjointElement dvd_rfl,
    hassoc.dvd_iff_dvd_left.1 (rootPrime_dvd_adjointElement (dvd_mul_right _ _)), ?_, hpq⟩
  · rw [← hassoc.dvd_iff_dvd_left, rootPrime_dvd_iff, circleEval_rootPrime, sub_eq_zero] at hd
    have h := congrArg Complex.im hd
    rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
      Real.sin_pi_div_three] at h
    linarith [Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)]
  · rw [hpq, adjointElement_add, adjointElement_sub, adjointElement_one, adjointElement_single,
      adjointElement_single, ← ofAdd_neg, ← ofAdd_neg, neg_neg, map_one]
    ring

end TopologicalFour.InfiniteRank

end
