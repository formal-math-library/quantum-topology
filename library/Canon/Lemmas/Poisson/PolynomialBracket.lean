/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.RingTheory.Poisson.DeformationQuantization
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Tactic.LinearCombination

/-!
# Poisson brackets on polynomial algebras from their values on the variables

A skew-symmetric table of polynomials `c i j` extends uniquely to a biderivation of the polynomial
algebra, and it is a Poisson bracket as soon as the Jacobi identity holds on the variables.

## Main results

* `PoissonAlgebra.exists_bracket_X_X`: the Poisson bracket with given values on the variables.
* `PoissonAlgebra.eq_of_bracket_X_X`: it is unique.
-/

open MvPolynomial

noncomputable section

namespace PoissonAlgebra

variable {R : Type*} [CommRing R] {σ : Type*}

/-- The derivation `q ↦ {p, q}` with values `-D j p` on the variables, for the derivations `D j`
with values `c j i`, as a linear map in `p`. -/
def polyBracket (c : σ → σ → MvPolynomial σ R) :
    MvPolynomial σ R →ₗ[R] MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  LinearMap.mk₂ R (fun p q => mkDerivation R (fun j => -(mkDerivation R (c j) p)) q)
    (fun p p' q => by
      have e : mkDerivation R (fun j => -(mkDerivation R (c j) (p + p'))) =
          mkDerivation R (fun j => -(mkDerivation R (c j) p)) +
            mkDerivation R (fun j => -(mkDerivation R (c j) p')) :=
        derivation_ext fun j => by simp [mkDerivation_X, add_comm]
      rw [e, Derivation.add_apply])
    (fun r p q => by
      have e : mkDerivation R (fun j => -(mkDerivation R (c j) (r • p))) =
          r • mkDerivation R (fun j => -(mkDerivation R (c j) p)) :=
        derivation_ext fun j => by simp [mkDerivation_X]
      rw [e, Derivation.smul_apply])
    (fun p q q' => map_add _ q q') fun r p q => Derivation.map_smul _ r q

variable {c : σ → σ → MvPolynomial σ R}

/-- The bracket with the table `c` as a derivation in its second argument. -/
theorem polyBracket_apply (p q : MvPolynomial σ R) :
    polyBracket c p q = mkDerivation R (fun j => -(mkDerivation R (c j) p)) q :=
  rfl

/-- The bracket is a derivation in the second argument. -/
theorem polyBracket_mul_right (p q q' : MvPolynomial σ R) :
    polyBracket c p (q * q') = q * polyBracket c p q' + q' * polyBracket c p q :=
  Derivation.leibniz _ q q'

/-- The bracket is a derivation in the first argument. -/
theorem polyBracket_mul_left (p p' q : MvPolynomial σ R) :
    polyBracket c (p * p') q = p * polyBracket c p' q + p' * polyBracket c p q := by
  have e : mkDerivation R (fun j => -(mkDerivation R (c j) (p * p'))) =
      p • mkDerivation R (fun j => -(mkDerivation R (c j) p')) +
        p' • mkDerivation R (fun j => -(mkDerivation R (c j) p)) :=
    derivation_ext fun j => by
      simp only [mkDerivation_X, Derivation.leibniz, Derivation.add_apply, Derivation.smul_apply,
        smul_eq_mul]
      ring
  simp only [polyBracket_apply, e, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]

/-- The values on the variables. -/
theorem polyBracket_X_X (hc : ∀ i j, c i j = -c j i) (i j : σ) :
    polyBracket c (X i) (X j) = c i j := by
  rw [polyBracket_apply, mkDerivation_X, mkDerivation_X, hc i j]

/-- Constants are central. -/
theorem polyBracket_C_left (r : R) (q : MvPolynomial σ R) : polyBracket c (C r) q = 0 := by
  have e : mkDerivation R (fun j => -(mkDerivation R (c j) (C r))) = 0 :=
    derivation_ext fun j => by simp [mkDerivation_X]
  rw [polyBracket_apply, e, Derivation.zero_apply]

/-- Constants are central. -/
theorem polyBracket_C_right (p : MvPolynomial σ R) (r : R) : polyBracket c p (C r) = 0 :=
  derivation_C _ r

/-- The bracket is skew-symmetric. -/
theorem polyBracket_swap (hc : ∀ i j, c i j = -c j i) (p q : MvPolynomial σ R) :
    polyBracket c p q = -polyBracket c q p := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [polyBracket_C_left, polyBracket_C_right, neg_zero]
  | add p p' hp hp' => simp only [map_add, LinearMap.add_apply, hp, hp', neg_add]
  | mul_X p i hp =>
    rw [polyBracket_mul_left, polyBracket_mul_right, hp]
    have hX : ∀ q, polyBracket c (X i) q = -polyBracket c q (X i) := fun q => by
      induction q using MvPolynomial.induction_on with
      | C r => rw [polyBracket_C_left, polyBracket_C_right, neg_zero]
      | add q q' hq hq' => simp only [map_add, LinearMap.add_apply, hq, hq', neg_add]
      | mul_X q j hq =>
        rw [polyBracket_mul_left, polyBracket_mul_right, hq, polyBracket_X_X hc,
          polyBracket_X_X hc, hc i j]
        ring
    rw [hX q]
    ring

/-- The Jacobi identity on the variables gives it everywhere. -/
theorem polyBracket_jacobi (hc : ∀ i j, c i j = -c j i)
    (hj : ∀ i j k, polyBracket c (X i) (c j k) =
      polyBracket c (c i j) (X k) + polyBracket c (X j) (c i k)) (p q r : MvPolynomial σ R) :
    polyBracket c p (polyBracket c q r) =
      polyBracket c (polyBracket c p q) r + polyBracket c q (polyBracket c p r) := by
  have h1 : ∀ i j r, polyBracket c (X i) (polyBracket c (X j) r) =
      polyBracket c (polyBracket c (X i) (X j)) r +
        polyBracket c (X j) (polyBracket c (X i) r) := by
    intro i j r
    induction r using MvPolynomial.induction_on with
    | C a => simp [polyBracket_C_right]
    | add r r' hr hr' =>
      simp only [map_add]
      linear_combination hr + hr'
    | mul_X r k hr =>
      have hk := hj i j k
      simp only [polyBracket_mul_right, map_add, polyBracket_X_X hc] at hr ⊢
      linear_combination (r : MvPolynomial σ R) * hk + (X k : MvPolynomial σ R) * hr
  have h2 : ∀ i q r, polyBracket c (X i) (polyBracket c q r) =
      polyBracket c (polyBracket c (X i) q) r +
        polyBracket c q (polyBracket c (X i) r) := by
    intro i q
    induction q using MvPolynomial.induction_on with
    | C a => simp [polyBracket_C_left, polyBracket_C_right]
    | add q q' hq hq' =>
      intro r
      simp only [map_add, LinearMap.add_apply]
      linear_combination hq r + hq' r
    | mul_X q j hq =>
      intro r
      simp only [polyBracket_mul_left, polyBracket_mul_right, map_add, LinearMap.add_apply]
      linear_combination (q : MvPolynomial σ R) * h1 i j r + (X j : MvPolynomial σ R) * hq r
  induction p using MvPolynomial.induction_on generalizing q r with
  | C a => simp [polyBracket_C_left]
  | add p p' hp hp' =>
    simp only [map_add, LinearMap.add_apply]
    linear_combination hp q r + hp' q r
  | mul_X p i hp =>
    simp only [polyBracket_mul_left, polyBracket_mul_right, map_add, LinearMap.add_apply]
    rw [polyBracket_swap hc q p, polyBracket_swap hc q (X i)]
    linear_combination (p : MvPolynomial σ R) * h2 i q r + (X i : MvPolynomial σ R) * hp q r

/-- **The Poisson bracket with given values on the variables.** -/
theorem exists_bracket_X_X (c : σ → σ → MvPolynomial σ R) (hc₀ : ∀ i, c i i = 0)
    (hc : ∀ i j, c i j = -c j i)
    (hj : ∀ i j k, polyBracket c (X i) (c j k) =
      polyBracket c (c i j) (X k) + polyBracket c (X j) (c i k)) :
    ∃ P : PoissonAlgebra R (MvPolynomial σ R), P.bracket = polyBracket c ∧
      ∀ i j, P.bracket (X i) (X j) = c i j := by
  refine ⟨⟨polyBracket c, fun p => ?_, polyBracket_jacobi hc hj, fun p q r => ?_⟩, rfl,
    polyBracket_X_X hc⟩
  · induction p using MvPolynomial.induction_on with
    | C a => exact polyBracket_C_right _ a
    | add p p' hp hp' =>
      simp only [map_add, LinearMap.add_apply, hp, hp', polyBracket_swap hc p' p]
      ring
    | mul_X p i hp =>
      simp only [polyBracket_mul_left, polyBracket_mul_right, polyBracket_swap hc (X i) p, hp,
        polyBracket_X_X hc, hc₀]
      ring
  · rw [polyBracket_mul_right]
    ring

/-- A Poisson bracket of a polynomial algebra is determined by its values on the variables. -/
theorem eq_of_bracket_X_X {P P' : PoissonAlgebra R (MvPolynomial σ R)}
    (h : ∀ i j, P.bracket (X i) (X j) = P'.bracket (X i) (X j)) : P = P' := by
  have hC : ∀ (Q : PoissonAlgebra R (MvPolynomial σ R)) p a, Q.bracket p (C a) = 0 := by
    intro Q p a
    have h1 := Q.leibniz p 1 1
    simp only [mul_one, one_mul] at h1
    rw [show (C a : MvPolynomial σ R) = a • 1 by rw [smul_eq_C_mul, mul_one], map_smul,
      (add_eq_left.1 h1.symm), smul_zero]
  have hswap : ∀ (Q : PoissonAlgebra R (MvPolynomial σ R)) p q,
      Q.bracket p q = -Q.bracket q p := by
    intro Q p q
    have h1 := Q.bracket_self (p + q)
    simp only [map_add, LinearMap.add_apply, Q.bracket_self, zero_add, add_zero] at h1
    exact eq_neg_of_add_eq_zero_right h1
  have hr : ∀ p, (∀ j, P.bracket p (X j) = P'.bracket p (X j)) →
      ∀ q, P.bracket p q = P'.bracket p q := by
    intro p hp q
    induction q using MvPolynomial.induction_on with
    | C a => rw [hC, hC]
    | add q q' hq hq' => rw [map_add, map_add, hq, hq']
    | mul_X q j hq => rw [P.leibniz, P'.leibniz, hq, hp]
  have h' : P.bracket = P'.bracket := LinearMap.ext fun p => LinearMap.ext <| hr p fun j => by
    rw [hswap P, hswap P', hr (X j) (h j) p]
  cases P
  cases P'
  cases h'
  rfl

end PoissonAlgebra
