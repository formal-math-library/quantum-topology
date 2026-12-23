import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Linear polynomials of characters

The characters of a split torus give linear polynomials. The polynomials are graded such that the
variables have degree two.

## Main definitions

* `StatementNotions.WebsterWilliamson.Edge.linearForm`: the linear polynomial of a character.
* `StatementNotions.WebsterWilliamson.Edge.evenPolynomials`: the polynomials of a degree.
-/

open MvPolynomial

noncomputable section

namespace StatementNotions.WebsterWilliamson.Edge

variable {κ : Type} {R : Type} [CommRing R]

section LinearForm

variable [Fintype κ]

variable (R) in
/-- The linear polynomial of a character. -/
def linearForm (χ : κ → ℤ) : MvPolynomial κ R := ∑ l, C (χ l : R) * X l

theorem eval_linearForm (χ : κ → ℤ) (x : κ → R) :
    eval x (linearForm R χ) = ∑ l, (χ l : R) * x l := by
  simp [linearForm]

theorem linearForm_ne_zero [CharZero R] {χ : κ → ℤ} (hχ : χ ≠ 0) : linearForm R χ ≠ 0 := by
  classical
  intro h
  refine hχ (funext fun l ↦ ?_)
  have := eval_linearForm (R := R) χ (Pi.single l 1)
  simpa [h, Pi.single_apply] using this.symm

end LinearForm

variable (κ R) in
/-- The polynomials of a degree, where the variables have degree `2`. -/
abbrev evenPolynomials (a : ℤ) : Submodule R (MvPolynomial κ R) :=
  weightedHomogeneousSubmodule R (fun _ : κ ↦ (2 : ℤ)) a

theorem weight_two (d : κ →₀ ℕ) : Finsupp.weight (fun _ : κ ↦ (2 : ℤ)) d = 2 * d.degree := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree_apply, Finset.mul_sum, mul_comm]

theorem evenPolynomials_two_mul (n : ℕ) :
    evenPolynomials κ R (2 * n) = homogeneousSubmodule κ R n := by
  ext p
  refine forall₂_congr fun d _ ↦ ?_
  rw [weight_two, mul_right_inj' two_ne_zero, Nat.cast_inj, Finsupp.degree_eq_weight_one]
  rfl

theorem evenPolynomials_eq_bot {a : ℤ} (ha : a < 0) : evenPolynomials κ R a = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun p hp ↦ ?_
  ext d
  rw [coeff_zero]
  by_contra h
  have := hp h
  rw [weight_two] at this
  lia

theorem linearForm_mul_mem [Fintype κ] {a b : ℤ} (h : a + 2 = b) (χ : κ → ℤ) {p : MvPolynomial κ R}
    (hp : p ∈ evenPolynomials κ R a) : linearForm R χ * p ∈ evenPolynomials κ R b := by
  have : IsWeightedHomogeneous (fun _ : κ ↦ (2 : ℤ)) (linearForm R χ) 2 :=
    Submodule.sum_mem (weightedHomogeneousSubmodule R (fun _ : κ ↦ (2 : ℤ)) 2) fun l _ ↦
      zero_add (2 : ℤ) ▸ (isWeightedHomogeneous_C _ _).mul (isWeightedHomogeneous_X R _ l)
  exact h ▸ add_comm a 2 ▸ this.mul hp

end StatementNotions.WebsterWilliamson.Edge
