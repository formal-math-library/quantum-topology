/-
Small values of the elements `Q^ev(n)` and `Q(n, δ)` of the Cartan part.
-/
import Canon.QuantumGroup.CartanQ
import Mathlib.Tactic.NormNum

/-!
# Small values of `Q^ev(n)` and `Q(n, δ)`

* `HabiroLe.cartanQEv_zero`: `Q^ev(0) = 1`.
* `HabiroLe.cartanQEv_unit`: `Q^ev(e_j) = (1 - K_j ^ 2) / (1 - q_j)`.
* `HabiroLe.cartanQ_zero`: `Q(0, δ) = K^δ`.
* `HabiroLe.cartanQ_zero_unit`: `Q(0, e_j) = K_j`.
-/

namespace HabiroLe

open AddMonoidAlgebra

variable (k : Type*) [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Q^ev(0) = 1`. -/
theorem cartanQEv_zero (d : ι → ℕ) : cartanQEv k d 0 = 1 := by
  simp [cartanQEv, one_def]

/-- `Q^ev(e_j) = (1 - K_j ^ 2) / (1 - q_j)` with `q_j = v ^ (2 d_j)`. -/
theorem cartanQEv_unit (d : ι → ℕ) (j : ι) :
    cartanQEv k d (Pi.single j 1) =
      (1 - single (Pi.single j 2) 1) * single 0 (1 - (RatFunc.X : RatFunc k) ^ (2 * d j))⁻¹ := by
  unfold cartanQEv
  rw [Finset.prod_eq_single j]
  · rw [Pi.single_eq_same, show ⌊((1 : ℕ) : ℚ) / 2⌋ = 0 by norm_num [Int.floor_eq_iff],
      show ⌊(((1 : ℕ) : ℚ) - 1) / 2⌋ = 0 by norm_num]
    simp [← one_def]
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij, one_def]
  · simp

/-- `Q(0, δ) = K^δ`, the monomial with exponent vector `δ`. -/
theorem cartanQ_zero (d : ι → ℕ) (δ : ι → Fin 2) :
    cartanQ k d 0 δ = single (fun j => ((δ j : ℕ) : ℤ)) (1 : RatFunc k) := by
  have h1 : ∀ j, single (Pi.single j 1) (1 : RatFunc k) ^ (δ j : ℕ) =
      single ((δ j : ℕ) • (Pi.single j 1 : ι → ℤ)) (1 : RatFunc k) := fun j => by
    rw [single_pow, one_pow]
  have h2 : ∀ s : Finset ι,
      ∏ j ∈ s, single ((δ j : ℕ) • (Pi.single j 1 : ι → ℤ)) (1 : RatFunc k) =
        single (∑ j ∈ s, (δ j : ℕ) • (Pi.single j 1 : ι → ℤ)) (1 : RatFunc k) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp [one_def]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, single_mul_single, one_mul]
  rw [cartanQ, cartanQEv_zero, one_mul, Finset.prod_congr rfl fun j _ => h1 j, h2]
  congr 1
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

/-- `Q(0, e_j) = K_j`. -/
theorem cartanQ_zero_unit (d : ι → ℕ) (j : ι) :
    cartanQ k d 0 (Pi.single j 1) = single (Pi.single j 1) (1 : RatFunc k) := by
  rw [cartanQ_zero]
  congr 1
  funext i
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Pi.single_eq_of_ne hij]

end HabiroLe
