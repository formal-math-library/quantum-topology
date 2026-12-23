/-
The variable of the Kauffman bracket in the field of rational functions is not a root of unity.
-/
import Canon.WRT.BracketVariable

/-!
# The bracket variable is transcendental

* `WRT.aeval_bracketVariable_injective`: a polynomial over `ℚ` is determined by its value at the
  variable `A` of `ℚ(A)`.
* `WRT.not_isOfFinOrder_bracketVariable_pow`: no positive power of `A` is a root of unity.
* `WRT.not_isOfFinOrder_bracketVariable_sq`: in particular `v = A²` is not a root of unity.
-/

open Polynomial

namespace WRT

/-- The value of `WRT.bracketVariable` is the variable of `ℚ(A)`. -/
theorem val_bracketVariable : (bracketVariable : RatFunc ℚ) = RatFunc.X :=
  rfl

/-- A polynomial over `ℚ` is determined by its value at the variable of `ℚ(A)`. -/
theorem aeval_bracketVariable_injective :
    Function.Injective fun p : ℚ[X] => aeval (bracketVariable : RatFunc ℚ) p := by
  intro p r h
  have hp : ∀ f : ℚ[X], aeval (bracketVariable : RatFunc ℚ) f = algebraMap ℚ[X] (RatFunc ℚ) f :=
    fun f => by
      rw [val_bracketVariable, ← RatFunc.algebraMap_X, aeval_algebraMap_apply,
        aeval_X_left_apply]
  simp only [hp] at h
  exact RatFunc.algebraMap_injective ℚ h

/-- No positive power of the variable `A` of `ℚ(A)` is a root of unity. -/
theorem not_isOfFinOrder_bracketVariable_pow {k : ℕ} (hk : 0 < k) :
    ¬IsOfFinOrder (bracketVariable ^ k) := by
  intro h
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have h1 : ((bracketVariable ^ k) ^ n : (RatFunc ℚ)ˣ) = 1 := hpow
  have h2 : (bracketVariable : RatFunc ℚ) ^ (k * n) = 1 := by
    have := congrArg (fun u : (RatFunc ℚ)ˣ => (u : RatFunc ℚ)) h1
    simpa [pow_mul] using this
  have h3 : aeval (bracketVariable : RatFunc ℚ) ((X : ℚ[X]) ^ (k * n)) =
      aeval (bracketVariable : RatFunc ℚ) (1 : ℚ[X]) := by
    rw [map_pow, aeval_X, map_one, h2]
  have h4 : (X : ℚ[X]) ^ (k * n) = 1 := aeval_bracketVariable_injective h3
  have h5 := congrArg natDegree h4
  rw [natDegree_X_pow, natDegree_one] at h5
  exact absurd h5 (Nat.mul_pos hk hn).ne'

/-- The square `v = A²` of the variable of `ℚ(A)` is not a root of unity. -/
theorem not_isOfFinOrder_bracketVariable_sq : ¬IsOfFinOrder (bracketVariable ^ 2) :=
  not_isOfFinOrder_bracketVariable_pow two_pos

end WRT
