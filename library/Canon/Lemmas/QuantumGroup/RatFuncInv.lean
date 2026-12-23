/-
Evaluation of rational polynomials at the inverse of the indeterminate of `ℚ(q)`.
-/
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Algebraic.Basic

/-!
# Evaluation at `q⁻¹`

The ring homomorphism `ℚ[X] → ℚ(q)`, `X ↦ q⁻¹`, is injective, because `q⁻¹` is transcendental
over `ℚ`.  This is what makes the substitution `q ↦ q⁻¹` a ring endomorphism of `ℚ(q)`.
-/

namespace QuantumGroup

/-- Evaluation of polynomials over `ℚ` at `q⁻¹ ∈ ℚ(q)` is injective. -/
theorem eval₂_X_inv_injective :
    Function.Injective (Polynomial.eval₂RingHom (RatFunc.C : ℚ →+* RatFunc ℚ)
      ((RatFunc.X : RatFunc ℚ)⁻¹)) := by
  have h : @Transcendental ℚ (RatFunc ℚ) _ _ (RatFunc.instAlgebraOfPolynomial ℚ ℚ)
      ((RatFunc.X : RatFunc ℚ)⁻¹) :=
    fun h => RatFunc.transcendental_X (K := ℚ)
      ((@IsAlgebraic.inv_iff ℚ _ (RatFunc ℚ) _ (RatFunc.instAlgebraOfPolynomial ℚ ℚ) _).mp h)
  have h2 := (@transcendental_iff_injective ℚ (RatFunc ℚ) _ _
    (RatFunc.instAlgebraOfPolynomial ℚ ℚ) _).mp h
  intro p r hpr
  apply h2
  simpa [Polynomial.aeval_def, RatFunc.algebraMap_eq_C] using hpr

/-- Two polynomials in `q` that take different values at a rational point are different elements
of `ℚ(q)`: identities between polynomial expressions in `q` can be refuted by evaluation. -/
theorem ratFunc_algebraMap_ne_of_eval_ne {p r : Polynomial ℚ} (a : ℚ)
    (h : p.eval a ≠ r.eval a) :
    algebraMap (Polynomial ℚ) (RatFunc ℚ) p ≠ algebraMap (Polynomial ℚ) (RatFunc ℚ) r :=
  fun he => h (congrArg (Polynomial.eval a) (RatFunc.algebraMap_injective ℚ he))

/-- A positive power of `q` is not `1`. -/
theorem ratFunc_X_pow_ne_one {n : ℕ} (hn : n ≠ 0) : (RatFunc.X : RatFunc ℚ) ^ n ≠ 1 := by
  intro h
  refine ratFunc_algebraMap_ne_of_eval_ne (p := Polynomial.X ^ n) (r := 1) 2 ?_
    (by simpa [RatFunc.algebraMap_X] using h)
  rw [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  exact (one_lt_pow₀ (by norm_num) hn).ne'

/-- A nonzero integer power of `q` is not `1`. -/
theorem ratFunc_X_zpow_ne_one {n : ℤ} (hn : n ≠ 0) : (RatFunc.X : RatFunc ℚ) ^ n ≠ 1 := by
  intro h
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast] at h
    exact ratFunc_X_pow_ne_one (by simpa using hn) h
  · rw [zpow_neg, zpow_natCast, inv_eq_one] at h
    exact ratFunc_X_pow_ne_one (by simpa using hn) h

/-- The integer powers of `q` are pairwise distinct. -/
theorem ratFunc_X_zpow_injective :
    Function.Injective fun n : ℤ => (RatFunc.X : RatFunc ℚ) ^ n := by
  intro m n h
  by_contra hmn
  apply ratFunc_X_zpow_ne_one (sub_ne_zero.mpr hmn)
  rw [zpow_sub₀ RatFunc.X_ne_zero]
  exact (div_eq_one_iff_eq (zpow_ne_zero _ RatFunc.X_ne_zero)).mpr h

/-- `1 - q ^ n` is nonzero for `n ≠ 0`. -/
theorem ratFunc_one_sub_X_pow_ne_zero {n : ℕ} (hn : n ≠ 0) :
    1 - (RatFunc.X : RatFunc ℚ) ^ n ≠ 0 :=
  sub_ne_zero.mpr (ratFunc_X_pow_ne_one hn).symm

/-- The natural powers of `q` are pairwise distinct. -/
theorem ratFunc_X_pow_injective :
    Function.Injective fun n : ℕ => (RatFunc.X : RatFunc ℚ) ^ n := by
  intro m n h
  have := ratFunc_X_zpow_injective (a₁ := (m : ℤ)) (a₂ := n) (by simpa [zpow_natCast] using h)
  exact_mod_cast this

end QuantumGroup
