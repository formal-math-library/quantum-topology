/-
Independence of exponential characters of a lattice.
-/
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Exponentials of different linear forms are independent

For vectors `q κ`, all different, a combination with coefficients in power series of the series
`exp (∑ fᵢ q κ i h)` vanishes for all integer vectors `f` only if all coefficients vanish.

## Main results

* `PowerSeries.eq_zero_of_forall_sum_rescale_exp_mul_eq_zero`
-/

noncomputable section

namespace PowerSeries

variable {K : Type*} [Field K] [CharZero K] {σ : Type*} [Fintype σ]

/-- The character of the integer vectors given by the exponential of a linear form. -/
def expCharacter (q : σ → K) : Multiplicative (σ → ℤ) →* PowerSeries K where
  toFun f := rescale (∑ i, (f.toAdd i : K) * q i) (exp K)
  map_one' := by simp
  map_mul' f g := by
    rw [exp_mul_exp_eq_exp_add, ← Finset.sum_add_distrib]
    simp only [toAdd_mul, Pi.add_apply, Int.cast_add, add_mul]

/-- The exponential of a form determines the form. -/
theorem expCharacter_injective : Function.Injective (expCharacter (σ := σ) (K := K)) := by
  classical
  intro q q' h
  funext i
  have := congrArg (coeff 1) (DFunLike.congr_fun h (Multiplicative.ofAdd (Pi.single i 1)))
  simpa [expCharacter, coeff_rescale, Pi.single_apply, apply_ite, ite_mul] using this

/-- Exponentials of different forms are independent over power series. -/
theorem eq_zero_of_forall_sum_rescale_exp_mul_eq_zero {ι : Type*} [Fintype ι] {q : ι → σ → K}
    (hq : Function.Injective q) {a : ι → PowerSeries K}
    (h : ∀ f : σ → ℤ, ∑ κ, rescale (∑ i, (f i : K) * q κ i) (exp K) * a κ = 0) (κ : ι) :
    a κ = 0 := by
  have hind := (linearIndependent_monoidHom (Multiplicative (σ → ℤ)) (PowerSeries K)).comp
    (fun κ => expCharacter (q κ)) (expCharacter_injective.comp hq)
  refine Fintype.linearIndependent_iff.1 hind a ?_ κ
  funext f
  rw [Finset.sum_apply, Pi.zero_apply, ← h f.toAdd]
  exact Finset.sum_congr rfl fun κ _ => mul_comm _ _

end PowerSeries

end
