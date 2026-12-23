import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-!
# The dimension of a ring and those of its components

## Main results

* `ringKrullDim_le_of_forall_minimalPrimes`
-/

/-- A ring has at most the largest of the dimensions of its components. -/
theorem ringKrullDim_le_of_forall_minimalPrimes {A : Type*} [CommRing A] {d : WithBot ℕ∞}
    (h : ∀ q ∈ minimalPrimes A, ringKrullDim (A ⧸ q) ≤ d) : ringKrullDim A ≤ d :=
  iSup_le fun l => by
    obtain ⟨q, hq, hle⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A))
      (J := l.head.asIdeal) bot_le
    refine le_trans ?_ (h q hq)
    rw [ringKrullDim_quotient]
    exact le_iSup_of_le (⟨l.length, fun i => ⟨l i, hle.trans (l.head_le i)⟩, fun i => l.step i⟩ :
      LTSeries (PrimeSpectrum.zeroLocus (q : Set A))) le_rfl
