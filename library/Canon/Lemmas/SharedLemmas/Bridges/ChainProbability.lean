/-
The probability of a chain of errors on the torus as the weight of a configuration of errors.
-/
import Canon.Lemmas.ToricCode.Nishimori
import Canon.ToricCode.NoisyMemory

/-!
# Chains of errors and configurations of errors

`TorusChain.chainProb` is the probability of a chain of independent errors on the edges of the
`L × L` square lattice on the torus, a power of `p` times a power of `1 - p`.
`ToricCode.bernoulliWeight` is the probability of a configuration of independent errors at the
places of any finite type, a product over the places.  The first is the second for the edges of
the lattice as places, for all real `p` and all chains.

## Main results

* `SharedLemmas.chainProb_eq_bernoulliWeight`: the two probabilities are equal.
-/

namespace SharedLemmas

/-- **The probability of a chain of errors on the torus is the weight of the configuration of
errors at its edges.** -/
theorem chainProb_eq_bernoulliWeight {L : ℕ} [NeZero L] (p : ℝ)
    (z : TorusChain.Edge L → ZMod 2) :
    TorusChain.chainProb p z = ToricCode.bernoulliWeight p z := by
  rw [ToricCode.bernoulliWeight, Finset.prod_ite, Finset.prod_const, Finset.prod_const, mul_comm,
    TorusChain.chainProb, EdgeTrail.chainWeight]
  congr 3 <;> ext e <;>
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (z e) with h | h <;>
      simp [EdgeTrail.support, h]

end SharedLemmas
