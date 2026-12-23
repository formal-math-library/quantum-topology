/-
The steps of the standard chain.
-/
import Canon.Lemmas.StableMappingClass.Tower.ChainBraid
import Canon.Lemmas.StableMappingClass.Tower.Complex

/-!
# The steps of the standard chain

Every step of the standard chain can be made by an element with small support, in every genus.

## Main results

* `StableMappingClass.Tower.hasChainSteps`.
-/

open Surface Surface.Johnson

noncomputable section

namespace StableMappingClass.Tower

/-- **Every step of the chain has small support.** -/
theorem hasChainSteps (g : ℕ) : HasChainSteps g := by
  intro t ht
  obtain ⟨β, hβ, hmove, hfix, hlow, hcomm⟩ := exists_chainBraid (⟨t, by omega⟩ : Fin (2 * g)) ht
  refine ⟨β⁻¹, inv_mem hβ, ?_, fun i hi h₁ h₂ => ?_, fun j hj => ?_,
    fun θ hθ hθc => (hcomm θ hθ fun i hi => ?_).inv_left⟩
  · rw [chainAt_of_lt ht, chainAt_of_lt (show t < 2 * g by omega), ← hmove,
      MulAut.inv_apply_self]
  · rw [chainAt_of_lt hi]
    conv_lhs => rw [← hfix ⟨i, hi⟩ (by simp only; omega)]
    rw [MulAut.inv_apply_self]
  · conv_lhs => rw [← (hlow j hj).1]
    rw [MulAut.inv_apply_self]
  · rw [← chainAt_of_lt i.2]
    exact hθc i hi i.2

end StableMappingClass.Tower
