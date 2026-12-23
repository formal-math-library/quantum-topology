import Canon.Other.Proofs.Lemmas.QuantumGroup.HighestWeightModule

/-!
# The bar involution of `V(λ)`

It is semilinear for `q ↦ q⁻¹` and an involution.
-/

noncomputable section

namespace Canon.QuantumGroup

variable {I : Type*} {D : CartanDatum I} {n : I → ℕ}

/-- The bar involution of `V(λ)` is semilinear for `q ↦ q⁻¹`. -/
lemma highestWeightBar_scalar_smul (c : RatFunc ℚ) (v : HighestWeightModule D n) :
    highestWeightBar D n (c • v) = barQ c • highestWeightBar D n v := by
  rw [← algebraMap_smul (QuantumGroup D.rootLattice qVar) c v, highestWeightBar_smul,
    bar_algebraMap, algebraMap_smul]

lemma highestWeightBar_involutive : Function.Involutive (highestWeightBar D n) := fun v => by
  obtain ⟨x, rfl⟩ := projHighestWeight_surjective v
  simp

end Canon.QuantumGroup

end
