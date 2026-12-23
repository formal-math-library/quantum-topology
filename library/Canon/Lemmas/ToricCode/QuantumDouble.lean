/-
The toric code as the quantum double of the group with two elements.
-/
import Canon.Lemmas.StandardForms.SixteenFold.QuantumDouble
import Canon.Lemmas.TensorCat.CentralizerCharge
import Canon.Lemmas.TensorCat.MignardSchauenburg.OrderFiftyFive
import Canon.Lemmas.TensorCat.VecG.CentralCharge
import Canon.TensorCat.RibbonEquivalence
import Canon.TensorCat.ToricCode.Rigid

/-!
# The toric code as a quantum double

The toric code, with its braiding and its twist, is the modular category of the quantum double of
the group with two elements.

## Main results

* `TensorCat.isRibbonEquivalent_toricCode_drinfeldCenter`: the equivalence.
-/

namespace TensorCat

open CategoryTheory groupCohomology
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

/-- **The toric code is the quantum double of `ℤ/2`**: it is ribbon equivalent to the Drinfeld
centre of the vector spaces graded by the group with two elements, with the twist of the pivotal
structure of the centre. -/
theorem isRibbonEquivalent_toricCode_drinfeldCenter :
    IsRibbonEquivalent ℂ ToricCode.twist (pivotalTwist
      (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)))
        pivotalIso pivotalIso_naturality) := by
  have h : IsPositiveTwist (RingHom.id ℂ) ToricCode.twist :=
    VecG.isPositiveTwist_twist ToricCode.cocycle
  have h' := VecG.isPositiveTwist_centerTwist (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)
  obtain ⟨F, hB, hF, hE⟩ := StandardForms.SixteenFold.isBraidedEquivalent_toricCode_drinfeldCenter
  have := hF.additive
  have := hF.linear
  exact ⟨h.1.2, h'.1.2, F, hB, hF, hE, preservesTwist_of_isPositiveTwist F h h'⟩

end TensorCat
