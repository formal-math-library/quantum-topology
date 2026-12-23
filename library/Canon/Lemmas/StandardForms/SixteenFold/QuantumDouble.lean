import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.VecG.CenterLift
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.ToricCode

/-!
# The toric code and the Drinfeld centre of `ℤ/2`-graded vector spaces

The toric code is braided equivalent to the Drinfeld centre of the vector spaces graded by the
group with two elements.
-/

namespace StandardForms.SixteenFold

open CategoryTheory MonoidalCategory TensorCat groupCohomology

/-- The toric code is braided equivalent to the Drinfeld centre of the finite-dimensional
vector spaces graded by `ℤ/2` with trivial associator. -/
theorem isBraidedEquivalent_toricCode_drinfeldCenter :
    IsBraidedEquivalent ℂ ToricCode.1
      (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))) := by
  have hsign : ∀ x y : ZMod 2 × ZMod 2, ToricCode.sign x y =
      if x.1 = 1 ∧ y.2 = 1 then -1 else 1 := by decide
  have key : IsBraidedEquivalent ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle ToricCode.cocycle))
      (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))) := by
    obtain ⟨F, hB, hA, hL, hE⟩ := VecG.exists_braided_equivalence_toricCenter ℂ two_ne_zero
      ToricCode.cocycle (fun _ _ _ => rfl) fun p q => by
        change Units.map (Int.castRingHom ℂ : ℤ →* ℂ)
          (ToricCode.sign (Multiplicative.toAdd p) (Multiplicative.toAdd q)) = _
        rw [hsign]
        split_ifs <;> ext <;> simp
    exact ⟨F, hB, IsTensorFunctor.of_isEquivalence F, hE⟩
  exact key

end StandardForms.SixteenFold
