import Canon.Other.Proofs.Category.ModularExtension
import Canon.Other.Proofs.Lemmas.Category.Modular.ChargeEquivalence

/-!
# The central charge of an extension is an invariant

Equivalent minimal modular extensions with positive dimensions have the same central charge.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

/-- Equivalent extensions with positive dimensions have the same multiplicative central charge. -/
theorem MinimalModularExtension.IsEquivalent.multiplicativeCentralCharge_eq
    {M N : MinimalModularExtension B} (h : M.IsEquivalent N)
    (hM : letI := M.ribbon; HasPositiveDimensions M.carrier)
    (hN : letI := N.ribbon; HasPositiveDimensions N.carrier) :
    letI := M.ribbon; letI := N.ribbon
    multiplicativeCentralCharge M.carrier = multiplicativeCentralCharge N.carrier := by
  let := M.ribbon
  let := N.ribbon
  obtain ⟨F, _, _, _, _, -⟩ := h
  exact multiplicativeCentralCharge_eq_of_isEquivalence hM hN F

end Canon
