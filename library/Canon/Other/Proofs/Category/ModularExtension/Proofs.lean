import Canon.Other.Proofs.Category.ModularExtension
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddAmbient.Extension
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddAmbient.Scalars
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddAmbientOfCentre
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.SixteenClasses
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.StackingUnitary
import Canon.Other.Proofs.Lemmas.Category.Pointed.Unitary

/-!
# The sixteen-fold way for super-modular categories: proof
-/

open CategoryTheory MonoidalCategory

namespace Canon

open PointedBraided Test

universe v u

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B] [BraidedCategory B]
  [RibbonCategory B]

/-- A super-modular category with a unitary minimal modular extension has exactly sixteen of them
up to equivalence.

Route: the source cites Lan, Kong and Wen for this; here the central charge classifies the
extensions. The charges of two extensions differ by a sixteenth root of unity, read off the
gluing of one with the reverse of the other (`MinimalModularExtension.exists_isGluing`,
`exists_charge_ratio`), and agree only for equivalent extensions, as the gluing then has a local
boson (`MinimalModularExtension.isEquivalent_of_charge`). Every root is reached by stacking with
an extension of super vector spaces (`IsSuperVectorCategory.exists_extension`,
`MinimalModularExtension.exists_isUnitaryExtension_isStacking`). -/
theorem card_unitaryMext_of_exists_proved (hB : IsSuperModular B)
    (hext : ∃ M : MinimalModularExtension B, M.IsUnitaryExtension) :
    Nat.card (UnitaryMext B) = 16 := by
  have := hB.1
  exact MinimalModularExtension.card_unitaryMext_of_stacking Test.superSign_isSuperVectorCategory
    hB (MinimalModularExtension.exists_isUnitaryExtension_isStacking hB.2.2.2
      Test.superSign_isSuperVectorCategory) hext

/-- Every super-modular category has exactly sixteen unitary minimal modular extensions up to
equivalence.

Route: Johnson-Freyd and Reutter obtain existence from the vanishing of an obstruction in the
classification of fusion 2-categories; here an extension is built inside the Drinfeld centre
instead, with no obstruction theory. A real character of the fusion rules modulo the fermion
gives an odd simple object of the centre that is self-dual up to the fermion and not fixed by it
(`IsFermion.exists_odd_selfDual_center`, `IsSuperModular.nonempty_oddAmbient`). The objects of
`B` with the orbit of this object form the extension, with the product of odd objects projected
to `B` and associator and braiding scaled by a positive number and a phase
(`OddAmbient.nonempty_coefficients`, `OddAmbient.exists_unitaryExtension`). The count is that of
Lan, Kong and Wen once one extension exists (`card_unitaryMext_of_exists_proved`). -/
theorem card_unitaryMext_proved (hB : IsSuperModular B) : Nat.card (UnitaryMext B) = 16 := by
  have := hB.1
  obtain ⟨A⟩ := hB.nonempty_oddAmbient
  obtain ⟨K⟩ := A.nonempty_coefficients
  exact card_unitaryMext_of_exists_proved hB (A.exists_unitaryExtension K)

end Canon
