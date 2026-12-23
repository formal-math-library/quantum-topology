import Canon.Lemmas.LanglandsSatake.Fibre.PairingWindows

/-!
# Families of multiplications

A family of spaces indexed by windows has multiplications when the product of two consecutive
windows maps to the window that they make up.

## Main definitions

* `LanglandsSatake.PairingWindows.MultFamily`
-/

noncomputable section

universe v v' u₁ u'

open CategoryTheory

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

namespace PairingWindows

section Families

variable {V : Type u'} [Category.{v'} V] {M : V → Type u₁} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M} (E : ExternalSystem Φ)

/-- Multiplications of consecutive windows. -/
def MultFamily (space : ℕ → ℕ → V) :=
  ∀ a b c : ℕ, (E.tensor.obj (space b c)).obj (space a b) ⟶ space a c

end Families

end PairingWindows

end SatakePackage.LanglandsSatake

end
