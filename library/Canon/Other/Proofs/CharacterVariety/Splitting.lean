import Mathlib.GroupTheory.HNNExtension
import Mathlib.GroupTheory.PushoutI

/-!
# Nontrivial splittings of groups

A group splits nontrivially over a subgroup when it is an amalgamated free product along that
subgroup with both inclusions proper, or an HNN extension with that associated subgroup.
-/

namespace Canon.CharacterVariety

universe u

variable (G : Type u) [Group G] (H : Subgroup G)

/-- `G` is an amalgamated free product `A *_C B` along injective maps of `C`, neither of them
surjective, in which the amalgamated subgroup `C` is the subgroup `H` of `G`.

-/
def IsNontrivialAmalgamOver : Prop :=
  ∃ (K : Bool → Type u) (_ : ∀ i, Group (K i)) (C : Type u) (_ : Group C)
    (φ : ∀ i, C →* K i),
    (∀ i, Function.Injective (φ i) ∧ ¬ Function.Surjective (φ i)) ∧
      ∃ e : G ≃* Monoid.PushoutI φ,
        H = (Monoid.PushoutI.base φ).range.comap e.toMonoidHom

/-- `G` is an HNN extension of some group along an isomorphism between two of its subgroups, in
which the associated subgroup is the subgroup `H` of `G`.


-/
def IsHNNExtensionOver : Prop :=
  ∃ (A : Type u) (_ : Group A) (C₁ C₂ : Subgroup A) (φ : C₁ ≃* C₂),
    ∃ e : G ≃* HNNExtension A C₁ C₂ φ, H = (C₁.map HNNExtension.of).comap e.toMonoidHom

/-- `G` splits nontrivially over its subgroup `H`: it is an amalgamated free product over `H` with
both inclusions proper, or an HNN extension over `H`.

-/
def HasNontrivialSplittingOver : Prop :=
  IsNontrivialAmalgamOver G H ∨ IsHNNExtensionOver G H

end Canon.CharacterVariety
