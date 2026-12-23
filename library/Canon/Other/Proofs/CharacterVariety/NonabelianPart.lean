import Canon.Other.Proofs.CharacterVariety.Basic
import Canon.Other.Proofs.CharacterVariety.Representation

/-!
# The abelian and the non-abelian part of a character variety

The non-abelian part of the character variety of a group consists of the characters of its
non-abelian representations. We say when it is irreducible, and when the variety consists of the
component of abelian characters and one further component.
-/

namespace Canon.CharacterVariety

variable (G : Type*) [Group G]

/-- The characters of the representations of `G` whose matrices do not all commute. -/
def nonabelianCharacters : Set (characterVariety G) :=
  {χ | ∃ ρ, ¬ (∀ g h, ρ g * ρ h = ρ h * ρ g) ∧ character ρ = χ.1}

/-- The ideal of the functions in the coordinate ring that vanish on all of `S`. -/
def vanishingIdeal (S : Set (characterVariety G)) : Ideal (coordinateRing G) where
  carrier := {f | ∀ χ ∈ S, f.1 χ = 0}
  add_mem' hf hg χ hχ := by simp [hf χ hχ, hg χ hχ]
  zero_mem' _ _ := rfl
  smul_mem' r f hf χ hχ := by simp [hf χ hχ]

/-- The non-abelian part of the character variety of `G`, the set of the characters of its
non-abelian representations, is irreducible: the functions that vanish on it form a prime ideal.


-/
def HasIrreducibleNonabelianPart : Prop :=
  (vanishingIdeal G (nonabelianCharacters G)).IsPrime

/-- The character variety of `G` has exactly two irreducible components: one whose points are the
characters of abelian representations, and one on which some character lies that no abelian
representation has.


-/
def HasAbelianAndNonabelianComponent : Prop :=
  ∃ P Q : Ideal (coordinateRing G), componentIdeals G = {P, Q} ∧
    (∀ χ : characterVariety G, (∀ f ∈ P, f.1 χ = 0) ↔
      ∃ ρ, (∀ g h, ρ g * ρ h = ρ h * ρ g) ∧ character ρ = χ.1) ∧
    ∃ χ : characterVariety G, (∀ f ∈ Q, f.1 χ = 0) ∧
      ¬ ∃ ρ, (∀ g h, ρ g * ρ h = ρ h * ρ g) ∧ character ρ = χ.1

end Canon.CharacterVariety
