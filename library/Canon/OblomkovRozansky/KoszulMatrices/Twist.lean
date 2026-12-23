/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.RegularCharacter
import Canon.Lemmas.OblomkovRozansky.CharacterTwist

/-!
# Twists of equivariant factorizations

Twisting an equivariant factorization by a character multiplies the action of the group by the
character and keeps the differentials.

## Main definitions

* `FurtherTheory.characterTwist`: the twist by a character.
-/

noncomputable section

open CategoryTheory MatrixFactorization OblomkovRozansky

namespace FurtherTheory

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ}

/-- A regular character is trivial on the root subgroups, as the library's twists ask. -/
def twistCharacter (χ : EquivGroup G n ℓ →* ℂˣ)
    (hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing R₀ n ℓ) : TwistCharacter R₀ n ℓ :=
  ⟨χ, hχ, character_rootSubgroup hχ⟩

/-- The twist by a regular character `χ` of `G × B^ℓ × T_sc`: an element `h` acts on the twist of
`X` as `χ(h)` times its action on `X`, and the differentials and the maps stay the same. The trivial
character changes nothing (`FurtherTheory.TwoStrands.characterTwist_one`). Two twists make the twist
by the product of the characters (`FurtherTheory.characterTwist_characterTwist`).

See more: oblomkov-rozansky-knot-homology-sheaves p.68
See more: oblomkov-rozansky-knot-homology-sheaves p.46; characters of `T_sc` -/
def characterTwist (χ : EquivGroup G n ℓ →* ℂˣ)
    (hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing R₀ n ℓ) :
    MixedFactorization S F ⥤ MixedFactorization S F where
  obj X :=
    { carrier := X.carrier
      rep :=
        { toFun := fun h => (χ h : ℂ) • X.rep h
          map_one' := (X.twist (twistCharacter χ hχ)).rep.map_one
          map_mul' := (X.twist (twistCharacter χ hχ)).rep.map_mul }
      rational := (X.twist (twistCharacter χ hχ)).rational
      sign := X.sign
      sign_sign := X.sign_sign
      sign_rep := (X.twist (twistCharacter χ hχ)).sign_rep
      diff := X.diff
      homogeneous := (X.twist (twistCharacter χ hχ)).homogeneous
      filtered := (X.twist (twistCharacter χ hχ)).filtered
      total_total := (X.twist (twistCharacter χ hχ)).total_total }
  map f :=
    { field := f.field
      homogeneous := (EquivariantFactorization.twistHom (twistCharacter χ hχ) f).homogeneous
      comm := (EquivariantFactorization.twistHom (twistCharacter χ hχ) f).comm }

theorem characterTwist_obj (χ : EquivGroup G n ℓ →* ℂˣ)
    (hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing R₀ n ℓ) (X : MixedFactorization S F) :
    (characterTwist χ hχ).obj X = X.twist (twistCharacter χ hχ) :=
  rfl

end FurtherTheory
