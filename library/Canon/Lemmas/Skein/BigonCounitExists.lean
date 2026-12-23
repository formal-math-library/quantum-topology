/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonBracket
import Canon.Lemmas.Skein.BigonBracketArcs
import Canon.Lemmas.Skein.BigonBracketRules
import Canon.Lemmas.Skein.BigonBracketInterior
import Canon.Lemmas.Skein.BigonWallRules

/-!
# The counit of the bigon exists

The stated skein module of the bigon has a linear form which is `1` on the families of parallel
arcs with equal states on the two sides and `0` on the other families of parallel arcs.

A bracket of the stated tangles of the strip (`Skein.Bigon.exists_isBracket`: the value in the
box of the collar of a germ, an isotopy invariant) satisfies the four defining relations of the
stated skein module, read in the box: the skein relation and the trivial loop
(`Canon/Lemmas/Skein/BigonBracketInterior.lean`), the trivial arc and the exchange of states
(`Canon/Lemmas/Skein/BigonWallRules.lean`).  So it factors through the stated skein module
(`Skein.Bigon.IsBracket.exists_linearMap_of_positions`), and its values on the parallel arcs are
those of the identity braid (`Skein.Bigon.IsBracket.arcs`).

## Main statements

* `Skein.Bigon.exists_counit`: the counit of the bigon exists.
-/

noncomputable section

namespace Skein.Bigon

/-- The counit of the bigon exists: a linear form on the stated skein module which is `1` on
the families of parallel arcs with equal states on the two sides and `0` on the others. -/
theorem exists_counit (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ ε : StatedSkein orientation R r →ₗ[R] R,
      ∀ (n : ℕ) (η μ : Fin n → ℤˣ), ε (arcs R r η μ) = if η = μ then 1 else 0 := by
  obtain ⟨kb, hkb⟩ := exists_isBracket (R := R) r⁻¹ false
  obtain ⟨ε, hε⟩ := hkb.exists_linearMap_of_positions
    (fun _ _ _ hT => hkb.exists_isMidInsertion_of_isSkeinTriple hT)
    (fun _ _ hT => hkb.exists_isMidInsertion_of_isTrivialLoopUnion hT)
    (fun _ _ _ _ hT => hkb.exists_insertion_of_isTrivialArcUnion hT)
    (fun _ _ _ _ _ hT => hkb.exists_insertion_of_isStateExchange hT)
  exact ⟨ε, fun n η μ => (hε _).trans (hkb.arcs η μ)⟩

end Skein.Bigon
