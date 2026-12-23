/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonCounitExists
import Canon.Lemmas.Skein.BigonCoproductTheorem
import Canon.Lemmas.Skein.BigonOfCounit
import Canon.Lemmas.Skein.BigonSpanTop

/-!
# The stated skein algebra of the bigon is the quantum coordinate ring `O_{q²}(SL(2))`

There is an isomorphism of algebras from the stated skein algebra of the bigon onto the quantum
coordinate ring `O_{q²}(SL(2))`, at the parameter `q² = r⁴`, which sends the four arcs with the
states `±` on their two ends to the generators `a`, `b`, `c`, `d`.

The counit (`Skein.Bigon.exists_counit`) and the coproduct (`Skein.Bigon.exists_isCoproduct`)
show that the families of parallel arcs span the stated skein module
(`Skein.Bigon.span_arcs_eq_top`); with the counit this gives the isomorphism
(`Skein.Bigon.exists_algEquiv_oqSL2_of_counit`).

## Main statements

* `Skein.Bigon.exists_algEquiv_oqSL2`: the isomorphism with its four values.
-/

open QuantumGroup

noncomputable section

namespace Skein.Bigon

/-- The stated skein algebra of the bigon is isomorphic to the quantum coordinate ring
`O_{q²}(SL(2))`, `q² = r⁴`, by an isomorphism which sends the arcs with the states `(+, +)`,
`(+, -)`, `(-, +)`, `(-, -)`, the left state first, to the generators `a`, `b`, `c`, `d`. -/
theorem exists_algEquiv_oqSL2 (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ φ : StatedSkein orientation R r ≃ₐ[R] OqSL2 R (r ^ 4),
      φ (arcs R r ![1] ![1]) = OqSL2.a ∧ φ (arcs R r ![1] ![-1]) = OqSL2.b ∧
        φ (arcs R r ![-1] ![1]) = OqSL2.c ∧ φ (arcs R r ![-1] ![-1]) = OqSL2.d := by
  obtain ⟨Δ, hΔ⟩ := exists_isCoproduct R r
  obtain ⟨ε, hε⟩ := exists_counit R r
  exact exists_algEquiv_oqSL2_of_counit R r ⟨ε, hε⟩ (span_arcs_eq_top R r ε hε Δ hΔ)

end Skein.Bigon
