import Canon.NumberTheory.ClassFieldTheory.RayClassField
import Mathlib.GroupTheory.PGroup

noncomputable section

open NumberField

namespace NumberField

section PClassField

variable (Ω : Type*) [Field Ω] (F : Type*) [Field F] [Algebra F Ω] (p : ℕ)

/-- The Hilbert `p`-class field of `F` inside `Ω`: the composite of the finite abelian extensions
`L ⊆ Ω` of `F` whose Galois group is a `p`-group, unramified at every nonzero prime of `𝓞 F`
(ramification index `1` at every nonzero prime of `𝓞 L`) and at every infinite place; it is the
maximal unramified abelian `p`-extension of `F` in `Ω`.
See more: p-…-algebra, Ch. IX, §1.
Catalogue: nt-def-p-class-field-tower. -/
def hilbertPClassField : IntermediateField F Ω :=
  ⨆ (L : IntermediateField F Ω) (_ : FiniteDimensional F L) (_ : IsAbelianGalois F L)
    (_ : IsPGroup p Gal(L/F))
    (_ : ∀ P : Ideal (𝓞 L), P.IsPrime → P ≠ ⊥ → P.ramificationIdx (𝓞 F) = 1)
    (_ : IsUnramifiedAtInfinitePlaces F L), L

end PClassField

section Tower

variable (Ω : Type*) [Field Ω] (K : Type*) [Field K] [Algebra K Ω] (p : ℕ)

/-- The `p`-class field tower `K = K_0 ⊆ K_1 ⊆ ⋯ ⊆ Ω`: `K_{n+1}` is the Hilbert `p`-class field
(maximal unramified abelian `p`-extension) of `K_n` inside `Ω`.
See more: p-…-algebra, Ch. IX, §1.
Catalogue: nt-def-p-class-field-tower. -/
def pClassFieldTower : ℕ → IntermediateField K Ω
  | 0 => ⊥
  | n + 1 => (hilbertPClassField Ω (pClassFieldTower n) p).restrictScalars K

/-- The `p`-class field tower of `K` inside `Ω` is infinite: `K_n ≠ K_{n+1}` for every `n`, so
the tower never stabilizes (the intended setting is `Ω = K^al`, where this concerns the maximal
unramified `p`-extension of `K`).
See more: p-…-algebra, Ch. IX, §1.
Catalogue: nt-def-p-class-field-tower. -/
def HasInfinitePClassFieldTower : Prop :=
  ∀ n : ℕ, pClassFieldTower Ω K p n ≠ pClassFieldTower Ω K p (n + 1)

end Tower

end NumberField

end
