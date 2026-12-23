import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Group.CompactOpen
import Mathlib.Topology.Instances.AddCircle.Defs

noncomputable section

namespace AddCommGroup

variable (M : Type*) [AddCommGroup M] [TopologicalSpace M]

/-- The group `M* = Hom_cts(M, ℚ/ℤ)` of characters of finite order of the abelian topological group
`M`: the homomorphisms `M → ℚ/ℤ` that are continuous for the discrete topology on `ℚ/ℤ` (those
whose fibres are open).
See more: milne-adt, §8, p. 101-102, unnumbered, prose.
Catalogue: nt-not-character-groups-m-m-u-m-0-m-of-a-topological-abelian-group. -/
def finiteOrderDual : AddSubgroup (M →+ AddCircle (1 : ℚ)) :=
  letI : TopologicalSpace (AddCircle (1 : ℚ)) := ⊥
  haveI : DiscreteTopology (AddCircle (1 : ℚ)) := ⟨rfl⟩
  { carrier := {χ | Continuous χ}
    add_mem' := fun hχ hψ => hχ.add hψ
    zero_mem' := continuous_const
    neg_mem' := fun hχ => hχ.neg }

/-- The group `M^u = Hom_cts(M, ℝ/ℤ)` of all continuous characters (the unitary characters) of the
abelian topological group `M`, with the compact-open topology: the Pontryagin dual of `M`, written
additively.
See more: milne-adt, §8, p. 101-102, unnumbered, prose.
Catalogue: nt-not-character-groups-m-m-u-m-0-m-of-a-topological-abelian-group. -/
abbrev UnitaryDual : Type _ :=
  M →ₜ+ AddCircle (1 : ℝ)

/-- The group `M^0 = Hom_cts(M, ℂ/ℤ)` of generalized characters of the abelian topological group
`M`, with the compact-open topology; `ℂ/ℤ ≅ ℂ^×` by `z ↦ exp(2πiz)`, so `M^0 = Hom_cts(M, ℂ^×)`.
See more: milne-adt, §8, p. 101-102, unnumbered, prose.
Catalogue: nt-not-character-groups-m-m-u-m-0-m-of-a-topological-abelian-group. -/
abbrev GeneralizedDual : Type _ :=
  M →ₜ+ AddCircle (1 : ℂ)

/-- The group `M^♦ = Hom(M, ℂ^×)` of generalized characters of `M` that need not be continuous:
all homomorphisms from `M` to the multiplicative group `ℂ^×`. For discrete `M` it is `M^0`.
See more: milne-adt, §8, p. 101-102, unnumbered, prose.
Catalogue: nt-not-character-groups-m-m-u-m-0-m-of-a-topological-abelian-group. -/
abbrev AbstractGeneralizedDual : Type _ :=
  M →+ Additive ℂˣ

end AddCommGroup

end
