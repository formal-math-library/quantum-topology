import Mathlib.NumberTheory.LocalField.Basic

/-!
# The residue field of a local field

For a nonarchimedean local field `k` with ring of integers `R = 𝒪[k]` and maximal ideal
`℘ = 𝓂[k]`, the residue field is the quotient `R / ℘`.

## Main definitions

* `IsNonarchimedeanLocalField.ResidueField k`: the residue field `R / ℘` of `k`.
-/

open ValuativeRel

namespace IsNonarchimedeanLocalField

/-- The residue field `f = R / ℘` of a nonarchimedean local field `k`: the quotient of the ring
of integers `R = 𝒪[k]`, which consists of the elements of valuation at most `1`, by its unique
maximal ideal `℘ = 𝓂[k]`. It is Mathlib's residue field `𝓀[k]` of the local ring `𝒪[k]`, and
a finite field.

The `p`-adic local fields are the nonarchimedean local fields of characteristic zero; the
quotient is formed in the same way in positive characteristic.

See more: clay-harmonic-analysis-trace-formula p.544 -/
abbrev ResidueField (k : Type*) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] : Type _ :=
  IsLocalRing.ResidueField 𝒪[k]

end IsNonarchimedeanLocalField
