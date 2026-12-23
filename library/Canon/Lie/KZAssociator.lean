/-
The Knizhnik–Zamolodchikov associator of a complex Lie algebra with a two-tensor.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Canon.Associator.Drinfeld
import Canon.KZ.Associator
import Canon.Lie.LegPair

/-!
# The Knizhnik–Zamolodchikov associator of a Lie algebra with a two-tensor

For a complex Lie algebra `g` and a tensor `t` in `g ⊗ g`, the Knizhnik–Zamolodchikov equation is
`dF/dz = (ħ / (2 π i)) (t₁₂ / z + t₂₃ / (z - 1)) F`.  Its regularised monodromy from `0` to `1`
is the series `Φ_KZ(ħ t₁₂, ħ t₂₃)` in `U(g)^{⊗ 3}[[ħ]]`, where `Φ_KZ(A, B)` is the
Knizhnik–Zamolodchikov associator in two free variables normalised with the factor
`1 / (2 π i)`, so that `Φ_KZ(A, B) = φ(A / (2 π i), B / (2 π i))` for the series `φ = KZ.phi` of
the equation without this factor.

## Main definition

* `LieAlgebra.kzAssociator g t`: the series `Φ_KZ(ħ t₁₂, ħ t₂₃)`.
-/

open scoped TensorProduct

namespace LieAlgebra

variable (g : Type*) [LieRing g] [LieAlgebra ℂ g]

/-- The **Knizhnik–Zamolodchikov associator** `Φ_KZ(ħ t₁₂, ħ t₂₃)` of a complex Lie algebra `g`
with a tensor `t` in `g ⊗ g`, a power series in `ħ` with coefficients in the third tensor power
of the enveloping algebra: the regularised monodromy from `z = 0` to `z = 1` of the equation
`dF/dz = (ħ / (2 π i)) (t₁₂ / z + t₂₃ / (z - 1)) F`.  It is the series `KZ.phi` of the equation
`dG/dz = (A / z + B / (z - 1)) G` evaluated at `A = ħ t₁₂ / (2 π i)` and `B = ħ t₂₃ / (2 π i)`:
the coefficient of `ħ ^ d` is the part of degree `d` of `KZ.phi` at `t₁₂ / (2 π i)` and
`t₂₃ / (2 π i)`.

See more: egno-tensor-categories p.286 ; egno-tensor-categories p.285
Convention: the factor `1 / (2 π i)` is part of the definition; the associator `Φ_KZ(2 ħ t₁₂, 2 ħ t₂₃)` is `kzAssociator g (2 • t)`. -/
noncomputable def kzAssociator (t : g ⊗[ℂ] g) :
    PowerSeries (⨂[ℂ] (_ : Fin 3), UniversalEnvelopingAlgebra ℂ g) :=
  Associator.eval KZ.phi
    ((2 * Real.pi * Complex.I)⁻¹ • UniversalEnvelopingAlgebra.legPair ℂ g 3 0 1 t)
    ((2 * Real.pi * Complex.I)⁻¹ • UniversalEnvelopingAlgebra.legPair ℂ g 3 1 2 t)

end LieAlgebra
