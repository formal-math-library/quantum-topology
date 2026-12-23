import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.RingTheory.PowerSeries.Basic
import Canon.Lie.EnvelopingTensorPower

/-!
# Leg notation for two-tensors of a Lie algebra, and twisting

For a tensor `t` in `g ⊗ g`, the element `t_{ij}` of `U(g)^{⊗ n}` is `t` placed in the factors
`i` and `j`.  This file defines it, together with the series `exp(ℏ t / 2)` and with the
twisting of a series in `U(g)^{⊗ 3}[[ℏ]]` by an invertible series in `U(g)^{⊗ 2}[[ℏ]]`.

## Main definitions

* `UniversalEnvelopingAlgebra.legPair`: leg notation `t ↦ t_{ij}` for a two-tensor of `g`.
* `UniversalEnvelopingAlgebra.expHalf`: the series `exp(ℏ t / 2)` in `U(g)^{⊗ 2}[[ℏ]]`.
* `UniversalEnvelopingAlgebra.twistedAssociator`: the associator `Φ_J` of the twist by an
  invertible element `J` of `U(g)^{⊗ 2}[[ℏ]]`, for an element `Φ` of `U(g)^{⊗ 3}[[ℏ]]`.
-/

open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

universe u v

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

/-- Leg notation for a two-tensor: `legPair k g n i j t` is `t` placed in the factors `i` and `j`
of the `n`-th tensor power of `U(g)`, the element `a ⊗ b` of `g ⊗ g` going to the product of `a`
in the factor `i` and `b` in the factor `j`.  So `t₁₂ = legPair k g 3 0 1 t` and
`t₂₃ = legPair k g 3 1 2 t`.

See more: egno-tensor-categories p.286
Convention: the source's `t_{ij}` acts in two different copies, `i ≠ j`, of a representation, and is taken here in the tensor power of `U(g)`, which acts on those of every representation; for `i = j`, outside the source's domain, the same formula gives the product `a * b` in the one factor `i`. -/
noncomputable def legPair (n : ℕ) (i j : Fin n) :
    g ⊗[k] g →ₗ[k] ⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g :=
  TensorProduct.lift ((LinearMap.mul k _).compl₁₂ (legι k g n i) (legι k g n j))

/-- The series `exp(ℏ t / 2) = ∑ₙ ℏⁿ t₁₂ⁿ / (2ⁿ n!)` in `U(g)^{⊗ 2}[[ℏ]]`, for `t` in `g ⊗ g`.

See more: egno-tensor-categories p.285
Convention: the source's `t` is a symmetric invariant tensor of a Lie algebra over a field of characteristic zero; the series uses none of this and is taken for every `t` in `g ⊗ g` over a commutative `ℚ`-algebra, the formal parameter `ℏ` being the variable of the power series. -/
noncomputable def expHalf [Algebra ℚ k] (t : g ⊗[k] g) :
    PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :=
  PowerSeries.mk fun n =>
    algebraMap ℚ k ((2 ^ n * (n.factorial : ℚ))⁻¹) • legPair k g 2 0 1 t ^ n

/-- The twisted associator `Φ_J = J₂₃⁻¹ · (id ⊗ Δ)(J)⁻¹ · Φ · (Δ ⊗ id)(J) · J₁₂` of a series
`Φ` in `U(g)^{⊗ 3}[[ℏ]]` by a unit `J` of `U(g)^{⊗ 2}[[ℏ]]`, the homomorphisms acting on
coefficients.  It is the associator of the quasi-bialgebra `H` twisted by `J`, for
`H = U(g)[[ℏ]]` with the coproduct of `U(g)`, the tensor powers of `H` being the
`U(g)^{⊗ n}[[ℏ]]`, as a formula that makes sense for every series `Φ` and every invertible
series `J`; the twisted coproduct `x ↦ J⁻¹ Δ(x) J` of that quasi-bialgebra is not defined here.
In the source `Φ` is an associator and a twist `J` satisfies the counit conditions
`(ε ⊗ id)(J) = (id ⊗ ε)(J) = 1`; neither is part of this formula, and a statement that needs
them states them.  With the counit conditions the counits send the twisted series to `1` when
they do so for `Φ`; without them they need not.

See more: egno-tensor-categories p.128
Convention: the direction of the cited definition, `J₂₃⁻¹ (id ⊗ Δ)(J)⁻¹ Φ (Δ ⊗ id)(J) J₁₂`, which is `Φ^(J⁻¹)` where a twist is written `J₂₃ (id ⊗ Δ)(J) Φ (Δ ⊗ id)(J)⁻¹ J₁₂⁻¹`; a formula for every series Φ and invertible series J: the twisted coproduct, associator laws and counit conditions are not part of it. -/
noncomputable def twistedAssociator
    (J : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :=
  PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (J⁻¹ : (PowerSeries _)ˣ) *
    PowerSeries.map (comulAt k g 1).toRingHom (J⁻¹ : (PowerSeries _)ˣ) * Φ *
    PowerSeries.map (comulAt k g 0).toRingHom J *
    PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom J

end UniversalEnvelopingAlgebra
