import Canon.Lie.LegPair

/-!
# The hexagon relations for a series in `U(g)^{⊗ 3}[[ℏ]]` and `R = exp(ℏ t / 2)`

For a Lie algebra `g` with a tensor `t` in `g ⊗ g`, put `R = exp(ℏ t / 2)` in `U(g)^{⊗ 2}[[ℏ]]`.
An invertible series `Φ` in `U(g)^{⊗ 3}[[ℏ]]` satisfies the hexagon relations with `R` when

* `(Δ ⊗ id)(R) = Φ³¹² · R₁₃ · (Φ¹³²)⁻¹ · R₂₃ · Φ`, and
* `(id ⊗ Δ)(R) = (Φ²³¹)⁻¹ · R₁₃ · Φ²¹³ · R₁₂ · Φ⁻¹`.

These are the two hexagon axioms of a quasitriangular quasi-Hopf algebra, written for `U(g)[[ℏ]]`
with the coproduct of `U(g)`, the associator `Φ` and the `R`-matrix `R`.

## Main definitions

* `LieAlgebra.HexagonRelations k g t Φ`: the two hexagon relations for `Φ` and `exp(ℏ t / 2)`.
-/

universe u v

open scoped TensorProduct

namespace LieAlgebra

open UniversalEnvelopingAlgebra

/-- The hexagon relations for an invertible series `Φ` in `U(g)^{⊗ 3}[[ℏ]]` and the series
`R = exp(ℏ t / 2)` of a tensor `t` in `g ⊗ g`:

* `(Δ ⊗ id)(R) = Φ³¹² · R₁₃ · (Φ¹³²)⁻¹ · R₂₃ · Φ`,
* `(id ⊗ Δ)(R) = (Φ²³¹)⁻¹ · R₁₃ · Φ²¹³ · R₁₂ · Φ⁻¹`,

as identities in `U(g)^{⊗ 3}[[ℏ]]`, all homomorphisms acting on the coefficients of the series.
Here `Δ ⊗ id` and `id ⊗ Δ` are the coproduct of `U(g)` applied in the first and in the second
factor; `R₁₂`, `R₁₃`, `R₂₃` are `R` placed in the two factors named, with `1` in the third one;
and `Φ^{ijk}` is `Φ` with its first factor moved to the place `i`, its second factor to the
place `j` and its third factor to the place `k`.  The inverse of `Φ^{ijk}` is written as the
image of `Φ⁻¹`, a homomorphism of rings carrying inverses to inverses.

See more: standard textbooks
Convention: in `X^{ijk}` the first factor of `X` goes to the place `i`, the second to `j`, the third to `k`, so that `Φ³¹²` is `Φ` moved along the permutation `1 ↦ 3, 2 ↦ 1, 3 ↦ 2`; the source's `Φ` is a Drinfeld associator of a symmetric invariant tensor `t` over a field of characteristic zero, which is invertible because its constant term is `1`, and the two relations are taken here for every invertible series `Φ` and every tensor `t` over a commutative `ℚ`-algebra. -/
structure HexagonRelations (k : Type u) [CommRing k] [Algebra ℚ k] (g : Type v) [LieRing g]
    [LieAlgebra k g] (t : g ⊗[k] g)
    (Φ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) : Prop where
  /-- The relation `(Δ ⊗ id)(R) = Φ³¹² · R₁₃ · (Φ¹³²)⁻¹ · R₂₃ · Φ`. -/
  comul_left :
    PowerSeries.map (comulAt k g 0).toRingHom (expHalf k g t) =
      PowerSeries.map (legs k g (finRotate 3).symm.toEmbedding).toRingHom Φ *
        PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
        PowerSeries.map (legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding).toRingHom
          (Φ⁻¹ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) *
        PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (expHalf k g t) * Φ
  /-- The relation `(id ⊗ Δ)(R) = (Φ²³¹)⁻¹ · R₁₃ · Φ²¹³ · R₁₂ · Φ⁻¹`. -/
  comul_right :
    PowerSeries.map (comulAt k g 1).toRingHom (expHalf k g t) =
      PowerSeries.map (legs k g (finRotate 3).toEmbedding).toRingHom
          (Φ⁻¹ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) *
        PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
        PowerSeries.map (legs k g (Equiv.swap (0 : Fin 3) 1).toEmbedding).toRingHom Φ *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (expHalf k g t) *
        (Φ⁻¹ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ)

end LieAlgebra
