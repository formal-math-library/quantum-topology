import Canon.Lie.HexagonRelations
import Canon.Lemmas.Lie.HexagonRelations
import Canon.DrinfeldCategory.Associator.Sanity

/-!
# Tests for `LieAlgebra.HexagonRelations`

* The terms of the relations: the maps `X ↦ X^{ijk}` on pure tensors, the series `R₁₂`, `R₁₃`,
  `R₂₃` as exponential series of `t₁₂`, `t₁₃`, `t₂₃`, the series `(Δ ⊗ id)(R)` and
  `(id ⊗ Δ)(R)` as exponential series of `t₁₃ + t₂₃` and `t₁₂ + t₁₃`, and the inverse of a
  permuted series.
* Other forms of the relations: without inverses of permuted series, for the series `1`, and
  with the exponential series written out.
* Examples: the series `1` for the zero tensor and for every tensor of an abelian Lie algebra;
  the series `c ⊗ 1 ⊗ c⁻¹` of an abelian Lie algebra; every Drinfeld associator of a symmetric
  invariant tensor, among them the Knizhnik–Zamolodchikov associator of a complex Lie algebra
  and the rational associator of `𝔤𝔩₂` with its Casimir tensor.
* Non-examples: the series `1` for the Casimir tensor of `𝔤𝔩₂`, the series `-1`, and the series
  `c ⊗ 1 ⊗ 1` with `c = 1 + ℏ x`.
* The linearised relations for the coefficient of `ℏ`.
-/

namespace LieAlgebra.HexagonRelationsSanity

open scoped TensorProduct

open UniversalEnvelopingAlgebra

attribute [local instance] LieRing.ofAssociativeRing

section Terms

variable {k : Type} [CommRing k] {g : Type} [LieRing g] [LieAlgebra k g]

/-- `X³¹²` on a pure tensor: the first factor has gone to the third place, the second to the
first and the third to the second. -/
theorem legs_finRotate_symm_tprod (x y z : UniversalEnvelopingAlgebra k g) :
    legs k g (finRotate 3).symm.toEmbedding (PiTensorProduct.tprod k ![x, y, z]) =
      PiTensorProduct.tprod k ![y, z, x] := by
  rw [legs_equiv_tprod]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- `X²³¹` on a pure tensor: the first factor has gone to the second place, the second to the
third and the third to the first. -/
theorem legs_finRotate_tprod (x y z : UniversalEnvelopingAlgebra k g) :
    legs k g (finRotate 3).toEmbedding (PiTensorProduct.tprod k ![x, y, z]) =
      PiTensorProduct.tprod k ![z, x, y] := by
  rw [legs_equiv_tprod]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- `X¹³²` on a pure tensor: the last two factors are exchanged. -/
theorem legs_swap_one_two_tprod (x y z : UniversalEnvelopingAlgebra k g) :
    legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding (PiTensorProduct.tprod k ![x, y, z]) =
      PiTensorProduct.tprod k ![x, z, y] := by
  rw [legs_equiv_tprod]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- `X²¹³` on a pure tensor: the first two factors are exchanged. -/
theorem legs_swap_zero_one_tprod (x y z : UniversalEnvelopingAlgebra k g) :
    legs k g (Equiv.swap (0 : Fin 3) 1).toEmbedding (PiTensorProduct.tprod k ![x, y, z]) =
      PiTensorProduct.tprod k ![y, x, z] := by
  rw [legs_equiv_tprod]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The image of `Φ⁻¹` under a homomorphism applied to the coefficients is the inverse of the
image of `Φ`: this is how `(Φ¹³²)⁻¹` and `(Φ²³¹)⁻¹` are written. -/
theorem map_mul_map_inv {A B : Type} [Ring A] [Ring B] (f : A →+* B) (Φ : (PowerSeries A)ˣ) :
    PowerSeries.map f Φ * PowerSeries.map f (Φ⁻¹ : (PowerSeries A)ˣ) = 1 ∧
      PowerSeries.map f (Φ⁻¹ : (PowerSeries A)ˣ) * PowerSeries.map f Φ = 1 := by
  rw [← map_mul, ← map_mul, Units.mul_inv, Units.inv_mul, map_one]
  exact ⟨rfl, rfl⟩

variable [Algebra ℚ k]

/-- `R₁₃ = exp(ℏ t₁₃ / 2)`: its coefficient of `ℏⁿ` is `t₁₃ⁿ / (2ⁿ n!)`. -/
theorem coeff_map_legs_succAboveEmb_expHalf (t : g ⊗[k] g) (n : ℕ) :
    PowerSeries.coeff n
        (PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t)) =
      algebraMap ℚ k ((2 ^ n * (n.factorial : ℚ))⁻¹) • legPair k g 3 0 2 t ^ n := by
  rw [map_legs_expHalf, PowerSeries.coeff_halfExp]
  rfl

/-- `R₂₃ = exp(ℏ t₂₃ / 2)`: its coefficient of `ℏⁿ` is `t₂₃ⁿ / (2ⁿ n!)`. -/
theorem coeff_map_legs_succEmb_expHalf (t : g ⊗[k] g) (n : ℕ) :
    PowerSeries.coeff n
        (PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (expHalf k g t)) =
      algebraMap ℚ k ((2 ^ n * (n.factorial : ℚ))⁻¹) • legPair k g 3 1 2 t ^ n := by
  rw [map_legs_expHalf, PowerSeries.coeff_halfExp]
  rfl

/-- `R₁₂ = exp(ℏ t₁₂ / 2)`: its coefficient of `ℏⁿ` is `t₁₂ⁿ / (2ⁿ n!)`. -/
theorem coeff_map_legs_castSuccEmb_expHalf (t : g ⊗[k] g) (n : ℕ) :
    PowerSeries.coeff n
        (PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (expHalf k g t)) =
      algebraMap ℚ k ((2 ^ n * (n.factorial : ℚ))⁻¹) • legPair k g 3 0 1 t ^ n := by
  rw [map_legs_expHalf, PowerSeries.coeff_halfExp]
  rfl

/-- `(Δ ⊗ id)(R) = exp(ℏ (t₁₃ + t₂₃) / 2)`: its coefficient of `ℏⁿ` is
`(t₁₃ + t₂₃)ⁿ / (2ⁿ n!)`. -/
theorem coeff_map_comulAt_zero_expHalf (t : g ⊗[k] g) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.map (comulAt k g 0).toRingHom (expHalf k g t)) =
      algebraMap ℚ k ((2 ^ n * (n.factorial : ℚ))⁻¹) •
        (legPair k g 3 0 2 t + legPair k g 3 1 2 t) ^ n := by
  rw [expHalf_eq_halfExp, PowerSeries.map_halfExp, comulAt_zero_apply_legPair,
    PowerSeries.coeff_halfExp]

/-- `(id ⊗ Δ)(R) = exp(ℏ (t₁₂ + t₁₃) / 2)`: its coefficient of `ℏⁿ` is
`(t₁₂ + t₁₃)ⁿ / (2ⁿ n!)`. -/
theorem coeff_map_comulAt_one_expHalf (t : g ⊗[k] g) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.map (comulAt k g 1).toRingHom (expHalf k g t)) =
      algebraMap ℚ k ((2 ^ n * (n.factorial : ℚ))⁻¹) •
        (legPair k g 3 0 1 t + legPair k g 3 0 2 t) ^ n := by
  rw [expHalf_eq_halfExp, PowerSeries.map_halfExp, comulAt_one_apply_legPair,
    PowerSeries.coeff_halfExp]

end Terms

section Forms

variable {k : Type} [CommRing k] [Algebra ℚ k] {g : Type} [LieRing g] [LieAlgebra k g]

/-- The relations with the exponential series written out, the permutations of the three factors
given by the factor that each place receives, and the inverses taken after the permutations:
`exp(ℏ (t₁₃ + t₂₃) / 2) = Φ³¹² · exp(ℏ t₁₃ / 2) · (Φ¹³²)⁻¹ · exp(ℏ t₂₃ / 2) · Φ` and
`exp(ℏ (t₁₂ + t₁₃) / 2) = (Φ²³¹)⁻¹ · exp(ℏ t₁₃ / 2) · Φ²¹³ · exp(ℏ t₁₂ / 2) · Φ⁻¹`. -/
theorem hexagonRelations_iff_exp (t : g ⊗[k] g)
    (Φ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) :
    HexagonRelations k g t Φ ↔
      PowerSeries.mk (fun n => algebraMap ℚ k ((2 ^ n * (n.factorial : ℚ))⁻¹) •
          (legPair k g 3 0 2 t + legPair k g 3 1 2 t) ^ n) =
        (Units.map (PowerSeries.map (tensorPowerMap k g
            (![some 1, some 2, some 0] : Fin 3 → Option (Fin 3))).toRingHom).toMonoidHom Φ :
            (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) *
          PowerSeries.mk (fun n => algebraMap ℚ k ((2 ^ n * (n.factorial : ℚ))⁻¹) •
            legPair k g 3 0 2 t ^ n) *
          ((Units.map (PowerSeries.map (tensorPowerMap k g
            (![some 0, some 2, some 1] : Fin 3 → Option (Fin 3))).toRingHom).toMonoidHom Φ)⁻¹ :
            (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) *
          PowerSeries.mk (fun n => algebraMap ℚ k ((2 ^ n * (n.factorial : ℚ))⁻¹) •
            legPair k g 3 1 2 t ^ n) * Φ ∧
      PowerSeries.mk (fun n => algebraMap ℚ k ((2 ^ n * (n.factorial : ℚ))⁻¹) •
          (legPair k g 3 0 1 t + legPair k g 3 0 2 t) ^ n) =
        ((Units.map (PowerSeries.map (tensorPowerMap k g
            (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom).toMonoidHom Φ)⁻¹ :
            (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) *
          PowerSeries.mk (fun n => algebraMap ℚ k ((2 ^ n * (n.factorial : ℚ))⁻¹) •
            legPair k g 3 0 2 t ^ n) *
          (Units.map (PowerSeries.map (tensorPowerMap k g
            (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom).toMonoidHom Φ :
            (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) *
          PowerSeries.mk (fun n => algebraMap ℚ k ((2 ^ n * (n.factorial : ℚ))⁻¹) •
            legPair k g 3 0 1 t ^ n) *
          (Φ⁻¹ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) := by
  have e1 : PowerSeries.mk (fun n => algebraMap ℚ k ((2 ^ n * (n.factorial : ℚ))⁻¹) •
      (legPair k g 3 0 2 t + legPair k g 3 1 2 t) ^ n) =
      PowerSeries.map (comulAt k g 0).toRingHom (expHalf k g t) :=
    PowerSeries.ext fun n => by rw [PowerSeries.coeff_mk, coeff_map_comulAt_zero_expHalf]
  have e2 : PowerSeries.mk (fun n => algebraMap ℚ k ((2 ^ n * (n.factorial : ℚ))⁻¹) •
      (legPair k g 3 0 1 t + legPair k g 3 0 2 t) ^ n) =
      PowerSeries.map (comulAt k g 1).toRingHom (expHalf k g t) :=
    PowerSeries.ext fun n => by rw [PowerSeries.coeff_mk, coeff_map_comulAt_one_expHalf]
  have e3 : PowerSeries.mk (fun n => algebraMap ℚ k ((2 ^ n * (n.factorial : ℚ))⁻¹) •
      legPair k g 3 0 2 t ^ n) =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) :=
    PowerSeries.ext fun n => by rw [PowerSeries.coeff_mk, coeff_map_legs_succAboveEmb_expHalf]
  have e4 : PowerSeries.mk (fun n => algebraMap ℚ k ((2 ^ n * (n.factorial : ℚ))⁻¹) •
      legPair k g 3 1 2 t ^ n) =
      PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (expHalf k g t) :=
    PowerSeries.ext fun n => by rw [PowerSeries.coeff_mk, coeff_map_legs_succEmb_expHalf]
  have e5 : PowerSeries.mk (fun n => algebraMap ℚ k ((2 ^ n * (n.factorial : ℚ))⁻¹) •
      legPair k g 3 0 1 t ^ n) =
      PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (expHalf k g t) :=
    PowerSeries.ext fun n => by rw [PowerSeries.coeff_mk, coeff_map_legs_castSuccEmb_expHalf]
  rw [e1, e2, e3, e4, e5, ← legs_finRotate_symm, ← legs_finRotate, ← legs_swap_one_two,
    ← legs_swap_zero_one, ← map_inv, ← map_inv]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The relations without inverses of permuted series:
`(Φ⁻¹)³¹² · (Δ ⊗ id)(R) · Φ⁻¹ = R₁₃ · (Φ⁻¹)¹³² · R₂₃` and
`Φ²³¹ · (id ⊗ Δ)(R) · Φ = R₁₃ · Φ²¹³ · R₁₂`. -/
theorem hexagonRelations_iff_mul (t : g ⊗[k] g)
    (Φ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) :
    HexagonRelations k g t Φ ↔
      PowerSeries.map (tensorPowerMap k g
            (![some 1, some 2, some 0] : Fin 3 → Option (Fin 3))).toRingHom
            (Φ⁻¹ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) *
          PowerSeries.map (comulAt k g 0).toRingHom (expHalf k g t) *
          (Φ⁻¹ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) =
        PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
          PowerSeries.map (tensorPowerMap k g
            (![some 0, some 2, some 1] : Fin 3 → Option (Fin 3))).toRingHom
            (Φ⁻¹ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) *
          PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (expHalf k g t) ∧
      PowerSeries.map (tensorPowerMap k g
            (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom Φ *
          PowerSeries.map (comulAt k g 1).toRingHom (expHalf k g t) * Φ =
        PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
          PowerSeries.map (tensorPowerMap k g
            (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom Φ *
          PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (expHalf k g t) :=
  hexagonRelations_iff Φ

/-- For the series `1` the relations are the two hexagon axioms of a quasitriangular Hopf
algebra: `(Δ ⊗ id)(R) = R₁₃ R₂₃` and `(id ⊗ Δ)(R) = R₁₃ R₁₂`. -/
theorem hexagonRelations_one_iff_comul (t : g ⊗[k] g) :
    HexagonRelations k g t 1 ↔
      PowerSeries.map (comulAt k g 0).toRingHom (expHalf k g t) =
          PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
            PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (expHalf k g t) ∧
        PowerSeries.map (comulAt k g 1).toRingHom (expHalf k g t) =
          PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
            PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (expHalf k g t) :=
  hexagonRelations_one_iff

end Forms

section Examples

variable {k : Type} [CommRing k] [Algebra ℚ k] {g : Type} [LieRing g] [LieAlgebra k g]

/-- For the tensor `t = 0`, where `R = 1`, the series `1` satisfies the hexagon relations. -/
theorem zero_one : HexagonRelations k g 0 1 := by
  rw [hexagonRelations_one_iff]
  simp [expHalf_zero]

/-- For an abelian Lie algebra and any tensor `t`, the series `1` satisfies the hexagon
relations. -/
theorem one_of_isLieAbelian [IsLieAbelian g] (t : g ⊗[k] g) : HexagonRelations k g t 1 :=
  hexagonRelations_one_of_isLieAbelian t

/-- The one-dimensional Lie algebra `ℚ` with the tensor `1 ⊗ 1`, for which `R` is not `1`: the
series `1` satisfies the hexagon relations. -/
theorem rat_tmul_one :
    HexagonRelations ℚ ℚ ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))
      (1 : (PowerSeries (⨂[ℚ] (_ : Fin 3), UniversalEnvelopingAlgebra ℚ ℚ))ˣ) :=
  have : IsLieAbelian ℚ := isMulCommutative_iff_isLieAbelian.1 inferInstance
  hexagonRelations_one_of_isLieAbelian _

/-- For an abelian Lie algebra, any tensor `t` and any invertible series `c` in `U(g)[[ℏ]]`, the
series `c ⊗ 1 ⊗ c⁻¹` satisfies the hexagon relations. -/
theorem single_of_isLieAbelian [IsLieAbelian g] (t : g ⊗[k] g)
    (c : (PowerSeries (UniversalEnvelopingAlgebra k g))ˣ) :
    HexagonRelations k g t
      (Units.map (PowerSeries.map (PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra k g) 0).toRingHom).toMonoidHom c *
        (Units.map (PowerSeries.map (PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra k g) 2).toRingHom).toMonoidHom
            c)⁻¹) :=
  hexagonRelations_single_of_isLieAbelian t c

/-- For the one-dimensional Lie algebra `ℚ` with the zero tensor, every series `c ⊗ 1 ⊗ c⁻¹`
satisfies the hexagon relations. -/
theorem rat_single :
    ∀ c : (PowerSeries (UniversalEnvelopingAlgebra ℚ ℚ))ˣ,
      HexagonRelations ℚ ℚ (0 : ℚ ⊗[ℚ] ℚ)
        (Units.map (PowerSeries.map (PiTensorProduct.singleAlgHom (R := ℚ)
            (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra ℚ ℚ) 0).toRingHom).toMonoidHom c *
          (Units.map (PowerSeries.map (PiTensorProduct.singleAlgHom (R := ℚ)
            (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra ℚ ℚ) 2).toRingHom).toMonoidHom
              c)⁻¹) :=
  have : IsLieAbelian ℚ := isMulCommutative_iff_isLieAbelian.1 inferInstance
  fun c => hexagonRelations_single_of_isLieAbelian _ c

/-- The source's case: over a field of characteristic zero, a Drinfeld associator of a Lie
algebra with a symmetric invariant tensor `t`, as an invertible series, satisfies the hexagon
relations with `R = exp(ℏ t / 2)`. -/
theorem of_isDrinfeldAssociator {K : Type} [Field K] [CharZero K] {g : Type} [LieRing g]
    [LieAlgebra K g] {t : g ⊗[K] g}
    (Φ : (PowerSeries (⨂[K] (_ : Fin 3), UniversalEnvelopingAlgebra K g))ˣ)
    (h : IsDrinfeldAssociator K g t Φ) : HexagonRelations K g t Φ :=
  (h.isAlgAssociator h.symmInvariant).hexagonRelations h.symmInvariant.1 Φ

/-- The Knizhnik–Zamolodchikov associator `Φ_KZ(ℏ t₁₂, ℏ t₂₃)` of a complex Lie algebra with a
symmetric invariant tensor `t` satisfies the hexagon relations with `R = exp(ℏ t / 2)`. -/
theorem of_kzAssociator {g : Type} [LieRing g] [LieAlgebra ℂ g] {t : g ⊗[ℂ] g}
    (ht : IsSymmInvariantTensor ℂ t)
    (Φ : (PowerSeries (⨂[ℂ] (_ : Fin 3), UniversalEnvelopingAlgebra ℂ g))ˣ)
    (hΦ : (Φ : PowerSeries (⨂[ℂ] (_ : Fin 3), UniversalEnvelopingAlgebra ℂ g)) =
      LieAlgebra.kzAssociator g t) : HexagonRelations ℂ g t Φ :=
  of_isDrinfeldAssociator Φ (hΦ ▸ isDrinfeldAssociator_kzAssociator ht)

/-- Over a commutative `ℚ`-algebra, every symmetric invariant tensor has an invertible series
with constant term `1` that satisfies the hexagon relations. -/
theorem exists_of_isSymmInvariantTensor {t : g ⊗[k] g} (ht : IsSymmInvariantTensor k t) :
    ∃ Φ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ,
      PowerSeries.coeff 0
        (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) = 1 ∧
      HexagonRelations k g t Φ := by
  have h := isAlgAssociator_ratAssociator k g ht
  have hu : IsUnit (ratAssociator k g t) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      h.coeff_zero]
    exact isUnit_one
  exact ⟨hu.unit, h.coeff_zero, IsAlgAssociator.hexagonRelations ht.1 hu.unit h⟩

/-- The rational associator of `𝔤𝔩₂` over `ℚ` with its Casimir tensor `∑ E_{ij} ⊗ E_{ji}`, an
associator of a Lie algebra that is not abelian, satisfies the hexagon relations. -/
theorem gl_two_ratAssociator :
    ∀ Φ : (PowerSeries (⨂[ℚ] (_ : Fin 3),
        UniversalEnvelopingAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)))ˣ,
      (Φ : PowerSeries (⨂[ℚ] (_ : Fin 3),
          UniversalEnvelopingAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ))) =
        ratAssociator ℚ (Matrix (Fin 2) (Fin 2) ℚ)
          (∑ i : Fin 2, ∑ j : Fin 2,
            Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ)) →
      HexagonRelations ℚ (Matrix (Fin 2) (Fin 2) ℚ)
        (∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ))
        Φ := by
  intro Φ hΦ
  have ht := isSymmInvariantTensor_sum_single_tmul_single (Fin 2) ℚ
  have h := isAlgAssociator_ratAssociator ℚ (Matrix (Fin 2) (Fin 2) ℚ) ht
  rw [← hΦ] at h
  exact IsAlgAssociator.hexagonRelations ht.1 Φ h

end Examples

section NonExamples

/-- For `𝔤𝔩₂` over `ℚ` with its Casimir tensor `∑ E_{ij} ⊗ E_{ji}` the series `1` does not
satisfy the hexagon relations: `(id ⊗ Δ)(R) = R₁₃ R₁₂` would make `t₁₂` and `t₁₃` commute, and
then `t₁₂` and `t₂₃`. -/
theorem not_gl_two_one :
    ¬ HexagonRelations ℚ (Matrix (Fin 2) (Fin 2) ℚ)
      (∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ))
      (1 : (PowerSeries (⨂[ℚ] (_ : Fin 3),
        UniversalEnvelopingAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)))ˣ) := by
  intro h
  obtain ⟨-, h2⟩ := hexagonRelations_one_iff.1 h
  rw [map_legs_expHalf, map_legs_expHalf, expHalf_eq_halfExp, PowerSeries.map_halfExp,
    comulAt_one_apply_legPair] at h2
  have h3 : PowerSeries.halfExp ℚ
      (legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 0 2
          (∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ)) +
        legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 0 1
          (∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ))) =
      PowerSeries.halfExp ℚ (legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 0 2
          (∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ))) *
        PowerSeries.halfExp ℚ (legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 0 1
          (∑ i : Fin 2, ∑ j : Fin 2,
            Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ))) := by
    rw [add_comm]
    exact h2
  have hc := (PowerSeries.commute_of_halfExp_add ℚ h3).map
    (legs ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Equiv.swap (0 : Fin 3) 1).toEmbedding)
  rw [legs_apply_legPair, legs_apply_legPair] at hc
  have ht := (isSymmInvariantTensor_sum_single_tmul_single (Fin 2) ℚ).1
  have e := legPair_comm ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 (i := 0) (j := 1) (by decide)
    (∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ))
  rw [ht] at e
  have hc' : Commute
      (legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 1 2
        (∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ)))
      (legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 0 1
        (∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ))) := by
    rw [← e]
    exact hc
  exact legPair_mul_legPair_sub_ne_zero_gl_two (sub_eq_zero.2 hc'.symm.eq)

variable {k : Type} [CommRing k] [Algebra ℚ k] {g : Type} [LieRing g] [LieAlgebra k g]

/-- The series `-1` never satisfies the hexagon relations: their right sides contain an odd
number of factors `Φ` or `Φ⁻¹`, so the constant terms would give `1 = -1`. -/
theorem not_neg_one [Nontrivial k] (t : g ⊗[k] g) :
    ¬ HexagonRelations k g t
      (-1 : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) := by
  intro h
  have h0 := congrArg (PowerSeries.coeff 0) h.comul_left
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul] at h0
  simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    coeff_zero_expHalf, inv_neg_one, Units.val_neg, Units.val_one, map_neg, map_one, mul_one,
    mul_neg, neg_neg] at h0
  have h1 := congrArg (tensorChar 3 (fun _ => (0 : g →ₗ[k] k)) (fun _ _ _ => rfl)) h0
  rw [map_neg, map_one] at h1
  have h2 : algebraMap ℚ k 2 = 0 := by
    rw [map_ofNat]
    linear_combination h1
  exact two_ne_zero ((algebraMap ℚ k).injective (h2.trans (map_zero _).symm))

/-- For the one-dimensional Lie algebra `ℚ` and the zero tensor, the series `c ⊗ 1 ⊗ 1` with
`c = 1 + ℏ x + ⋯`, `x` the generator, does not satisfy the hexagon relations. -/
theorem not_rat_single_zero :
    ∀ c : (PowerSeries (UniversalEnvelopingAlgebra ℚ ℚ))ˣ,
      PowerSeries.constantCoeff (c : PowerSeries (UniversalEnvelopingAlgebra ℚ ℚ)) = 1 →
      PowerSeries.coeff 1 (c : PowerSeries (UniversalEnvelopingAlgebra ℚ ℚ)) = ι ℚ (1 : ℚ) →
      ¬ HexagonRelations ℚ ℚ (0 : ℚ ⊗[ℚ] ℚ)
        (Units.map (PowerSeries.map (PiTensorProduct.singleAlgHom (R := ℚ)
          (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra ℚ ℚ) 0).toRingHom).toMonoidHom c) := by
  intro c hc0 hc1 h
  have h1 := (h.coeff_one (PowerSeries.constantCoeff_map_eq_one _ hc0)).1
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, PowerSeries.coeff_map,
    hc1, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, legs_singleAlgHom] at h1
  have e : (finRotate 3).symm.toEmbedding 0 = 2 ∧
      (Equiv.swap (1 : Fin 3) 2).toEmbedding 0 = 0 := by decide
  rw [e.1, e.2, sub_add_cancel] at h1
  have h2 := congrArg (tensorChar 3 (fun _ => (LinearMap.id : ℚ →ₗ[ℚ] ℚ))
    (fun _ x y => by simp [LieRing.of_associative_ring_bracket, mul_comm])) h1
  rw [← legι_apply, tensorChar_legι, map_zero] at h2
  exact one_ne_zero h2

end NonExamples

section Properties

variable {k : Type} [CommRing k] [Algebra ℚ k] {g : Type} [LieRing g] [LieAlgebra k g]

/-- The linearised hexagon relations: if `Φ = 1 + ℏ φ + ⋯` satisfies the hexagon relations, then
`φ³¹² - φ¹³² + φ = 0` and `φ²³¹ - φ²¹³ + φ = 0`. -/
theorem coeff_one_linearised {t : g ⊗[k] g}
    {Φ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ}
    (h : HexagonRelations k g t Φ)
    (h0 : PowerSeries.constantCoeff
      (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) = 1) :
    legs k g (finRotate 3).symm.toEmbedding (PowerSeries.coeff 1
          (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))) -
        legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding (PowerSeries.coeff 1
          (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))) +
        PowerSeries.coeff 1
          (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) = 0 ∧
      legs k g (finRotate 3).toEmbedding (PowerSeries.coeff 1
          (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))) -
        legs k g (Equiv.swap (0 : Fin 3) 1).toEmbedding (PowerSeries.coeff 1
          (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))) +
        PowerSeries.coeff 1
          (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) = 0 :=
  h.coeff_one h0

end Properties

end LieAlgebra.HexagonRelationsSanity
