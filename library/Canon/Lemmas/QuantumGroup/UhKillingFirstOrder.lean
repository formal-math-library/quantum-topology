/-
The first-order term of `R₂₁ R` in the Drinfeld–Jimbo quantum group.
-/
import Canon.Lemmas.DrinfeldCategory.TwistPackageOpForm
import Canon.Lemmas.Lie.NormalisedCasimir
import Canon.Lemmas.Lie.Split.Weight
import Canon.Lemmas.QuantumGroup.RMatrix.QuasiCartan
import Canon.Lemmas.QuantumGroup.RMatrix.QuasiHexagon

/-!
# The first-order term of `R₂₁ R`

Let `(F, ψ)` be a twist package of `QuantumGroup.UhB k C t` for a Lie algebra `g`, a symmetric
tensor `τ` of `g ⊗ g` and the universal R-matrix `R = D Θ⁻¹`: an isomorphism `ψ` of `U_h(𝔤)` onto
`U(g)[[ℏ]]` and a series `F = 1 + ⋯` such that `ψ ⊗̂ ψ` carries `R` to `F₂₁ exp(ℏ τ / 2) F⁻¹`.
Then `ψ ⊗̂ ψ` carries `R₂₁ R` to `F exp(ℏ τ) F⁻¹`, which is `1 + ℏ τ` modulo `ℏ²`.

## Main results

* `QuantumGroup.UhB.IsTwistPackageOp.toPowerSeries_tensorSquare_comm_mul`: the series of the
  image of `R₂₁ R` is `F exp(ℏ τ / 2)² F⁻¹`.
* `QuantumGroup.UhB.IsTwistPackageOp.exists_tensorSquare_comm_mul_eq`: it is
  `1 + ℏ (τ₁₂ + ℏ Y)` for a series `Y`.
* `QuantumGroup.UhB.exists_algEquiv_formalSeries_comm_mul_eq`: for Chevalley generators of a Lie
  algebra of finite dimension over a field of characteristic zero and the parameter `c` with
  `κ(hᵢ, hᵢ) c dᵢ = 1` for the Killing form `κ`, there is an isomorphism `ψ` of `U_h(𝔤)` onto
  `U(g)[[ℏ]]` that is the identity on the generators modulo `ℏ` and carries `R₂₁ R` to
  `1 + ℏ t` modulo `ℏ²`, for the Casimir tensor `t` of the Killing form.
-/

open scoped TensorProduct

open PowerSeries UniversalEnvelopingAlgebra

universe u v

namespace PowerSeries

variable {S : Type*} [Ring S]

/-- The coefficient of `X` in a product of two power series over a ring, commutative or not. -/
theorem coeff_one_mul_of_ring (φ ψ : S⟦X⟧) :
    coeff 1 (φ * ψ) = constantCoeff φ * coeff 1 ψ + coeff 1 φ * constantCoeff ψ := by
  have h : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
  rw [coeff_mul, h, Finset.sum_insert (by decide), Finset.sum_singleton,
    coeff_zero_eq_constantCoeff]

/-- A power series with constant coefficient `1` is `1 + X (a + X Y)`, where `a` is its
coefficient of `X`. -/
theorem exists_eq_one_add_X_mul_of_constantCoeff_eq_one {φ : S⟦X⟧} (h : constantCoeff φ = 1) :
    ∃ Y : S⟦X⟧, φ = 1 + X * (C (coeff 1 φ) + X * Y) := by
  refine ⟨mk fun n => coeff (n + 2) φ, ?_⟩
  ext n
  rcases n with _ | _ | n
  · rw [map_add, coeff_zero_X_mul, add_zero, coeff_zero_one, coeff_zero_eq_constantCoeff_apply, h]
  · rw [map_add, coeff_succ_X_mul, map_add, coeff_zero_X_mul, add_zero, coeff_zero_C, coeff_one,
      if_neg (by decide), zero_add, zero_add]
  · rw [map_add, coeff_succ_X_mul, map_add, coeff_succ_X_mul, coeff_mk, coeff_C,
      if_neg (Nat.succ_ne_zero n), zero_add, coeff_one, if_neg (by omega), zero_add]

/-- For a unit `F` with constant coefficient `1` and a series `e` with constant coefficient `1`,
the conjugate `F e² F⁻¹` has constant coefficient `1` and its coefficient of `X` is twice that
of `e`. -/
theorem coeff_unit_mul_mul_inv {F : (S⟦X⟧)ˣ} (hF : constantCoeff (F : S⟦X⟧) = 1) {e : S⟦X⟧}
    (he : constantCoeff e = 1) :
    constantCoeff ((F : S⟦X⟧) * (e * e) * ((F⁻¹ : (S⟦X⟧)ˣ) : S⟦X⟧)) = 1 ∧
      coeff 1 ((F : S⟦X⟧) * (e * e) * ((F⁻¹ : (S⟦X⟧)ˣ) : S⟦X⟧)) = coeff 1 e + coeff 1 e := by
  have h1 : constantCoeff (((F⁻¹ : (S⟦X⟧)ˣ) : S⟦X⟧)) = 1 := by
    have h := congrArg constantCoeff (Units.mul_inv F)
    rwa [map_mul, hF, one_mul, map_one] at h
  have h2 : coeff 1 (((F⁻¹ : (S⟦X⟧)ˣ) : S⟦X⟧)) = -coeff 1 (F : S⟦X⟧) := by
    have h := congrArg (coeff 1) (Units.mul_inv F)
    rw [coeff_one_mul_of_ring, hF, h1, one_mul, mul_one, coeff_one, if_neg one_ne_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  refine ⟨by rw [map_mul, map_mul, map_mul, hF, he, h1, one_mul, one_mul, one_mul], ?_⟩
  rw [coeff_one_mul_of_ring, coeff_one_mul_of_ring, coeff_one_mul_of_ring, map_mul, map_mul, hF,
    he, h1, h2]
  noncomm_ring

end PowerSeries

namespace QuantumGroup

namespace UhB

section Package

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type u} [CommRing k] [Algebra ℚ k]
  {C : CartanDatum I} {t : k⟦X⟧} {g : Type v} [LieRing g] [LieAlgebra k g]
  {hC : C.IsFiniteType} {τ : g ⊗[k] g} {w : List I}
  {F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ}
  {ψ : UhB k C t ≃ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)}

/-- In a twist package `(F, ψ)` for a symmetric tensor `τ`, the series of the image under
`ψ ⊗̂ ψ` of `R₂₁ R` is `F exp(ℏ τ / 2)² F⁻¹`: the conjugate by `F` of `exp(ℏ τ)`. -/
theorem IsTwistPackageOp.toPowerSeries_tensorSquare_comm_mul
    (h : IsTwistPackageOp k C t g hC τ w F ψ) (hτ : TensorProduct.comm k g g τ = τ) :
    Hadic.FormalSeries.toPowerSeries
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
          (Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom
            (Hadic.completedTensorComm k _ _ (rMatrixOp k C t hC w) * rMatrixOp k C t hC w))) =
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          (expHalf k g τ * expHalf k g τ) *
        ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
  have h1 : PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
        ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
      PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
        (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  rw [map_mul, map_mul, map_mul, toPowerSeries_tensorSquare_map_completedTensorComm, h.rMatrix,
    map_mul, map_mul, map_legs_swap_map_legs_swap, map_legs_swap_expHalf k g hτ]
  calc (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) * expHalf k g τ *
        PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        (PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
            (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          expHalf k g τ *
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
      = (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) * expHalf k g τ *
          (PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
            ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
              PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
            PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
              (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) *
          expHalf k g τ *
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
        simp only [mul_assoc]
    _ = _ := by
        rw [h1, mul_one]
        simp only [mul_assoc]

/-- **The first-order term of `R₂₁ R` in a twist package.**  In a twist package `(F, ψ)` for a
symmetric tensor `τ`, the series of the image under `ψ ⊗̂ ψ` of `R₂₁ R` is `1 + ℏ (τ₁₂ + ℏ Y)`
for a series `Y`: modulo `ℏ²` it is `1 + ℏ τ`. -/
theorem IsTwistPackageOp.exists_tensorSquare_comm_mul_eq
    (h : IsTwistPackageOp k C t g hC τ w F ψ) (hτ : TensorProduct.comm k g g τ = τ) :
    ∃ Y : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g),
      Hadic.FormalSeries.toPowerSeries
          (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
            (Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom
              (Hadic.completedTensorComm k _ _ (rMatrixOp k C t hC w) *
                rMatrixOp k C t hC w))) =
        1 + PowerSeries.X * (PowerSeries.C (legPair k g 2 0 1 τ) + PowerSeries.X * Y) := by
  have he : constantCoeff (expHalf k g τ) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_zero_expHalf]
  have hF : constantCoeff (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
      1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, h.coeff_zero]
  obtain ⟨h0, h1⟩ := coeff_unit_mul_mul_inv hF he
  obtain ⟨Y, hY⟩ := exists_eq_one_add_X_mul_of_constantCoeff_eq_one h0
  refine ⟨Y, ?_⟩
  rw [h.toPowerSeries_tensorSquare_comm_mul hτ, hY, h1, coeff_one_expHalf, ← add_smul,
    ← map_add]
  norm_num

end Package

section Killing

variable {I : Type} [Fintype I] [DecidableEq I]

/-- **The theorem of Drinfeld and Jimbo over the rational numbers.**  For a Cartan datum of
finite type and a reduced word `w` of the longest element of the Weyl group, the product `R̃ R̊`
of the root part along `w` and the Cartan part is a universal R-matrix of `U_h(𝔤)` over `ℚ` at
the parameter `-1`. -/
theorem isUniversalRMatrix_quasi_mul_cartan_rat (C : CartanDatum I) (hC : C.IsFiniteType)
    {w : List I} (hw : C.IsLongestWord w) :
    Hadic.IsUniversalRMatrix ℚ (comul ℚ C (-1))
      (rMatrix.quasi ℚ C (-1) w * rMatrix.cartan ℚ C (-1) 1) := by
  have ht : constantCoeff (-1 : ℚ⟦X⟧) ≠ 0 := by
    rw [map_neg, map_one]
    exact neg_ne_zero.mpr one_ne_zero
  have h₀ := isUniversalRMatrix_mul_cartan ℚ (-1 : ℚ⟦X⟧) hC.isUnit_det_pairing
    (rMatrix.isUnit_quasi ℚ C (-1) w) (rMatrix.quasi_mul_H ℚ C (-1) w)
    (rMatrix.quasi_mul_E ℚ C (-1) ht hw) (rMatrix.quasi_mul_F ℚ C (-1) ht hw)
    (rMatrix.isTwistedBicharacter_quasi ℚ C (-1) ht hw)
  have e : rMatrix.cartan ℚ C (-1) (-(-1)) = rMatrix.cartan ℚ C (-1) 1 :=
    congrArg (rMatrix.cartan ℚ C (-1)) (neg_neg 1)
  rwa [e] at h₀

variable {K : Type u} [Field K] [Algebra ℚ K] {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra K 𝔤]
  [FiniteDimensional K 𝔤] {𝔥 : LieSubalgebra K 𝔤}

/-- **`R₂₁ R = 1 + ℏ t + O(ℏ²)` for the Killing form.**  Let `𝔤` be a Lie algebra of finite
dimension over a field of characteristic zero with Chevalley generators `b` whose Cartan matrix
is that of a Cartan datum `C` of finite type, `κ` its Killing form and `c ≠ 0` a scalar with
`κ(hᵢ, hᵢ) c dᵢ = 1` for all `i`.  Then there are an isomorphism `ψ` of the algebra `U_h(𝔤)` at
the parameter `c` onto `U(𝔤)[[ℏ]]` and a series `Y` such that `ψ ⊗̂ ψ` carries `R₂₁ R`, for the
universal R-matrix `R = D Θ⁻¹` along a reduced word of the longest element, to
`1 + ℏ (t₁₂ + ℏ Y)`, where `t` is the Casimir tensor of `κ`; the constant terms of `ψ(Eᵢ)`,
`ψ(Fᵢ)`, `ψ(Hᵢ)` are the generators `eᵢ`, `fᵢ`, `hᵢ` of `𝔤`. -/
theorem exists_algEquiv_formalSeries_comm_mul_eq (b : LieAlgebra.Basis I 𝔥) (C : CartanDatum I)
    (hb : ∀ i j, b.A i j = C.cartan j i) (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w) {c : K} (hc0 : c ≠ 0)
    (hc : ∀ i, killingForm K 𝔤 (b.h i) (b.h i) * (c * C.d i) = 1) :
    ∃ (ψ : UhB K C (PowerSeries.C c) ≃ₐ[K⟦X⟧]
        Hadic.FormalSeries (UniversalEnvelopingAlgebra K 𝔤))
      (Y : PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K 𝔤)),
      Hadic.FormalSeries.toPowerSeries
          (Hadic.FormalSeries.tensorSquare K (UniversalEnvelopingAlgebra K 𝔤)
            (Hadic.completedTensorMap K ψ.toAlgHom ψ.toAlgHom
              (Hadic.completedTensorComm K _ _ (rMatrixOp K C (PowerSeries.C c) hC w) *
                rMatrixOp K C (PowerSeries.C c) hC w))) =
        1 + PowerSeries.X *
          (PowerSeries.C (legPair K 𝔤 2 0 1 (LieAlgebra.casimirTensor (killingForm K 𝔤))) +
            PowerSeries.X * Y) ∧
      (∀ i, constantCoeff (Hadic.FormalSeries.toPowerSeries
          (ψ (UhB.E K C (PowerSeries.C c) i))) = UniversalEnvelopingAlgebra.ι K (b.e i)) ∧
      (∀ i, constantCoeff (Hadic.FormalSeries.toPowerSeries
          (ψ (UhB.F K C (PowerSeries.C c) i))) = UniversalEnvelopingAlgebra.ι K (b.f i)) ∧
      ∀ i, constantCoeff (Hadic.FormalSeries.toPowerSeries
          (ψ (UhB.H K C (PowerSeries.C c) i))) = UniversalEnvelopingAlgebra.ι K (b.h i) := by
  have : CharZero K := algebraRat.charZero K
  have : LieAlgebra.IsKilling K 𝔤 := b.isKilling C hb hC
  have hB := LieAlgebra.bijective_of_nondegenerate
    (LieAlgebra.IsKilling.killingForm_nondegenerate K 𝔤)
  have hsymm : (killingForm K 𝔤).IsSymm :=
    LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm K 𝔤 𝔤)
  have hinv : (killingForm K 𝔤).lieInvariant 𝔤 := LieModule.traceForm_lieInvariant K 𝔤 𝔤
  obtain ⟨F, ψ, h, hE, hF, hH⟩ := exists_isTwistPackageOp_of_rat C hC b hb (killingForm K 𝔤) hB
    hsymm hinv c hc (isUnit_iff_ne_zero.mpr hc0) w hw
    (isUniversalRMatrix_quasi_mul_cartan_rat C hC hw)
  obtain ⟨Y, hY⟩ := h.exists_tensorSquare_comm_mul_eq
    (LieAlgebra.comm_casimirTensor_of_isSymm (killingForm K 𝔤) hsymm)
  exact ⟨ψ, Y, hY, hE, hF, hH⟩

end Killing

end UhB

end QuantumGroup
