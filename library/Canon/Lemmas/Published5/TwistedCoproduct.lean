/-
Every invertible series over `U(g) ⊗ U(g)` twists the coproduct of `U(g)[[ℏ]]`; the action of such a
series up to first order.
-/
import Canon.Lemmas.DrinfeldCategory.TwistFunctor
import Canon.Lemmas.Hadic.TensorSquareBijective
import Mathlib.Algebra.Ring.Action.ConjAct

/-!
# Twists of the coproduct of a universal enveloping algebra

Let `ψ` be an isomorphism of algebras from `A` onto `U(g)[[ℏ]]`, and `J` an invertible series over
`U(g) ⊗ U(g)`.  The algebra `A` has exactly one coproduct that `ψ` carries to the twist
`x ↦ J⁻¹ Δ₀(x) J` of the coproduct `Δ₀` of `U(g)[[ℏ]]`.

For `J = 1 + ℏ x ⊗ y + ⋯` with `x` and `y` in `g`, the action of `J` on the tensor product of two
representations is `1 + ℏ x ⊗ y + ⋯` as well.
-/

universe u v

open PowerSeries
open scoped TensorProduct

namespace Published5

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]
  {A : Type v} [Ring A] [Algebra k⟦X⟧ A]
  (ψ : A ≃ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
  (J : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)

/-- Exactly one map from `A` to its completed tensor square corresponds to the twist by `J` of the
coproduct of `U(g)[[ℏ]]`. -/
theorem existsUnique_twistedCoproduct :
    ∃! Δ : A →ₐ[k⟦X⟧] Hadic.completedTensor k A A, ∀ a : A, Hadic.FormalSeries.toPowerSeries
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
          (Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom (Δ a))) =
      ↑J⁻¹ * PowerSeries.map (UniversalEnvelopingAlgebra.comul k g).toRingHom
        (Hadic.FormalSeries.toPowerSeries (ψ a)) * ↑J := by
  let J' : (Hadic.FormalSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ :=
    Units.mapEquiv Hadic.FormalSeries.toPowerSeries.symm.toMulEquiv J
  let c := MulSemiringAction.toAlgHom k⟦X⟧
    (Hadic.FormalSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
    (ConjAct.toConjAct J'⁻¹)
  have hc : ∀ x, Hadic.FormalSeries.toPowerSeries (c x) =
      ↑J⁻¹ * Hadic.FormalSeries.toPowerSeries x * ↑J := fun x => rfl
  let E := AlgEquiv.ofBijective (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g))
    (Hadic.FormalSeries.tensorSquare_bijective k (UniversalEnvelopingAlgebra k g))
  have h1 : ∀ z, Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom
      (Hadic.completedTensorMap k ψ.symm.toAlgHom ψ.symm.toAlgHom z) = z := fun z => by
    rw [← AlgHom.comp_apply, ← Hadic.completedTensorMap_comp]
    have h : ψ.toAlgHom.comp ψ.symm.toAlgHom = AlgHom.id k⟦X⟧ _ :=
      AlgHom.ext fun x => ψ.apply_symm_apply x
    rw [h, Hadic.completedTensorMap_id, AlgHom.id_apply]
  have h2 : ∀ z, Hadic.completedTensorMap k ψ.symm.toAlgHom ψ.symm.toAlgHom
      (Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom z) = z := fun z => by
    rw [← AlgHom.comp_apply, ← Hadic.completedTensorMap_comp]
    have h : ψ.symm.toAlgHom.comp ψ.toAlgHom = AlgHom.id k⟦X⟧ _ :=
      AlgHom.ext fun x => ψ.symm_apply_apply x
    rw [h, Hadic.completedTensorMap_id, AlgHom.id_apply]
  refine ⟨(Hadic.completedTensorMap k ψ.symm.toAlgHom ψ.symm.toAlgHom).comp
    (E.symm.toAlgHom.comp (c.comp ((Hadic.FormalSeries.map
      (UniversalEnvelopingAlgebra.comul k g)).comp ψ.toAlgHom))), fun a => ?_,
    fun Δ' h => AlgHom.ext fun a => ?_⟩
  · refine (congrArg Hadic.FormalSeries.toPowerSeries ((congrArg _ (h1 _)).trans
      (E.apply_symm_apply _))).trans (hc _)
  · refine (h2 (Δ' a)).symm.trans (congrArg _ (E.injective ?_))
    exact (Hadic.FormalSeries.toPowerSeries.injective ((h a).trans (hc _).symm)).trans
      (E.apply_symm_apply _).symm

open TopologicallyFreeLieModule UniversalEnvelopingAlgebra

attribute [local instance] LieRing.ofAssociativeRing

variable {X Y : TopologicallyFreeLieModule k g}
  {F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}

/-- A series with constant term `1` acts on a tensor product by a series with constant term `1`. -/
theorem coeff_zero_actSeries₂ (h₀ : PowerSeries.coeff 0 F = 1) :
    PowerSeries.coeff 0 (actSeries₂ X Y F) = 1 := by
  change PowerSeries.coeff 0 (PowerSeries.extend (act₂ X Y).toRingHom F) = _
  rw [PowerSeries.coeff_extend, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, h₀, map_one,
    PowerSeries.coeff_zero_one]

/-- The action of `1 + ℏ x ⊗ y + ⋯` on the tensor product of two representations that do not involve
`ℏ` has the action of `x` and `y` on the two factors as its term of first order. -/
theorem coeff_one_actSeries₂ {a : g →ₗ[k] Module.End k X.V} {b : g →ₗ[k] Module.End k Y.V}
    (hX : ∀ x, X.ρ x = PowerSeries.C (a x)) (hY : ∀ y, Y.ρ y = PowerSeries.C (b y)) {x y : g}
    (h₀ : PowerSeries.coeff 0 F = 1)
    (h₁ : PowerSeries.coeff 1 F = legι k g 2 0 x * legι k g 2 1 y) :
    PowerSeries.coeff 1 (actSeries₂ X Y F) = TensorProduct.map (a x) (b y) := by
  have h₂ : act₂ X Y (legι k g 2 0 x * legι k g 2 1 y) =
      PowerSeries.C (TensorProduct.map (a x) (b y)) := by
    rw [map_mul, act₂_legι_zero, act₂_legι_one, hX, hY, PowerSeries.mapAlgHom_apply,
      PowerSeries.mapAlgHom_apply, PowerSeries.map_C, PowerSeries.map_C, ← map_mul]
    exact congrArg _ (TensorProduct.ext' fun v w => rfl)
  change PowerSeries.coeff 1 (PowerSeries.extend (act₂ X Y).toRingHom F) = _
  rw [PowerSeries.coeff_extend, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, h₀, h₁]
  change PowerSeries.coeff 1 (act₂ X Y 1) + PowerSeries.coeff 0 (act₂ X Y _) = _
  rw [h₂, map_one, PowerSeries.coeff_zero_C, PowerSeries.coeff_one, if_neg one_ne_zero, zero_add]

end Published5
