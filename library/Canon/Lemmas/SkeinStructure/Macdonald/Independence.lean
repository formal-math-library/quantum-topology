/-
Two of three indeterminates as independent parameters.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.Parameters

/-!
# Independent parameters from indeterminates

A field to which `ℚ(r, v)` maps has `r²` and `v` as independent parameters, and `ℚ(r, v)` maps to
`ℚ(σ, σ̄, w)` with `r ↦ σ` and `v ↦ σ̄`.

## Main results

* `SkeinStructure.Macdonald.independentParameters_of_ringHom`: the independence.
* `SkeinStructure.Macdonald.exists_ringHom_of_three`: the map.
-/

noncomputable section

open MvPolynomial DAHA.TypeA

namespace SkeinStructure.Macdonald

/-- The images of two indeterminates give independent parameters. -/
theorem independentParameters_of_ringHom {K : Type*} [Field K]
    (f : FractionRing (MvPolynomial (Fin 2) ℚ) →+* K) {r v : Kˣ}
    (hr : f (algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0)) = r)
    (hv : f (algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1)) = v) :
    IndependentParameters (r ^ 2) v := by
  set F := FractionRing (MvPolynomial (Fin 2) ℚ)
  have h0 : ∀ i : Fin 2, (algebraMap (MvPolynomial (Fin 2) ℚ) F (X i)) ≠ 0 := fun i =>
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero i)
  let r₀ : Fˣ := Units.mk0 _ (h0 0)
  let v₀ : Fˣ := Units.mk0 _ (h0 1)
  have h := (independentParameters_sq_variables (r := r₀) (v := v₀) rfl rfl).map'
    f.toAddMonoidHom.toIntLinearMap (LinearMap.ker_eq_bot.2 f.injective)
  show LinearIndependent ℤ _
  convert h using 1
  · funext p
    simp [r₀, v₀, ← hr, ← hv, map_zpow₀]
    rfl
  all_goals rfl

/-- `ℚ(r, v)` maps to the field of fractions of `ℚ[X₀, X₁, X₂]` by `r ↦ X₀` and `v ↦ X₁`. -/
theorem exists_ringHom_of_three {L : Type*} [Field L] [_root_.Algebra (MvPolynomial (Fin 3) ℚ) L]
    [IsFractionRing (MvPolynomial (Fin 3) ℚ) L] :
    ∃ f : FractionRing (MvPolynomial (Fin 2) ℚ) →+* L,
      f (algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0)) =
          algebraMap (MvPolynomial (Fin 3) ℚ) L (X 0) ∧
        f (algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1)) =
          algebraMap (MvPolynomial (Fin 3) ℚ) L (X 1) := by
  have hg : Function.Injective ((algebraMap (MvPolynomial (Fin 3) ℚ) L).comp
      (rename (![0, 1] : Fin 2 → Fin 3) :
        MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ).toRingHom) :=
    (IsFractionRing.injective _ L).comp
      (rename_injective _ fun a b h => by fin_cases a <;> fin_cases b <;> simp_all)
  refine ⟨IsFractionRing.lift hg, ?_, ?_⟩ <;> simp [IsFractionRing.lift_algebraMap]

end SkeinStructure.Macdonald

end
