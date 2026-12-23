import Canon.Export.QuantumGroup.LevelCategoryUnitary.Proofs
import Canon.Lemmas.FurtherTheorems.VerlindeTilting.Ribbon
import Canon.Lemmas.QuantumGroup.LevelArithmetic
import Canon.Lemmas.RootSystem.TypeAHighest
import Canon.Lemmas.RootSystem.TypeASimple
import Canon.Lemmas.TensorCat.Equivalence.Modular

/-!
# The Verlinde category of quantum `sl₂` is unitary

At `s = exp (2 π i / (4 ℓ))`, so at `q = s ^ 2 = exp (π i / ℓ)`, the Verlinde category is `SU(2)` at
level `ℓ - 2`.  It is ribbon equivalent to a unitary modular category.

## Main result

* `QuantumSl2.VerlindeCat.exists_isUnitaryModular`
-/

open CategoryTheory TensorCat QuantumGroup QuantumGroup.CartanDatum

namespace QuantumSl2.VerlindeCat

/-- **`SU(2)` at level `ℓ - 2` is a unitary modular category**: some unitary modular category, with
a unitary twist of positive dimensions, is ribbon equivalent to the Verlinde category at
`s = exp (2 π i / (4 ℓ))`. -/
theorem exists_isUnitaryModular {s : ℂˣ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (4 * ℓ))) :
    ∃ (U : Type 1) (_ : Category.{0} U) (_ : Preadditive U) (_ : Linear ℂ U)
      (_ : MonoidalCategory U) (_ : BraidedCategory U) (_ : RightRigidCategory U)
      (_ : IsFusion ℂ U) (_ : TensorCat.DaggerCategory U) (η : 𝟭 U ≅ 𝟭 U),
      IsUnitaryModular U ∧
        (∀ X : U, TensorCat.DaggerCategory.dagger (η.hom.app X) = η.inv.app X) ∧
        (∀ X : U, Simple X → ∃ d : ℝ, 0 < d ∧ ribbonScalarDim ℂ η X = (d : ℂ)) ∧
        IsRibbonEquivalent ℂ η (VerlindeCat.twist s) := by
  obtain ⟨_, _, θ, hθ, U, _, _, _, _, _, _, _, _, _, _, η, F, _, hU, hη, hd, hp, _, _, _, ht, -⟩ :=
    Export.exists_levelCategory_isUnitaryModular_proved (CartanDatum.typeA 1)
      (isSimple_typeA le_rfl) ℓ (by rwa [typeA_dualCoxeterNumber]) s (by
        rw [hs, typeA_lacingNumber le_rfl, index_typeA_one]
        congr 1
        push_cast
        ring)
  exact ⟨U, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, η, hU, hd, hp,
    (IsRibbonEquivalent.of_preservesTwist F ⟨inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance⟩ hη.1.2 ht).trans
      (FurtherTheorems.VerlindeTilting.isRibbonEquivalent_quantumGroupCategory hθ).symm⟩

end QuantumSl2.VerlindeCat
