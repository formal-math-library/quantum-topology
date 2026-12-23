/-
The integral of the coend of a factorizable ribbon category.
-/
import Canon.Lemmas.TensorCat.FactorizableUnimodular
import Canon.Lemmas.TensorCat.RadfordFourth.TensorCategory
import Canon.Lemmas.TensorCat.Shimizu.Nondegenerate
import Canon.Lemmas.TensorCat.Shimizu.TransparentTrivial
import Canon.Lemmas.TensorCat.UnimodularIntegral

/-!
# Factorizable ribbon categories have integrals

For a ribbon finite tensor category over an algebraically closed field, a non-degenerate pairing
of the coend makes the Müger centre trivial, so the category is unimodular and the coend has a
nonzero two-sided integral.

* `TensorCat.isDistinguishedInvertible_unit_of_isNondegeneratePairing`: unimodularity.
* `TensorCat.exists_twoSidedIntegral_of_isNondegeneratePairing`: the integral.
-/

universe v

namespace TensorCat

open CategoryTheory Limits MonoidalCategory

variable (k : Type v) [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsTensor k C]
  [IsFiniteAbelian k C] [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C}
  {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} {ω : F ⊗ F ⟶ 𝟙_ C}

include k in
/-- A non-degenerate pairing of the coend of a ribbon finite tensor category makes the unit the
socle of its projective cover. -/
theorem isDistinguishedInvertible_unit_of_isNondegeneratePairing (hθ : IsRibbon θ)
    (hF : IsDualCoend (𝟭 C) F i)
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hnd : IsNondegeneratePairing ω) : IsDistinguishedInvertible (𝟙_ C) := by
  have := isFiniteTensorCategory_of_isTensor k C
  have := simple_tensorUnit_of_isTensor k C
  exact isDistinguishedInvertible_unit_of_hasTrivialMugerCenter k hθ
    (hasTrivialMugerCenter_of_injective_pairing (k := k) hF hω
      (isWeaklyFactorizablePairing_of_isNondegeneratePairing hnd).1)

include k in
/-- The coend of a ribbon finite tensor category with non-degenerate pairing has a nonzero
two-sided integral. -/
theorem exists_twoSidedIntegral_of_isNondegeneratePairing (hθ : IsRibbon θ)
    (hF : IsDualCoend (𝟭 C) F i)
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hnd : IsNondegeneratePairing ω) {m : F ⊗ F ⟶ F} (hm : IsDualCoendMul (𝟭 C) hF m)
    {e : F ⟶ 𝟙_ C} (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X) :
    ∃ Λ : 𝟙_ C ⟶ F, Λ ≠ 0 ∧ IsTwoSidedIntegral m e Λ := by
  have := isFiniteTensorCategory_of_isTensor k C
  have := simple_tensorUnit_of_isTensor k C
  exact exists_twoSidedIntegral_coend k
    (isDistinguishedInvertible_unit_of_isNondegeneratePairing k hθ hF hω hnd) hF hω hnd hm he

end TensorCat
