/-
The twist of an object that centralizes its dual.
-/
import Canon.Lemmas.TensorCat.TwistCentralize
import Canon.Lemmas.TensorCat.TwistScalar

/-!
# The twist of an object that centralizes its dual

* `TensorCat.IsRibbon.twistScalar_sq_eq_one_of_centralize_rightDual`: in a ribbon category, an
  object `X` whose endomorphisms are scalars and whose double braiding with its dual is the
  identity has `θ_X ^ 2 = 1`.  Indeed `θ_{X ⊗ X^*} = θ_X ⊗ θ_{X^*} = θ_X ^ 2`, and the
  coevaluation `𝟙 ⟶ X ⊗ X^*`, which is not zero, is fixed by the twist.

In particular, on a braided category with a ribbon structure whose scalar on some such object
does not square to `1`, the identity of the identity functor is not a twist.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [MonoidalPreadditive C] [BraidedCategory C]
  [MonoidalLinear k C]

/-- In a ribbon category, an object `X` with endomorphism ring `k` that centralizes its dual,
the double braiding of `X` and `X^*` being the identity, has `θ_X ^ 2 = 1`. -/
theorem IsRibbon.twistScalar_sq_eq_one_of_centralize_rightDual {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ)
    {X : C} (hX : Function.Bijective (algebraMap k (End X))) (hc : Centralize X (Xᘁ : C)) :
    twistScalar k θ X ^ 2 = 1 := by
  set a := twistScalar k θ X with ha
  have h1 : θ.hom.app X = a • 𝟙 X := (twistScalar_smul_id k θ hX).symm
  have h2 : θ.hom.app (Xᘁ : C) = a • 𝟙 (Xᘁ : C) := by
    rw [← h.2 X, ← rightAdjointMate_smul_id, h1]
  have h3 : θ.hom.app (X ⊗ (Xᘁ : C)) = (a * a) • 𝟙 (X ⊗ (Xᘁ : C)) := by
    rw [h.1.app_tensor_of_centralize hc, h1, h2, tensorHom_def, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]
    simp
  have hnat : η_ X (Xᘁ : C) ≫ θ.hom.app (X ⊗ (Xᘁ : C)) = θ.hom.app (𝟙_ C) ≫ η_ X (Xᘁ : C) :=
    θ.hom.naturality (η_ X (Xᘁ : C))
  rw [h3, h.1.app_unit, Linear.comp_smul, Category.comp_id] at hnat
  have hfix : (a * a) • η_ X (Xᘁ : C) = η_ X (Xᘁ : C) := hnat.trans (Category.id_comp _)
  have hη : η_ X (Xᘁ : C) ≠ 0 := by
    intro h0
    have hz := ExactPairing.evaluation_coevaluation X (Xᘁ : C)
    rw [h0, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp] at hz
    have h4 : 𝟙 X = (λ_ X).inv ≫ ((λ_ X).hom ≫ (ρ_ X).inv) ≫ (ρ_ X).hom := by simp
    rw [← hz, Limits.zero_comp, Limits.comp_zero] at h4
    exact id_ne_zero_of_bijective_algebraMap hX h4
  have h6 : (a * a - 1) • η_ X (Xᘁ : C) = 0 := by
    rw [sub_smul, one_smul, hfix, sub_self]
  rcases smul_eq_zero.mp h6 with h7 | h7
  · rw [pow_two]
    exact sub_eq_zero.mp h7
  · exact absurd h7 hη

end TensorCat
