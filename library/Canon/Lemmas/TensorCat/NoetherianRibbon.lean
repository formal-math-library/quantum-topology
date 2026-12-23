/-
The scalars of noetherian abelian ribbon categories.
-/
import Canon.CategoryTheory.Monoidal.Ribbon.Coend
import Canon.TensorCat.NoetherianRibbon

/-!
# The scalars of noetherian abelian ribbon categories

In the source a noetherian abelian ribbon category is linear over the field of endomorphisms of the
unit object, which act by the tensor product.  Here the scalars are a given field, which the
conditions identify with those endomorphisms.

## Main results

* `TensorCat.isNoetherianAbelianRibbon_iff_end_unit`
* `TensorCat.isNoetherianAbelianRibbon_iff_standingSetting`: the same setting as a class.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- In a braided category the endomorphisms of the unit object act in the same way from both
sides. -/
theorem end_unit_whisker_eq [BraidedCategory C] (a : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    (ρ_ X).inv ≫ X ◁ a ≫ (ρ_ X).hom = (λ_ X).inv ≫ a ▷ X ≫ (λ_ X).hom := by
  rw [← braiding_rightUnitor, BraidedCategory.braiding_naturality_left_assoc,
    leftUnitor_inv_braiding_assoc]

/-- **The scalars are the endomorphisms of the unit object**: a noetherian abelian ribbon category
with finite-dimensional morphism spaces is an abelian ribbon category with additive tensor product
whose scalars correspond to the endomorphisms of the unit object, all of them squares, and act on
morphisms by the tensor product; its objects are noetherian, its morphism spaces have finite
dimension and the isomorphism classes of its objects form a set. -/
theorem isNoetherianAbelianRibbon_iff_end_unit {k : Type w} [Field k] [Preadditive C] [Linear k C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} :
    IsNoetherianAbelianRibbon k θ ↔ IsRibbon θ ∧ (∃ a : Abelian C, a.toPreadditive = ‹_›) ∧
      MonoidalPreadditive C ∧ (∃ e : k ≃+* End (𝟙_ C), ∀ (a : k) {X Y : C} (f : X ⟶ Y),
        a • f = (λ_ X).inv ≫ ((e a : 𝟙_ C ⟶ 𝟙_ C) ⊗ₘ f) ≫ (λ_ Y).hom) ∧
      (∀ a : End (𝟙_ C), IsSquare a) ∧ (∀ X Y : C, Module.Finite k (X ⟶ Y)) ∧
      (∀ X : C, IsNoetherianObject X) ∧ Small.{v} (Skeleton C) := by
  constructor
  · rintro ⟨h1, h2, ⟨_, _⟩, h4, h5, h⟩
    let e : k ≃+* End (𝟙_ C) := RingEquiv.ofBijective (algebraMap k _) h4
    refine ⟨h1, h2, inferInstance, ⟨e, fun a X Y f => ?_⟩, fun a => ?_, h⟩
    · have he : (e a : 𝟙_ C ⟶ 𝟙_ C) = a • 𝟙 _ := Algebra.algebraMap_eq_smul_one a
      rw [he, MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, id_whiskerRight]
      simp
    · obtain ⟨b, rfl⟩ := e.surjective a
      exact (h5 b).map e
  · rintro ⟨h1, h2, _, ⟨e, he⟩, h5, h⟩
    have hs (a : k) {X Y : C} (f : X ⟶ Y) :
        a • f = ((λ_ X).inv ≫ (e a : 𝟙_ C ⟶ 𝟙_ C) ▷ X ≫ (λ_ X).hom) ≫ f := by
      simp [he, MonoidalCategory.tensorHom_def]
    have hL : MonoidalLinear k C := by
      refine ⟨fun X Y Z a f => ?_, fun a Y Z f X => ?_⟩
      · rw [hs, hs, ← end_unit_whisker_eq, ← end_unit_whisker_eq]
        simp
      · rw [hs, hs]
        simp
    have hb (a : k) : algebraMap k (End (𝟙_ C)) a = e a := by
      refine (Algebra.algebraMap_eq_smul_one a).trans ((hs a (𝟙 (𝟙_ C))).trans ?_)
      rw [← end_unit_whisker_eq]
      simp [unitors_equal, unitors_inv_equal]
    refine ⟨h1, h2, ⟨_, hL⟩, (funext hb : ⇑(algebraMap k (End (𝟙_ C))) = e) ▸ e.bijective,
      fun a => ?_, h⟩
    simpa using (h5 (e a)).map e.symm

/-- A ribbon category whose twist is `θ` is a noetherian abelian ribbon category with
finite-dimensional morphism spaces exactly when it satisfies the class of conditions
`RibbonCategory.StandingSetting`. -/
theorem isNoetherianAbelianRibbon_iff_standingSetting {k : Type w} [Field k] [BraidedCategory C]
    [RigidCategory C] [RibbonCategory C] [Abelian C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : ∀ X : C, θ.hom.app X = (BalancedCategory.twist X).hom) :
    IsNoetherianAbelianRibbon k θ ↔ RibbonCategory.StandingSetting k C := by
  have hr : IsRibbon θ := by
    refine ⟨fun X Y => ?_, fun X => ?_⟩
    · simp only [hθ, BalancedCategory.twist_tensor]
    · simp only [hθ, RibbonCategory.twist_rightDual]
  have he : Function.Bijective (algebraMap k (End (𝟙_ C))) ↔
      Function.Bijective fun a : k => a • 𝟙 (𝟙_ C) := Iff.rfl
  constructor
  · rintro ⟨-, -, -, h1, h2, h3, h4, h5⟩
    exact { bijective_smul_id := he.1 h1, isSquare := h2, finiteDimensional_hom := h3,
            isNoetherianObject := h4, small_skeleton := h5 }
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨hr, ⟨_, rfl⟩, ⟨_, ‹_›⟩, he.2 h1, h2, h3, h4, h5⟩

end TensorCat
