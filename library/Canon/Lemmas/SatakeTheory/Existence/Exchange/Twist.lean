import Canon.Lemmas.SatakeTheory.Existence.Exchange.Hexagon

/-!
# Changing the convolutions of a monoidal functor

Natural and associative automorphisms of the tensor products change the convolutions of a monoidal
functor to the objects over one label and leave the functor itself as it is.

## Main definitions

* `SatakeTheory.OneLabelFunctor.twist`: the changed monoidal functor.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps stepsMap all surjective_all joinFirst joinLast
  surjective_joinFirst surjective_joinLast)

noncomputable section

namespace SatakeTheory.OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} (F : OneLabelFunctor C P) (hP : HasTuples P)
  (θ : ∀ V W : C, V ⊗ W ≅ V ⊗ W)
  (hθ : ∀ {V V' W W' : C} (f : V ⟶ V') (g : W ⟶ W'),
    (θ V W).hom ≫ (f ⊗ₘ g) = (f ⊗ₘ g) ≫ (θ V' W').hom)
  (hθ' : ∀ U V W : C, (θ U V).hom ▷ W ≫ (θ (U ⊗ V) W).hom ≫ (α_ U V W).hom =
    (α_ U V W).hom ≫ U ◁ (θ V W).hom ≫ (θ U (V ⊗ W)).hom)

include hP hθ hθ' in
/-- The functor with its convolutions changed by automorphisms of the tensor products. -/
def twist : OneLabelFunctor C P where
  __ := F
  mul V W := F.mul V W ≫ F.toFunctor.map (θ V W).hom
  isStronglyCocartesian_mul V W := by
    have hm := F.isStronglyCocartesian_mul V W
    have h := F.isHomLift_map (θ V W).hom
    exact isStronglyCocartesian_comp (g := 𝟙 (steps 1)) hm inferInstance (Category.comp_id _).symm
  mul_natural f g h _ h₁ h₂ := by
    rw [← Category.assoc, F.mul_natural f g h h₁ h₂]
    simp only [Category.assoc, ← Functor.map_comp, hθ]
  mul_assoc {U V W T} a b l r _ _ _ _ hab l₁ l₂ r₁ r₂ := by
    obtain ⟨i, hi, i₁, i₂⟩ := exists_map_pair (F := F) hP (θ U V).inv (𝟙 W)
    obtain ⟨j, hj, j₁, j₂⟩ := exists_map_pair (F := F) hP (𝟙 U) (θ V W).inv
    have key := F.mul_assoc a b (l ≫ i) (r ≫ j) hab
      (by simp [i₁, reassoc_of% l₁, ← Functor.map_comp]) (by simp [i₂, l₂]) (by simp [j₁, r₁])
      (by simp [j₂, reassoc_of% r₂, ← Functor.map_comp])
    have h₁ := F.mul_natural _ _ i i₁ i₂
    have h₂ := F.mul_natural _ _ j j₁ j₂
    rw [Category.assoc, reassoc_of% h₁, Category.assoc, h₂, ← Functor.map_comp] at key
    have := key =≫ F.toFunctor.map (U ◁ (θ V W).hom ≫ (θ U (V ⊗ W)).hom)
    simp only [Category.assoc, ← Functor.map_comp, ← hθ'] at this
    simpa using this

end SatakeTheory.OneLabelFunctor
