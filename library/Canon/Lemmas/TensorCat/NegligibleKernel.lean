/-
The negligible morphisms of a category mapped fully onto a category without negligible morphisms.
-/
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.Equivalence.Ribbon

/-!
# Negligible morphisms as the kernel of a full functor

Let `F : C ⥤ D` be a full braided monoidal functor that preserves the twists `θ` and `θ'`, and let
no non-zero morphism between images of `F` have vanishing trace pairing in `D`.  Then a morphism
`f` of `C` with `F f = 0` has vanishing trace pairing as soon as `F` kills only the zero
endomorphism of the unit, and conversely a morphism with vanishing trace pairing is sent to zero
(`TensorCat.forall_ribbonTrace_comp_eq_zero_iff_map_eq_zero`).  So a full functor of this kind
identifies the quotient of `C` by its negligible morphisms with a full subcategory of `D`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] [Preadditive D] [MonoidalPreadditive D]
  (F : C ⥤ D) [F.Braided] [F.Additive] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}

omit [MonoidalPreadditive D] in
/-- A morphism with vanishing trace pairing is sent to zero by a full braided functor that
preserves the twists into a category without negligible morphisms between images. -/
theorem map_eq_zero_of_forall_ribbonTrace_comp_eq_zero [F.Full] (h : PreservesTwist F θ θ')
    (hD : ∀ {X Y : C} (f : F.obj X ⟶ F.obj Y),
      (∀ g : F.obj Y ⟶ F.obj X, ribbonTrace θ' (f ≫ g) = 0) → f = 0)
    {X Y : C} {f : X ⟶ Y} (hf : ∀ g : Y ⟶ X, ribbonTrace θ (f ≫ g) = 0) : F.map f = 0 := by
  refine hD _ fun g => ?_
  obtain ⟨g, rfl⟩ := F.map_surjective g
  rw [← F.map_comp, ribbonTrace_map F h, hf g, F.map_zero, zero_comp, comp_zero]

omit [F.Additive] in
/-- A morphism sent to zero by a braided functor that preserves the twists has vanishing trace
pairing, if the functor kills only the zero endomorphism of the unit. -/
theorem ribbonTrace_comp_eq_zero_of_map_eq_zero (h : PreservesTwist F θ θ')
    (h1 : ∀ a : 𝟙_ C ⟶ 𝟙_ C, F.map a = 0 → a = 0)
    {X Y : C} {f : X ⟶ Y} (hf : F.map f = 0) (g : Y ⟶ X) : ribbonTrace θ (f ≫ g) = 0 := by
  refine h1 _ ?_
  have e := ribbonTrace_map F h (f ≫ g)
  rw [F.map_comp, hf, zero_comp, ribbonTrace_zero] at e
  rw [← cancel_epi (Functor.LaxMonoidal.ε F), ← cancel_mono (Functor.OplaxMonoidal.η F),
    Category.assoc, ← e]
  simp

/-- For a full braided functor that preserves the twists, kills only the zero endomorphism of the
unit and has no negligible morphisms between images, the morphisms with vanishing trace pairing
are exactly those sent to zero. -/
theorem forall_ribbonTrace_comp_eq_zero_iff_map_eq_zero [F.Full] (h : PreservesTwist F θ θ')
    (h1 : ∀ a : 𝟙_ C ⟶ 𝟙_ C, F.map a = 0 → a = 0)
    (hD : ∀ {X Y : C} (f : F.obj X ⟶ F.obj Y),
      (∀ g : F.obj Y ⟶ F.obj X, ribbonTrace θ' (f ≫ g) = 0) → f = 0)
    {X Y : C} (f : X ⟶ Y) :
    (∀ g : Y ⟶ X, ribbonTrace θ (f ≫ g) = 0) ↔ F.map f = 0 :=
  ⟨map_eq_zero_of_forall_ribbonTrace_comp_eq_zero F h hD,
    ribbonTrace_comp_eq_zero_of_map_eq_zero F h h1⟩

end TensorCat
