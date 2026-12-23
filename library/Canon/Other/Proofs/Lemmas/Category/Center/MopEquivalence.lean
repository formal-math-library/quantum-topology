import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.CentralAlgebraOpposite
import Mathlib.CategoryTheory.Presentable.Basic

/-!
# The centre of the monoidal opposite

The functor from the centre of a monoidal category to that of its opposite, by the inverse
half-braidings, is fully faithful and essentially surjective.

See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Exercise 8.5.2.
-/

open CategoryTheory MonoidalCategory MonoidalOpposite

namespace Canon.DrinfeldCenter

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The functor to the centre of the opposite is bijective on morphisms. -/
theorem bijective_mopFunctor_map (X Y : DrinfeldCenter C) :
    Function.Bijective fun f : X ⟶ Y ↦ (mopFunctor (C := C)).map f := by
  refine ⟨fun f g e ↦ DrinfeldCenter.hom_ext (congrArg (fun m ↦ m.f.unmop) e), fun g ↦ ?_⟩
  refine ⟨⟨g.f.unmop, fun U ↦ ?_⟩, DrinfeldCenter.hom_ext rfl⟩
  have h : U ◁ g.f.unmop ≫ (Y.2.β U).inv = (X.2.β U).inv ≫ g.f.unmop ▷ U :=
    congrArg Quiver.Hom.unmop (g.comm (mop U))
  have gen : ∀ {x y x' y' : C} (a : x ⊗ U ≅ U ⊗ x') (b : y ⊗ U ≅ U ⊗ y') (f : x ⟶ y)
      (f' : x' ⟶ y'), U ◁ f' ≫ b.inv = a.inv ≫ f ▷ U → f ▷ U ≫ b.hom = a.hom ≫ U ◁ f' :=
    fun a b f f' h ↦ by rw [← cancel_epi a.inv, ← reassoc_of% h]; simp
  exact gen (X.2.β U) (Y.2.β U) _ _ h

/-- Each object of the centre of the opposite comes from one of the centre, with the same
carrier. -/
theorem exists_mopFunctor_obj_iso (Z : DrinfeldCenter Cᴹᵒᵖ) :
    ∃ W : DrinfeldCenter C, W.1 = Z.1.unmop ∧ Nonempty ((mopFunctor (C := C)).obj W ≅ Z) := by
  let e : ∀ U : C, U ⊗ Z.1.unmop ≅ Z.1.unmop ⊗ U := fun U ↦ (Z.2.β (mop U)).unmop
  have hm : ∀ U U' : C, (e (U ⊗ U')).hom = (α_ U U' Z.1.unmop).hom ≫ U ◁ (e U').hom ≫
      (α_ U Z.1.unmop U').inv ≫ (e U).hom ▷ U' ≫ (α_ Z.1.unmop U U').hom := fun U U' ↦
    (congrArg Quiver.Hom.unmop (Z.2.monoidal (mop U') (mop U))).trans (by simp [e])
  have hn : ∀ {U V : C} (f : U ⟶ V), f ▷ Z.1.unmop ≫ (e V).hom = (e U).hom ≫ Z.1.unmop ◁ f :=
    fun f ↦ congrArg Quiver.Hom.unmop (Z.2.naturality f.mop)
  let W : DrinfeldCenter C :=
    ⟨Z.1.unmop,
      { β := fun U ↦ (e U).symm
        monoidal := fun U U' ↦ by
          rw [← cancel_epi (e (U ⊗ U')).hom]
          conv_lhs => rw [Iso.symm_hom, Iso.hom_inv_id]
          simp [hm]
        naturality := fun {U V} f ↦ by
          rw [← cancel_epi (e U).hom, ← reassoc_of% hn f]
          simp }⟩
  exact ⟨W, rfl, ⟨{
    hom := ⟨𝟙 _, fun U ↦ by
      change 𝟙 Z.1 ▷ U ≫ (Z.2.β U).hom = (Z.2.β U).hom ≫ U ◁ 𝟙 Z.1
      simp⟩
    inv := ⟨𝟙 _, fun U ↦ by
      change 𝟙 Z.1 ▷ U ≫ (Z.2.β U).hom = (Z.2.β U).hom ≫ U ◁ 𝟙 Z.1
      simp⟩
    hom_inv_id := DrinfeldCenter.hom_ext (Category.comp_id _)
    inv_hom_id := DrinfeldCenter.hom_ext (Category.comp_id _) }⟩⟩

end Canon.DrinfeldCenter
