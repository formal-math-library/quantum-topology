/-
The two categories of free modules over a commutative algebra of a braided category.
-/
import Canon.Lemmas.TensorCat.FreeMod.Monoidal
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.Braided

/-!
# Free modules with maps of modules and with maps out of the generators

Let `A` be a commutative algebra of a braided monoidal category `C`.  A morphism of the category
`TensorCat.FreeMod A` of free modules is a morphism `X ⟶ Y ⊗ A` of `C`, a morphism of
`Canon.FreeModule (centralOf A)` is a map of modules `X ⊗ A ⟶ Y ⊗ A`.  Extending the former to
the latter is an isomorphism of monoidal categories, the identity on generators.

## Main definitions

* `Links5.extendFree A`: the functor `TensorCat.FreeMod A ⥤ Canon.FreeModule (centralOf A)`,
  monoidal with identities as structure morphisms, full, faithful and surjective on objects.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj

namespace Links5

open Canon Canon.CentralAlgebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable (A : C) [MonObj A]

/-- The functor between the two categories of free modules: a morphism out of the generator is
extended to a map of modules. -/
def extendFree : TensorCat.FreeMod A ⥤ FreeModule (centralOf A) where
  obj V := ⟨V.obj⟩
  map f := FreeModule.extend f.hom
  map_id V := FreeModule.hom_ext (TensorCat.FreeMod.unit_whiskerRight_act V.obj)
  map_comp {V W U} f g := by
    rw [FreeModule.extend_comp]
    rfl

/-- The map of modules of a morphism out of the generator. -/
theorem extendFree_map_map {V W : TensorCat.FreeMod A} (f : V ⟶ W) :
    ((extendFree A).map f).map = f.hom ▷ A ≫ TensorCat.FreeMod.act A W.obj :=
  rfl

/-- The map of modules of a morphism of the generators. -/
theorem extendFree_map_inc {X Y : C} (a : X ⟶ Y) :
    (extendFree A).map (TensorCat.FreeMod.inc a) = (FreeModule.free (centralOf A)).map a := by
  refine FreeModule.hom_ext ?_
  rw [extendFree_map_map, TensorCat.FreeMod.inc_hom, comp_whiskerRight, Category.assoc,
    TensorCat.FreeMod.unit_whiskerRight_act, Category.comp_id]
  rfl

instance : (extendFree A).Faithful where
  map_injective {V W _ _} h := TensorCat.FreeMod.hom_ext
    ((FreeModule.homEquiv (A := centralOf A) ⟨V.obj⟩ ⟨W.obj⟩).symm.injective h)

instance : (extendFree A).Full where
  map_surjective f := ⟨⟨FreeModule.restrict f⟩, FreeModule.extend_restrict f⟩

instance : (extendFree A).EssSurj where
  mem_essImage X := ⟨⟨X.of⟩, ⟨Iso.refl _⟩⟩

instance : (extendFree A).IsEquivalence where

/-- Extending to maps of modules commutes with whiskering on the left. -/
theorem extendFree_map_whiskerLeft (V : TensorCat.FreeMod A) {W W' : TensorCat.FreeMod A}
    (f : W ⟶ W') :
    (extendFree A).map (V ◁ f) = (extendFree A).obj V ◁ (extendFree A).map f :=
  (FreeModule.whiskerLeftHom_extend (A := centralOf A) V.obj (Y := ⟨W.obj⟩) (Z := ⟨W'.obj⟩)
    f.hom).symm

/-- Extending to maps of modules commutes with whiskering on the right. -/
theorem extendFree_map_whiskerRight {V V' : TensorCat.FreeMod A} (f : V ⟶ V')
    (W : TensorCat.FreeMod A) :
    (extendFree A).map (f ▷ W) = (extendFree A).map f ▷ (extendFree A).obj W := by
  refine Eq.trans ?_ (FreeModule.whiskerRightHom_extend (A := centralOf A) (X := ⟨V.obj⟩)
    (Y := ⟨V'.obj⟩) f.hom W.obj).symm
  refine congrArg (fun t : V.obj ⊗ W.obj ⟶ (V'.obj ⊗ W.obj) ⊗ A =>
    FreeModule.extend (A := centralOf A) (X := ⟨V.obj ⊗ W.obj⟩) (Y := ⟨V'.obj ⊗ W.obj⟩) t) ?_
  rw [TensorCat.FreeMod.whiskerRight_hom, TensorCat.FreeMod.slide]
  simp [FreeModule.swap]

variable [IsCommMonObj A]

/-- Extending to maps of modules commutes with tensor products of morphisms. -/
theorem extendFree_map_tensorHom {V V' W W' : TensorCat.FreeMod A} (f : V ⟶ V') (g : W ⟶ W') :
    (extendFree A).map (f ⊗ₘ g) = (extendFree A).map f ⊗ₘ (extendFree A).map g := by
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, Functor.map_comp,
    extendFree_map_whiskerLeft, extendFree_map_whiskerRight]
  rfl

instance : (extendFree A).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f W => by
        rw [extendFree_map_whiskerRight]
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun V f => by
        rw [extendFree_map_whiskerLeft]
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun V W U => by
        have h : (extendFree A).map (α_ V W U).hom =
            (α_ ((extendFree A).obj V) ((extendFree A).obj W) ((extendFree A).obj U)).hom :=
          extendFree_map_inc A (α_ V.obj W.obj U.obj).hom
        rw [h]
        change 𝟙 ((extendFree A).obj V ⊗ (extendFree A).obj W) ▷ (extendFree A).obj U ≫
            𝟙 (((extendFree A).obj V ⊗ (extendFree A).obj W) ⊗ (extendFree A).obj U) ≫ _ =
          _ ≫ (extendFree A).obj V ◁ 𝟙 ((extendFree A).obj W ⊗ (extendFree A).obj U) ≫
            𝟙 ((extendFree A).obj V ⊗ (extendFree A).obj W ⊗ (extendFree A).obj U)
        simp
      left_unitality := fun V => by
        have h : (extendFree A).map (λ_ V).hom = (λ_ ((extendFree A).obj V)).hom :=
          extendFree_map_inc A (λ_ V.obj).hom
        rw [h]
        change _ = 𝟙 (𝟙_ (FreeModule (centralOf A))) ▷ (extendFree A).obj V ≫
          𝟙 (𝟙_ (FreeModule (centralOf A)) ⊗ (extendFree A).obj V) ≫ _
        simp
      right_unitality := fun V => by
        have h : (extendFree A).map (ρ_ V).hom = (ρ_ ((extendFree A).obj V)).hom :=
          extendFree_map_inc A (ρ_ V.obj).hom
        rw [h]
        change _ = (extendFree A).obj V ◁ 𝟙 (𝟙_ (FreeModule (centralOf A))) ≫
          𝟙 ((extendFree A).obj V ⊗ 𝟙_ (FreeModule (centralOf A))) ≫ _
        simp }

end Links5
