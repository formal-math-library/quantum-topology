import Canon.Lemmas.MainEquivalence.Kernels.ValueTensors

/-!
# Monoidal structures from products of comparisons

Let `K` be a functor on a monoidal category `C` with products of all maps between its values, and
let `K'` be a functor on a monoidal category `𝒱` to the same category.  If the isomorphisms from
values of `K` to values of `K'` have products, too, then each functor `N : 𝒱 ⥤ C` with `N ⋙ K ≅ K'`
multiplies, in the monoidal category of values of `K`.

## Main definition

* `CategoryTheory.ValueTensor.Comparison m K'`: products of isomorphisms from values of `K` to those
  of `K'`.

## Main result

* `CategoryTheory.ValueTensor.Comparison.exists_tensorator`
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory MonoidalCategory

namespace CategoryTheory.ValueTensor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  {𝒱 : Type u₃} [Category.{v₃} 𝒱] [MonoidalCategory 𝒱] {K : C ⥤ D}

/-- **Products of the isomorphisms from values of `K` to values of `K'`**, compatible with those of
the maps between values of `K`. -/
structure Comparison (m : ValueTensor K) (K' : 𝒱 ⥤ D) where
  /-- The product of two isomorphisms. -/
  tensor {A B : C} {V W : 𝒱} (f : K.obj A ≅ K'.obj V) (g : K.obj B ≅ K'.obj W) :
    K.obj (A ⊗ B) ≅ K'.obj (V ⊗ W)
  natural {A B A' B' : C} {V W V' W' : 𝒱} {f : K.obj A ≅ K'.obj V} {g : K.obj B ≅ K'.obj W}
    {f' : K.obj A' ≅ K'.obj V'} {g' : K.obj B' ≅ K'.obj W'} {x : K.obj A ⟶ K.obj A'}
    {y : K.obj B ⟶ K.obj B'} {v : V ⟶ V'} {w : W ⟶ W'} (h : x ≫ f'.hom = f.hom ≫ K'.map v)
    (h' : y ≫ g'.hom = g.hom ≫ K'.map w) :
    m.tensor x y ≫ (tensor f' g').hom = (tensor f g).hom ≫ K'.map (v ⊗ₘ w)
  assoc {A B E : C} {V W Z : 𝒱} (f : K.obj A ≅ K'.obj V) (g : K.obj B ≅ K'.obj W)
    (h : K.obj E ≅ K'.obj Z) : (tensor (tensor f g) h).hom ≫ K'.map (α_ V W Z).hom =
      K.map (α_ A B E).hom ≫ (tensor f (tensor g h)).hom

namespace Comparison

variable {m : ValueTensor K} {K' : 𝒱 ⥤ D} (p : m.Comparison K')

/-- **A functor with the same values multiplies.** -/
theorem exists_tensorator (N : 𝒱 ⥤ C) (h : N ⋙ K ≅ K') :
    ∃ t : ∀ V W, (N ⋙ m.toValues).obj V ⊗ (N ⋙ m.toValues).obj W ≅ (N ⋙ m.toValues).obj (V ⊗ W),
      (∀ {V V' W W'} (v : V ⟶ V') (w : W ⟶ W'),
        ((N ⋙ m.toValues).map v ⊗ₘ (N ⋙ m.toValues).map w) ≫ (t V' W').hom =
          (t V W).hom ≫ (N ⋙ m.toValues).map (v ⊗ₘ w)) ∧
      (∀ V W Z, (t V W).hom ▷ (N ⋙ m.toValues).obj Z ≫ (t (V ⊗ W) Z).hom ≫
          (N ⋙ m.toValues).map (α_ V W Z).hom =
        (α_ _ _ _).hom ≫ (N ⋙ m.toValues).obj V ◁ (t W Z).hom ≫ (t V (W ⊗ Z)).hom) ∧
      ∀ V W, (show K.obj (N.obj V ⊗ N.obj W) ⟶ K.obj (N.obj (V ⊗ W)) from (t V W).hom) ≫
        h.hom.app (V ⊗ W) = (p.tensor (h.app V) (h.app W)).hom := by
  let t (V W) : K.obj (N.obj V ⊗ N.obj W) ≅ K.obj (N.obj (V ⊗ W)) :=
    p.tensor (h.app V) (h.app W) ≪≫ (h.app (V ⊗ W)).symm
  have ht (V W) : (t V W).hom ≫ h.hom.app (V ⊗ W) = (p.tensor (h.app V) (h.app W)).hom := by
    simp [t]
  have hh {V W : 𝒱} (v : V ⟶ W) : K.map (N.map v) ≫ h.hom.app W = h.hom.app V ≫ K'.map v :=
    h.hom.naturality v
  refine ⟨fun V W => ⟨(t V W).hom, (t V W).inv, (t V W).hom_inv_id, (t V W).inv_hom_id⟩,
    fun {V V' W W'} v w => ?_, fun V W Z => ?_, ht⟩
  · change m.tensor (K.map (N.map v)) (K.map (N.map w)) ≫ (t V' W').hom =
      (t V W).hom ≫ K.map (N.map (v ⊗ₘ w))
    rw [← cancel_mono (h.hom.app (V' ⊗ W')), Category.assoc, Category.assoc, ht, hh,
      reassoc_of% ht]
    exact p.natural (hh v) (hh w)
  · change m.tensor (t V W).hom (𝟙 (K.obj (N.obj Z))) ≫ (t (V ⊗ W) Z).hom ≫ K.map (N.map _) =
      K.map (α_ _ _ _).hom ≫ m.tensor (𝟙 (K.obj (N.obj V))) (t W Z).hom ≫ (t V (W ⊗ Z)).hom
    have h₁ := p.natural (f := p.tensor (h.app V) (h.app W)) (f' := h.app (V ⊗ W)) (g := h.app Z)
      (g' := h.app Z) (x := (t V W).hom) (y := 𝟙 _) (v := 𝟙 (V ⊗ W)) (w := 𝟙 Z)
      ((ht V W).trans (by simp)) (by simp)
    have h₂ := p.natural (f := h.app V) (f' := h.app V) (g := p.tensor (h.app W) (h.app Z))
      (g' := h.app (W ⊗ Z)) (x := 𝟙 _) (y := (t W Z).hom) (v := 𝟙 V) (w := 𝟙 (W ⊗ Z)) (by simp)
      ((ht W Z).trans (by simp))
    rw [id_tensorHom_id, K'.map_id, Category.comp_id] at h₁ h₂
    rw [← cancel_mono (h.hom.app (V ⊗ W ⊗ Z))]
    simp only [Category.assoc]
    rw [hh, reassoc_of% ht, ht, reassoc_of% h₁, h₂, p.assoc]

end Comparison

end CategoryTheory.ValueTensor
