import Canon.Lemmas.MainEquivalence.Kernels.ValueTensors

/-!
# Products of maps without units

Let the maps between the values of a functor on a monoidal category have associative products.  If
maps are determined by their products with the identity of the value at the unit, then these
products are the maps themselves.

## Main definition

* `CategoryTheory.ValueTensor.ofCancel`
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory

namespace CategoryTheory.ValueTensor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]

/-- **Products of maps between values** that satisfy the laws of units, as the unit can be
cancelled. -/
def ofCancel {K : C ⥤ D} (tensor : ∀ {A B A' B' : C} (_ : K.obj A ⟶ K.obj B)
      (_ : K.obj A' ⟶ K.obj B'), K.obj (A ⊗ A') ⟶ K.obj (B ⊗ B'))
    (tensor_map : ∀ {A B A' B' : C} (a : A ⟶ B) (b : A' ⟶ B'),
      tensor (K.map a) (K.map b) = K.map (a ⊗ₘ b))
    (tensor_comp : ∀ {A B E A' B' E' : C} (f : K.obj A ⟶ K.obj B) (g : K.obj A' ⟶ K.obj B')
      (f' : K.obj B ⟶ K.obj E) (g' : K.obj B' ⟶ K.obj E'),
        tensor f g ≫ tensor f' g' = tensor (f ≫ f') (g ≫ g'))
    (associator_natural : ∀ {A B A' B' A'' B'' : C} (f : K.obj A ⟶ K.obj B)
      (g : K.obj A' ⟶ K.obj B') (h : K.obj A'' ⟶ K.obj B''),
        tensor (tensor f g) h ≫ K.map (α_ B B' B'').hom =
          K.map (α_ A A' A'').hom ≫ tensor f (tensor g h))
    (cancel_left : ∀ {A B : C} {f g : K.obj A ⟶ K.obj B},
      tensor (𝟙 (K.obj (𝟙_ C))) f = tensor (𝟙 (K.obj (𝟙_ C))) g → f = g)
    (cancel_right : ∀ {A B : C} {f g : K.obj A ⟶ K.obj B},
      tensor f (𝟙 (K.obj (𝟙_ C))) = tensor g (𝟙 (K.obj (𝟙_ C))) → f = g) : ValueTensor K :=
  have left_comp {X Y Z : C} (f : K.obj X ⟶ K.obj Y) (g : K.obj Y ⟶ K.obj Z) (W : C) :
      tensor (𝟙 (K.obj W)) (f ≫ g) = tensor (𝟙 (K.obj W)) f ≫ tensor (𝟙 (K.obj W)) g := by
    rw [tensor_comp, Category.comp_id]
  have right_comp {X Y Z : C} (f : K.obj X ⟶ K.obj Y) (g : K.obj Y ⟶ K.obj Z) (W : C) :
      tensor (f ≫ g) (𝟙 (K.obj W)) = tensor f (𝟙 (K.obj W)) ≫ tensor g (𝟙 (K.obj W)) := by
    rw [tensor_comp, Category.comp_id]
  have left_map {X Y : C} (b : X ⟶ Y) (W : C) :
      tensor (𝟙 (K.obj W)) (K.map b) = K.map (W ◁ b) := by
    rw [← K.map_id, tensor_map, id_tensorHom]
  have right_map {X Y : C} (b : X ⟶ Y) (W : C) :
      tensor (K.map b) (𝟙 (K.obj W)) = K.map (b ▷ W) := by
    rw [← K.map_id, tensor_map, tensorHom_id]
  have exchange {X Y Z W : C} (f : K.obj X ⟶ K.obj Y) (g : K.obj Z ⟶ K.obj W) :
      tensor (𝟙 _) g ≫ tensor f (𝟙 _) = tensor f (𝟙 _) ≫ tensor (𝟙 _) g := by
    simp only [tensor_comp, Category.comp_id, Category.id_comp]
  have tensor_id (X Y : C) : tensor (𝟙 (K.obj X)) (𝟙 (K.obj Y)) = 𝟙 (K.obj (X ⊗ Y)) := by
    have h := left_map (𝟙 Y) X
    rwa [K.map_id, whiskerLeft_id, K.map_id] at h
  { tensor := tensor
    tensor_map := tensor_map
    tensor_comp := tensor_comp
    associator_natural := associator_natural
    leftUnitor_natural {A B} f := by
      refine cancel_left ?_
      have h := associator_natural (𝟙 (K.obj (𝟙_ C))) (𝟙 (K.obj (𝟙_ C))) f
      rw [tensor_id] at h
      rw [← cancel_epi (K.map (α_ (𝟙_ C) (𝟙_ C) A).hom), left_comp, left_comp, left_map, left_map,
        ← reassoc_of% h, ← K.map_comp, ← K.map_comp_assoc, MonoidalCategory.triangle,
        MonoidalCategory.triangle, ← right_map, ← right_map, exchange]
    rightUnitor_natural {A B} f := by
      refine cancel_right ?_
      have h := associator_natural f (𝟙 (K.obj (𝟙_ C))) (𝟙 (K.obj (𝟙_ C)))
      rw [tensor_id] at h
      rw [right_comp, right_comp, right_map, right_map, ← MonoidalCategory.triangle,
        ← MonoidalCategory.triangle, K.map_comp, K.map_comp, reassoc_of% h, ← left_map, ← left_map,
        Category.assoc, exchange] }

end CategoryTheory.ValueTensor
