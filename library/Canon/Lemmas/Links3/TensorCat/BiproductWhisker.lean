/-
Tensor products with a biproduct in a preadditive monoidal category.
-/
import Canon.Lemmas.Links3.TensorCat.BiproductTensor

/-!
# Tensor products with a biproduct

The maps of a biproduct `x ⊞ y` with its summands, tensored with an object `a`, compose as before
they were tensored.  A morphism out of `((x ⊞ y) ⊗ a) ⊗ b` is determined by its restrictions to the
two summands, and the tensor product with a zero object is zero.

* `Published3.Links.BiproductWhisker.whiskerRight_whiskerRight_hom_ext`.
* `Published3.Links.BiproductWhisker.isZero_tensor_left`, `isZero_tensor_right`.
-/

universe v u

namespace Published3.Links.BiproductWhisker

open CategoryTheory Limits MonoidalCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [HasBinaryBiproducts C]

section Exchange

variable {a a' : C} (x y : C) (h : a ⟶ a')

@[reassoc (attr := simp)]
theorem inl_whiskerRight_whiskerLeft :
    (biprod.inl : x ⟶ x ⊞ y) ▷ a ≫ (x ⊞ y) ◁ h = x ◁ h ≫ biprod.inl ▷ a' :=
  (whisker_exchange _ _).symm

@[reassoc (attr := simp)]
theorem inr_whiskerRight_whiskerLeft :
    (biprod.inr : y ⟶ x ⊞ y) ▷ a ≫ (x ⊞ y) ◁ h = y ◁ h ≫ biprod.inr ▷ a' :=
  (whisker_exchange _ _).symm

@[reassoc (attr := simp)]
theorem whiskerLeft_inl_whiskerRight :
    a ◁ (biprod.inl : x ⟶ x ⊞ y) ≫ h ▷ (x ⊞ y) = h ▷ x ≫ a' ◁ biprod.inl :=
  whisker_exchange _ _

@[reassoc (attr := simp)]
theorem whiskerLeft_inr_whiskerRight :
    a ◁ (biprod.inr : y ⟶ x ⊞ y) ≫ h ▷ (x ⊞ y) = h ▷ y ≫ a' ◁ biprod.inr :=
  whisker_exchange _ _

end Exchange

section Map

variable (a : C) {x y x' y' : C} (f : x ⟶ x') (g : y ⟶ y')

@[reassoc (attr := simp)]
theorem whiskerLeft_inl_map :
    a ◁ biprod.inl ≫ a ◁ biprod.map f g = a ◁ f ≫ a ◁ biprod.inl := by
  rw [← whiskerLeft_comp, biprod.inl_map, whiskerLeft_comp]

@[reassoc (attr := simp)]
theorem whiskerLeft_inr_map :
    a ◁ biprod.inr ≫ a ◁ biprod.map f g = a ◁ g ≫ a ◁ biprod.inr := by
  rw [← whiskerLeft_comp, biprod.inr_map, whiskerLeft_comp]

@[reassoc (attr := simp)]
theorem inl_map_whiskerRight :
    biprod.inl ▷ a ≫ biprod.map f g ▷ a = f ▷ a ≫ biprod.inl ▷ a := by
  rw [← comp_whiskerRight, biprod.inl_map, comp_whiskerRight]

@[reassoc (attr := simp)]
theorem inr_map_whiskerRight :
    biprod.inr ▷ a ≫ biprod.map f g ▷ a = g ▷ a ≫ biprod.inr ▷ a := by
  rw [← comp_whiskerRight, biprod.inr_map, comp_whiskerRight]

end Map

section Projections

variable (a x y : C)

@[reassoc (attr := simp)]
theorem whiskerLeft_inl_fst : a ◁ (biprod.inl : x ⟶ x ⊞ y) ≫ a ◁ biprod.fst = 𝟙 (a ⊗ x) := by
  rw [← whiskerLeft_comp, biprod.inl_fst, whiskerLeft_id]

@[reassoc (attr := simp)]
theorem whiskerLeft_inr_snd : a ◁ (biprod.inr : y ⟶ x ⊞ y) ≫ a ◁ biprod.snd = 𝟙 (a ⊗ y) := by
  rw [← whiskerLeft_comp, biprod.inr_snd, whiskerLeft_id]

@[reassoc (attr := simp)]
theorem inl_fst_whiskerRight : (biprod.inl : x ⟶ x ⊞ y) ▷ a ≫ biprod.fst ▷ a = 𝟙 (x ⊗ a) := by
  rw [← comp_whiskerRight, biprod.inl_fst, id_whiskerRight]

@[reassoc (attr := simp)]
theorem inr_snd_whiskerRight : (biprod.inr : y ⟶ x ⊞ y) ▷ a ≫ biprod.snd ▷ a = 𝟙 (y ⊗ a) := by
  rw [← comp_whiskerRight, biprod.inr_snd, id_whiskerRight]

variable [MonoidalPreadditive C]

@[reassoc (attr := simp)]
theorem whiskerLeft_inl_snd : a ◁ (biprod.inl : x ⟶ x ⊞ y) ≫ a ◁ biprod.snd = 0 := by
  rw [← whiskerLeft_comp, biprod.inl_snd, MonoidalPreadditive.whiskerLeft_zero]

@[reassoc (attr := simp)]
theorem whiskerLeft_inr_fst : a ◁ (biprod.inr : y ⟶ x ⊞ y) ≫ a ◁ biprod.fst = 0 := by
  rw [← whiskerLeft_comp, biprod.inr_fst, MonoidalPreadditive.whiskerLeft_zero]

@[reassoc (attr := simp)]
theorem inl_snd_whiskerRight : (biprod.inl : x ⟶ x ⊞ y) ▷ a ≫ biprod.snd ▷ a = 0 := by
  rw [← comp_whiskerRight, biprod.inl_snd, MonoidalPreadditive.zero_whiskerRight]

@[reassoc (attr := simp)]
theorem inr_fst_whiskerRight : (biprod.inr : y ⟶ x ⊞ y) ▷ a ≫ biprod.fst ▷ a = 0 := by
  rw [← comp_whiskerRight, biprod.inr_fst, MonoidalPreadditive.zero_whiskerRight]

end Projections

variable [MonoidalPreadditive C] {a b x y z : C}

/-- A morphism out of `((x ⊞ y) ⊗ a) ⊗ b` is determined by its restrictions to the two
summands. -/
theorem whiskerRight_whiskerRight_hom_ext {f g : ((x ⊞ y) ⊗ a) ⊗ b ⟶ z}
    (h₁ : biprod.inl ▷ a ▷ b ≫ f = biprod.inl ▷ a ▷ b ≫ g)
    (h₂ : biprod.inr ▷ a ▷ b ≫ f = biprod.inr ▷ a ▷ b ≫ g) : f = g := by
  rw [← cancel_epi (α_ (x ⊞ y) a b).inv]
  apply whiskerRight_biprod_ext
  · simpa using (α_ x a b).inv ≫= h₁
  · simpa using (α_ y a b).inv ≫= h₂

section Zero

omit [HasBinaryBiproducts C]

/-- The tensor product of a zero object with any object is zero. -/
theorem isZero_tensor_left (h : IsZero x) (a : C) : IsZero (x ⊗ a) := by
  rw [IsZero.iff_id_eq_zero, ← id_whiskerRight, h.eq_of_src (𝟙 x) 0,
    MonoidalPreadditive.zero_whiskerRight]

/-- The tensor product of any object with a zero object is zero. -/
theorem isZero_tensor_right (h : IsZero x) (a : C) : IsZero (a ⊗ x) := by
  rw [IsZero.iff_id_eq_zero, ← whiskerLeft_id, h.eq_of_src (𝟙 x) 0,
    MonoidalPreadditive.whiskerLeft_zero]

end Zero

end Published3.Links.BiproductWhisker
