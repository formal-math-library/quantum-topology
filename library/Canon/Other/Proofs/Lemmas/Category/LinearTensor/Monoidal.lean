import Canon.Other.Proofs.Category.LinearTensor.Linear
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The monoidal tensor product of linear categories

The tensor product of two linear monoidal categories is monoidal componentwise, and braided when
both are braided. It is the part of a Deligne product made of the objects `X ⊠ Y`.
-/

open CategoryTheory MonoidalCategory TensorProduct

namespace Canon

universe w v₁ v₂ u₁ u₂

namespace LinearTensor

noncomputable section

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]

variable {X Y : LinearTensor k C D}

/-- An isomorphism of pairs given componentwise. -/
def isoMk (e : X.fst ≅ Y.fst) (e' : X.snd ≅ Y.snd) : X ≅ Y where
  hom := homMk e.hom e'.hom
  inv := homMk e.inv e'.inv
  hom_inv_id := by rw [homMk_comp_homMk, e.hom_inv_id, e'.hom_inv_id]; rfl
  inv_hom_id := by rw [homMk_comp_homMk, e.inv_hom_id, e'.inv_hom_id]; rfl

/-- The forward map of a componentwise isomorphism. -/
@[simp]
theorem isoMk_hom (e : X.fst ≅ Y.fst) (e' : X.snd ≅ Y.snd) :
    (isoMk e e').hom = homMk e.hom e'.hom :=
  rfl

/-- The inverse of a componentwise isomorphism. -/
@[simp]
theorem isoMk_inv (e : X.fst ≅ Y.fst) (e' : X.snd ≅ Y.snd) :
    (isoMk e e').inv = homMk e.inv e'.inv :=
  rfl

variable (k C D) in
/-- The bilinear functor sending two objects to their pair. -/
def pairProd : C × D ⥤ LinearTensor k C D where
  obj X := ⟨X.1, X.2⟩
  map f := homMk f.1 f.2
  map_id _ := rfl
  map_comp _ _ := rfl

section Monoidal

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]

/-- The tensor product of morphisms as a bilinear map. -/
def tensorBilinear {E : Type*} [Category* E] [Preadditive E] [Linear k E] [MonoidalCategory E]
    [MonoidalPreadditive E] [MonoidalLinear k E] (A A' B B' : E) :
    (A ⟶ A') →ₗ[k] (B ⟶ B') →ₗ[k] (A ⊗ B ⟶ A' ⊗ B') :=
  LinearMap.mk₂ k (fun f g => f ⊗ₘ g) (fun _ _ _ => MonoidalPreadditive.add_tensor ..)
    (fun r f g => by simp [MonoidalCategory.tensorHom_def])
    (fun _ _ _ => MonoidalPreadditive.tensor_add ..)
    (fun r f g => by simp [MonoidalCategory.tensorHom_def])

/-- The bilinear tensor product evaluates to the tensor product. -/
@[simp]
theorem tensorBilinear_apply {E : Type*} [Category* E] [Preadditive E] [Linear k E]
    [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear k E] {A A' B B' : E}
    (f : A ⟶ A') (g : B ⟶ B') : tensorBilinear (k := k) A A' B B' f g = f ⊗ₘ g :=
  rfl

/-- The componentwise tensor product of morphisms of pairs. -/
def tensorMap {X X' Y Y' : LinearTensor k C D} :
    (X ⟶ X') →ₗ[k] (Y ⟶ Y') →ₗ[k]
      ((LinearTensor.mk (X.fst ⊗ Y.fst) (X.snd ⊗ Y.snd) : LinearTensor k C D) ⟶
        ⟨X'.fst ⊗ Y'.fst, X'.snd ⊗ Y'.snd⟩) :=
  TensorProduct.map₂ (tensorBilinear X.fst X'.fst Y.fst Y'.fst)
    (tensorBilinear X.snd X'.snd Y.snd Y'.snd)

/-- Pure morphisms are tensored componentwise. -/
@[simp]
theorem tensorMap_homMk {X X' Y Y' : LinearTensor k C D} (a : X.fst ⟶ X'.fst)
    (b : X.snd ⟶ X'.snd) (c : Y.fst ⟶ Y'.fst) (d : Y.snd ⟶ Y'.snd) :
    tensorMap (homMk a b) (homMk c d) = homMk (a ⊗ₘ c) (b ⊗ₘ d) :=
  rfl

instance monoidalStruct : MonoidalCategoryStruct (LinearTensor k C D) where
  tensorObj X Y := ⟨X.fst ⊗ Y.fst, X.snd ⊗ Y.snd⟩
  whiskerLeft X _ _ f := tensorMap (𝟙 X) f
  whiskerRight f Y := tensorMap f (𝟙 Y)
  tensorHom f g := tensorMap f g
  tensorUnit := ⟨𝟙_ C, 𝟙_ D⟩
  associator _ _ _ := isoMk (α_ _ _ _) (α_ _ _ _)
  leftUnitor _ := isoMk (λ_ _) (λ_ _)
  rightUnitor _ := isoMk (ρ_ _) (ρ_ _)

/-- The tensor product of morphisms of pairs is componentwise. -/
theorem tensorHom_eq {X X' Y Y' : LinearTensor k C D} (f : X ⟶ X') (g : Y ⟶ Y') :
    f ⊗ₘ g = tensorMap f g :=
  rfl

/-- Whiskering a pair on the left is componentwise. -/
theorem whiskerLeft_eq (X : LinearTensor k C D) {Y Y' : LinearTensor k C D} (f : Y ⟶ Y') :
    X ◁ f = tensorMap (𝟙 X) f :=
  rfl

/-- Whiskering a pair on the right is componentwise. -/
theorem whiskerRight_eq {X X' : LinearTensor k C D} (f : X ⟶ X') (Y : LinearTensor k C D) :
    f ▷ Y = tensorMap f (𝟙 Y) :=
  rfl

/-- The associator of pairs is componentwise. -/
theorem associator_eq (X Y Z : LinearTensor k C D) :
    (α_ X Y Z).hom = homMk (α_ X.fst Y.fst Z.fst).hom (α_ X.snd Y.snd Z.snd).hom :=
  rfl

/-- Componentwise tensor products compose componentwise. -/
theorem tensorMap_comp {A A' A'' B B' B'' : LinearTensor k C D} (f : A ⟶ A') (g : B ⟶ B')
    (f' : A' ⟶ A'') (g' : B' ⟶ B'') :
    tensorMap f g ≫ tensorMap f' g' = tensorMap (f ≫ f') (g ≫ g') := by
  induction f using hom_induction with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, Preadditive.add_comp,
      hx, hy]
  | homMk a b =>
    induction g using hom_induction with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, Preadditive.add_comp,
        hx, hy]
    | homMk c d =>
      induction f' using hom_induction with
      | zero => simp
      | add x y hx hy =>
        simp only [map_add, LinearMap.add_apply, Preadditive.comp_add, hx, hy]
      | homMk a' b' =>
        induction g' using hom_induction with
        | zero => simp
        | add x y hx hy =>
          simp only [map_add, Preadditive.comp_add, hx, hy]
        | homMk c' d' => simp [tensorHom_comp_tensorHom]

instance monoidal : MonoidalCategory (LinearTensor k C D) where
  tensorHom_def f g := by
    rw [tensorHom_eq, whiskerRight_eq, whiskerLeft_eq, tensorMap_comp, Category.comp_id,
      Category.id_comp]
  id_tensorHom_id X Y := by
    rw [tensorHom_eq, id_eq, id_eq, tensorMap_homMk, id_tensorHom_id, id_tensorHom_id]
    rfl
  tensorHom_comp_tensorHom f g f' g' := tensorMap_comp f g f' g'
  whiskerLeft_id X Y := by
    rw [whiskerLeft_eq, id_eq, id_eq, tensorMap_homMk, id_tensorHom_id, id_tensorHom_id]
    rfl
  id_whiskerRight X Y := by
    rw [whiskerRight_eq, id_eq, id_eq, tensorMap_homMk, id_tensorHom_id, id_tensorHom_id]
    rfl
  associator_naturality f g h := by
    simp only [tensorHom_eq, associator_eq]
    induction f using hom_induction with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, LinearMap.add_apply, Preadditive.add_comp, Preadditive.comp_add, hx, hy]
    | homMk a b =>
      induction g using hom_induction with
      | zero => simp
      | add x y hx hy =>
        simp only [map_add, LinearMap.add_apply, Preadditive.add_comp, Preadditive.comp_add, hx, hy]
      | homMk c d =>
        induction h using hom_induction with
        | zero => simp
        | add x y hx hy =>
          simp only [map_add, Preadditive.add_comp, Preadditive.comp_add, hx, hy]
        | homMk e e' => simp
  leftUnitor_naturality f := by
    induction f using hom_induction with
    | zero => simp [whiskerLeft_eq]
    | add x y hx hy => simp only [whiskerLeft_eq] at hx hy; simp [whiskerLeft_eq, hx, hy]
    | homMk a b =>
      simp [whiskerLeft_eq, MonoidalCategoryStruct.leftUnitor, id_eq]
      exact congrArg₂ homMk (leftUnitor_naturality a) (leftUnitor_naturality b)
  rightUnitor_naturality f := by
    induction f using hom_induction with
    | zero => simp [whiskerRight_eq]
    | add x y hx hy => simp only [whiskerRight_eq] at hx hy; simp [whiskerRight_eq, hx, hy]
    | homMk a b =>
      simp [whiskerRight_eq, MonoidalCategoryStruct.rightUnitor, id_eq]
      exact congrArg₂ homMk (rightUnitor_naturality a) (rightUnitor_naturality b)
  pentagon W X Y Z := by
    simp [whiskerLeft_eq, whiskerRight_eq, associator_eq, id_eq]
    exact congrArg₂ homMk (pentagon ..) (pentagon ..)
  triangle X Y := by
    simp [whiskerLeft_eq, whiskerRight_eq, associator_eq, MonoidalCategoryStruct.leftUnitor,
      MonoidalCategoryStruct.rightUnitor, id_eq]
    exact congrArg₂ homMk (triangle ..) (triangle ..)

/-- Pure morphisms are tensored componentwise. -/
@[simp]
theorem homMk_tensorHom {A A' B B' : LinearTensor k C D} (a : A.fst ⟶ A'.fst)
    (b : A.snd ⟶ A'.snd) (c : B.fst ⟶ B'.fst) (d : B.snd ⟶ B'.snd) :
    homMk a b ⊗ₘ homMk c d = homMk (a ⊗ₘ c) (b ⊗ₘ d) :=
  tensorMap_homMk ..

/-- Pure morphisms are whiskered componentwise. -/
@[simp]
theorem homMk_whiskerRight {A A' : LinearTensor k C D} (a : A.fst ⟶ A'.fst)
    (b : A.snd ⟶ A'.snd) (B : LinearTensor k C D) :
    homMk a b ▷ B = homMk (a ▷ B.fst) (b ▷ B.snd) := by
  rw [whiskerRight_eq, id_eq, tensorMap_homMk, tensorHom_id, tensorHom_id]

/-- Pure morphisms are whiskered componentwise. -/
@[simp]
theorem whiskerLeft_homMk (A : LinearTensor k C D) {B B' : LinearTensor k C D}
    (c : B.fst ⟶ B'.fst) (d : B.snd ⟶ B'.snd) :
    A ◁ homMk c d = homMk (A.fst ◁ c) (A.snd ◁ d) := by
  rw [whiskerLeft_eq, id_eq, tensorMap_homMk, id_tensorHom, id_tensorHom]

instance : MonoidalPreadditive (LinearTensor k C D) where
  whiskerLeft_zero := by simp [whiskerLeft_eq]
  zero_whiskerRight := by simp [whiskerRight_eq]
  whiskerLeft_add _ _ := by simp [whiskerLeft_eq]
  add_whiskerRight _ _ := by simp [whiskerRight_eq]

instance : MonoidalLinear k (LinearTensor k C D) where
  whiskerLeft_smul _ _ _ _ _ := by simp [whiskerLeft_eq]
  smul_whiskerRight _ _ _ _ _ := by simp [whiskerRight_eq]

instance : (pairProd k C D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso _ _ := Iso.refl _
      μIso_hom_natural_left _ _ := by simp [pairProd]
      μIso_hom_natural_right _ _ := by simp [pairProd]
      associativity _ _ _ := by simp [pairProd, associator_eq]
      left_unitality _ := by simp [pairProd, MonoidalCategoryStruct.leftUnitor]
      right_unitality _ := by simp [pairProd, MonoidalCategoryStruct.rightUnitor] }

variable [BraidedCategory C] [BraidedCategory D]

instance braided : BraidedCategory (LinearTensor k C D) where
  braiding X Y := isoMk (β_ X.fst Y.fst) (β_ X.snd Y.snd)
  braiding_naturality_right X Y Z f := by
    induction f using hom_induction with
    | zero => simp
    | add x y hx hy =>
      simp only [Preadditive.add_comp, Preadditive.comp_add,
        MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight, hx, hy]
    | homMk a b => simp
  braiding_naturality_left f Z := by
    induction f using hom_induction with
    | zero => simp
    | add x y hx hy =>
      simp only [Preadditive.add_comp, Preadditive.comp_add,
        MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight, hx, hy]
    | homMk a b => simp
  hexagon_forward X Y Z := by
    simp [associator_eq]
    exact congrArg₂ homMk (BraidedCategory.hexagon_forward ..) (BraidedCategory.hexagon_forward ..)
  hexagon_reverse X Y Z := by
    simp [MonoidalCategoryStruct.associator]
    exact congrArg₂ homMk (BraidedCategory.hexagon_reverse ..) (BraidedCategory.hexagon_reverse ..)

/-- The braiding of pairs is componentwise. -/
theorem braiding_hom_eq (X Y : LinearTensor k C D) :
    (β_ X Y).hom = homMk (β_ X.fst Y.fst).hom (β_ X.snd Y.snd).hom :=
  rfl

end Monoidal

end

end LinearTensor

end Canon
