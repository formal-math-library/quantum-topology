import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.UnitOver

/-!
# Composites of 2-cells over an object, tensored with an identity

Tensoring with an identity is a pseudofunctor, so tensored cells over an object may be composed,
moved and reflected.

## Main results

* `tensorRight_postComp`, `tensorLeft_postComp`: tensored cells with their target moved.
* `IsOver.tensorRightComp₃`, `IsOver.of_tensorLeftComp₃`: composites of three and two.
* `IsOver.of_tensorLeft_unit`: tensoring with the unit reflects lying over the target.
-/

namespace Canon.BicatOver

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b c d t t' : M}
  {f f' : a ⟶ b} {Q : b ⟶ t} {P : a ⟶ t}

/-- A cell tensored on the left is the comparison of composites followed by the tensored cell. -/
theorem tensorLeft_eq (k : M) (r : f ≫ Q ≅ P) :
    tensorLeft k r = compTensorLeft k f Q ≪≫ tensorIso (Iso.refl _) r := by
  ext
  simp
  erw [← HomFunctor.tensorHom₂_comp]
  simp

/-- A cell tensored on the right is its image. -/
theorem tensorRight_eq_map (r : f ≫ Q ≅ P) (k : M) :
    tensorRight r k = map (SymmetricMonoidalHomomorphism.rightTensoring k) r := by
  rw [tensorRight_eq, SymmetricMonoidalHomomorphism.compTensorRight_eq]
  rfl

/-- A cell tensored on the left is its image. -/
theorem tensorLeft_eq_map (k : M) (r : f ≫ Q ≅ P) :
    tensorLeft k r = map (SymmetricMonoidalHomomorphism.leftTensoring k) r := by
  rw [tensorLeft_eq, SymmetricMonoidalHomomorphism.compTensorLeft_eq]
  rfl

/-- A cell with its target moved, tensored on the right. -/
theorem tensorRight_postComp (r : f ≫ Q ≅ P) (K : t ⟶ t') (k : M) :
    tensorRight (postComp r K) k =
      conj (compTensorRight P K k) (compTensorRight Q K k)
        (postComp (tensorRight r k) (tensorHom K (𝟙 k))) := by
  simp only [SymmetricMonoidalHomomorphism.compTensorRight_eq]
  rw [tensorRight_eq_map, tensorRight_eq_map, map_postComp]
  rfl

/-- A cell with its target moved, tensored on the left. -/
theorem tensorLeft_postComp (k : M) (r : f ≫ Q ≅ P) (K : t ⟶ t') :
    tensorLeft k (postComp r K) =
      conj (compTensorLeft k P K) (compTensorLeft k Q K)
        (postComp (tensorLeft k r) (tensorHom (𝟙 k) K)) := by
  simp only [SymmetricMonoidalHomomorphism.compTensorLeft_eq]
  rw [tensorLeft_eq_map, tensorLeft_eq_map, map_postComp]
  rfl

/-- A 2-cell from a composite of three to one of two, tensored on the right. -/
theorem IsOver.tensorRightComp₃ (k : M) {p q p' : M} {u₁ : a ⟶ p} {u₂ : p ⟶ q} {u₃ : q ⟶ b}
    {v₁ : a ⟶ p'} {v₂ : p' ⟶ b} {R : p ⟶ t} {S : q ⟶ t} {R' : p' ⟶ t} {r₁ : u₁ ≫ R ≅ P}
    {r₂ : u₂ ≫ S ≅ R} {r₃ : u₃ ≫ Q ≅ S} {s₁ : v₁ ≫ R' ≅ P} {s₂ : v₂ ≫ Q ≅ R'}
    {η : u₁ ≫ u₂ ≫ u₃ ⟶ v₁ ≫ v₂} (h : IsOver η (comp r₁ (comp r₂ r₃)) (comp s₁ s₂)) :
    IsOver ((comp₃TensorRight u₁ u₂ u₃ k).hom ≫ tensorHom₂ η (𝟙 (𝟙 k)) ≫
        (compTensorRight v₁ v₂ k).inv)
      (comp (BicatOver.tensorRight r₁ k)
        (comp (BicatOver.tensorRight r₂ k) (BicatOver.tensorRight r₃ k)))
      (comp (BicatOver.tensorRight s₁ k) (BicatOver.tensorRight s₂ k)) := by
  change IsOver ((_ ◁ (compTensorRight u₂ u₃ k).hom ≫ (compTensorRight u₁ (u₂ ≫ u₃) k).hom) ≫
    tensorHom₂ η _ ≫ _) _ _
  rw [Category.assoc]
  exact ((isOver_compTensorRight k r₂ r₃).whiskerLeft _).trans
    ((isOver_compTensorRight k r₁ _).trans
      ((h.tensorRight k).trans (isOver_compTensorRight k s₁ s₂).inv_cells))

/-- Three 1-morphisms tensored on the right lie over the target. -/
theorem isOver_comp₃TensorRight (k : M) {p q : M} {u₁ : a ⟶ p} {u₂ : p ⟶ q} {u₃ : q ⟶ b}
    {R : p ⟶ t} {S : q ⟶ t} (r₁ : u₁ ≫ R ≅ P) (r₂ : u₂ ≫ S ≅ R) (r₃ : u₃ ≫ Q ≅ S) :
    IsOver (comp₃TensorRight u₁ u₂ u₃ k).hom
      (comp (BicatOver.tensorRight r₁ k)
        (comp (BicatOver.tensorRight r₂ k) (BicatOver.tensorRight r₃ k)))
      (BicatOver.tensorRight (comp r₁ (comp r₂ r₃)) k) :=
  ((isOver_compTensorRight k r₂ r₃).whiskerLeft _).trans (isOver_compTensorRight k r₁ _)

/-- Tensoring with the unit on the left is injective on 2-cells. -/
theorem tensorLeft_unit_injective {η θ : f ⟶ f'}
    (h : tensorHom₂ (𝟙 (𝟙 (unit : M))) η = tensorHom₂ (𝟙 (𝟙 (unit : M))) θ) : η = θ := by
  refine whiskerLeft_injective_of_iso (leftUnitor a).counit ?_
  rw [← cancel_epi (leftUnitorNat f).hom, ← isTransformation.leftUnitorNat_natural,
    ← isTransformation.leftUnitorNat_natural, h]

/-- Tensoring with the unit on the left reflects lying over the target. -/
theorem IsOver.of_tensorLeft_unit {r : f ≫ Q ≅ P} {s : f' ≫ Q ≅ P} {η : f ⟶ f'}
    (h : IsOver (tensorHom₂ (𝟙 (𝟙 (unit : M))) η) (BicatOver.tensorLeft (unit : M) r)
      (BicatOver.tensorLeft (unit : M) s)) : IsOver η r s := by
  rw [tensorLeft_eq_map, tensorLeft_eq_map] at h
  exact IsOver.of_map (SymmetricMonoidalHomomorphism.leftTensoring (unit : M)) (η := η)
    (fun e => tensorLeft_unit_injective e) h

/-- A 2-cell from a composite of three to one of two, read off from its product with the unit. -/
theorem IsOver.of_tensorLeftComp₃ {p q p' : M} {u₁ : a ⟶ p} {u₂ : p ⟶ q} {u₃ : q ⟶ b}
    {v₁ : a ⟶ p'} {v₂ : p' ⟶ b} {R : p ⟶ t} {S : q ⟶ t} {R' : p' ⟶ t} {r₁ : u₁ ≫ R ≅ P}
    {r₂ : u₂ ≫ S ≅ R} {r₃ : u₃ ≫ Q ≅ S} {s₁ : v₁ ≫ R' ≅ P} {s₂ : v₂ ≫ Q ≅ R'}
    {η : u₁ ≫ u₂ ≫ u₃ ≅ v₁ ≫ v₂}
    (h : IsOver ((compTensorLeft (unit : M) u₁ (u₂ ≫ u₃)).hom ≫
        tensorHom₂ (𝟙 (𝟙 unit)) η.hom ≫ (compTensorLeft (unit : M) v₁ v₂).inv)
      (comp (BicatOver.tensorLeft (unit : M) r₁) (BicatOver.tensorLeft (unit : M) (comp r₂ r₃)))
      (comp (BicatOver.tensorLeft (unit : M) s₁) (BicatOver.tensorLeft (unit : M) s₂))) :
    IsOver η.hom (comp r₁ (comp r₂ r₃)) (comp s₁ s₂) :=
  IsOver.of_tensorLeft_unit
    ((h.of_trans_left (isOver_compTensorLeft (unit : M) r₁ _)).of_trans_right
      (isOver_compTensorLeft (unit : M) s₁ s₂).inv_cells)

end Canon.BicatOver
