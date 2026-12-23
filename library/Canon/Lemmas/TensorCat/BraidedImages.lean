/-
Images of morphisms under braided monoidal functors.
-/
import Canon.DefectTQFT.Orbifold.SpecialDatum
import Canon.Lemmas.TensorCat.PivotalFunctorDual
import Canon.TensorCat.FRS.InductionBimodule

/-!
# Images of morphisms under braided monoidal functors

The value of a diagram under a braided monoidal functor is found from the values of its pieces, once
the images of the objects have been identified with given objects.

## Main definitions

* `TensorCat.IsImage F u v f g`: the functor `F` carries the morphism `f` to `g`, where `u` and `v`
  are isomorphisms of the images of its source and its target with given objects.
* `TensorCat.imageTensor u v`, `TensorCat.imageDual u`: these isomorphisms for products and duals.

## Main results

* `TensorCat.isImage_braiding`, `TensorCat.isImage_evaluation`, `TensorCat.isImage_coevaluation`:
  the images of crossings, caps and cups.
* `TensorCat.IsImage.mate`: the mate of a morphism goes to the mate of its image.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory BraidedCategory

noncomputable section

namespace TensorCat

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] {C : Type u₂} [Category.{v₂} C] {F : 𝒟 ⥤ C}
  {X X' Y Y' Z : 𝒟} {M M' N N' P : C} {u : F.obj X ≅ M} {v : F.obj Y ≅ N} {w : F.obj Z ≅ P}
  {u' : F.obj X' ≅ M'} {v' : F.obj Y' ≅ N'}

/-- The functor `F` carries the morphism `f` to `g`, up to the isomorphisms `u` and `v`. -/
def IsImage (F : 𝒟 ⥤ C) (u : F.obj X ≅ M) (v : F.obj Y ≅ N) (f : X ⟶ Y) (g : M ⟶ N) : Prop :=
  F.map f ≫ v.hom = u.hom ≫ g

theorem IsImage.comp {f : X ⟶ Y} {f' : Y ⟶ Z} {g : M ⟶ N} {g' : N ⟶ P} (h : IsImage F u v f g)
    (h' : IsImage F v w f' g') : IsImage F u w (f ≫ f') (g ≫ g') := by
  unfold IsImage at *
  rw [Functor.map_comp, Category.assoc, h', reassoc_of% h]

theorem isImage_id : IsImage F u u (𝟙 X) (𝟙 M) := by
  simp [IsImage]

/-- The inverse of a morphism has the inverse image. -/
theorem IsImage.symm {f : X ≅ Y} {g : M ≅ N} (h : IsImage F u v f.hom g.hom) :
    IsImage F v u f.inv g.inv := by
  unfold IsImage at *
  rw [← cancel_epi (F.map f.hom), ← Functor.map_comp_assoc, f.hom_inv_id, reassoc_of% h,
    g.hom_inv_id]
  simp

/-- The image of a morphism is unique. -/
theorem IsImage.unique {f : X ⟶ Y} {g g' : M ⟶ N} (h : IsImage F u v f g)
    (h' : IsImage F u v f g') : g = g' :=
  (cancel_epi u.hom).1 (Eq.trans (Eq.symm h) h')

section Monoidal

variable [MonoidalCategory 𝒟] [MonoidalCategory C] [F.Monoidal]

/-- The image of a tensor product up to isomorphism. -/
def imageTensor (u : F.obj X ≅ M) (v : F.obj Y ≅ N) : F.obj (X ⊗ Y) ≅ M ⊗ N :=
  (μIso F X Y).symm ≪≫ (u ⊗ᵢ v)

theorem imageTensor_hom : (imageTensor u v).hom = δ F X Y ≫ (u.hom ⊗ₘ v.hom) := rfl

theorem IsImage.tensor {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : M ⟶ N} {g' : M' ⟶ N'}
    (h : IsImage F u v f g) (h' : IsImage F u' v' f' g') :
    IsImage F (imageTensor u u') (imageTensor v v') (f ⊗ₘ f') (g ⊗ₘ g') := by
  unfold IsImage at *
  rw [imageTensor_hom, imageTensor_hom, ← δ_natural_assoc, tensorHom_comp_tensorHom, h, h',
    Category.assoc, tensorHom_comp_tensorHom]

theorem IsImage.whiskerRight {f : X ⟶ Y} {g : M ⟶ N} (h : IsImage F u v f g) :
    IsImage F (imageTensor u w) (imageTensor v w) (f ▷ Z) (g ▷ P) := by
  rw [← tensorHom_id, ← tensorHom_id]
  exact h.tensor isImage_id

theorem IsImage.whiskerLeft {f : X ⟶ Y} {g : M ⟶ N} (h : IsImage F u v f g) :
    IsImage F (imageTensor w u) (imageTensor w v) (Z ◁ f) (P ◁ g) := by
  rw [← id_tensorHom, ← id_tensorHom]
  exact isImage_id.tensor h

theorem isImage_associator :
    IsImage F (imageTensor (imageTensor u v) w) (imageTensor u (imageTensor v w))
      (α_ X Y Z).hom (α_ M N P).hom := by
  have h1 : (u.hom ⊗ₘ δ F Y Z ≫ (v.hom ⊗ₘ w.hom)) =
      F.obj X ◁ δ F Y Z ≫ (u.hom ⊗ₘ (v.hom ⊗ₘ w.hom)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  have h2 : (δ F X Y ≫ (u.hom ⊗ₘ v.hom) ⊗ₘ w.hom) =
      δ F X Y ▷ F.obj Z ≫ ((u.hom ⊗ₘ v.hom) ⊗ₘ w.hom) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  simp only [IsImage, imageTensor_hom]
  rw [h1, h2, ← Functor.OplaxMonoidal.associativity_assoc, Category.assoc, Category.assoc,
    associator_naturality]

theorem isImage_leftUnitor :
    IsImage F (imageTensor (εIso F).symm u) u (λ_ X).hom (λ_ M).hom := by
  simp only [IsImage, imageTensor_hom, map_leftUnitor, Category.assoc]
  simp [tensorHom_def]

theorem isImage_rightUnitor :
    IsImage F (imageTensor u (εIso F).symm) u (ρ_ X).hom (ρ_ M).hom := by
  simp only [IsImage, imageTensor_hom, map_rightUnitor, Category.assoc]
  simp [tensorHom_def']

end Monoidal

section Braided

variable [MonoidalCategory 𝒟] [MonoidalCategory C] [BraidedCategory 𝒟] [BraidedCategory C]
  [F.Braided]

theorem isImage_braiding :
    IsImage F (imageTensor u v) (imageTensor v u) (β_ X Y).hom (β_ M N).hom := by
  simp only [IsImage, imageTensor_hom, Functor.map_braiding, Category.assoc, μ_δ_assoc]
  simp

theorem isImage_crossLeftwards (ov : Bool) :
    IsImage F (imageTensor v u) (imageTensor u v) (crossLeftwards ov X Y).hom
      (crossLeftwards ov M N).hom := by
  cases ov
  · exact isImage_braiding
  · exact (isImage_braiding (F := F) (u := u) (v := v)).symm

section Rigid

variable [RightRigidCategory 𝒟] [RightRigidCategory C]

/-- The image of a dual up to isomorphism. -/
def imageDual (u : F.obj X ≅ M) : F.obj (Xᘁ : 𝒟) ≅ (Mᘁ : C) :=
  mapRightDualIso F X ≪≫
    { hom := u.invᘁ
      inv := u.homᘁ
      hom_inv_id := by rw [← comp_rightAdjointMate, u.hom_inv_id, rightAdjointMate_id]
      inv_hom_id := by rw [← comp_rightAdjointMate, u.inv_hom_id, rightAdjointMate_id] }

theorem isImage_evaluation :
    IsImage F (imageTensor (imageDual u) u) (εIso F).symm (ε_ X (Xᘁ : 𝒟)) (ε_ M (Mᘁ : C)) := by
  have h := mapRightDualIso_hom_evaluation F X
  have h1 : (u.invᘁ ⊗ₘ u.hom) ≫ ε_ M (Mᘁ : C) = ε_ (F.obj X) ((F.obj X)ᘁ : C) := by
    rw [tensorHom_def', Category.assoc, rightAdjointMate_comp_evaluation,
      ← MonoidalCategory.whiskerLeft_comp_assoc, u.hom_inv_id]
    simp
  have h2 : ((imageDual u).hom ⊗ₘ u.hom) = (mapRightDualIso F X).hom ▷ F.obj X ≫
      (u.invᘁ ⊗ₘ u.hom) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
    rfl
  simp only [IsImage, imageTensor_hom]
  rw [h2, Category.assoc, Category.assoc, h1, h, δ_μ_assoc]
  rfl

theorem isImage_coevaluation :
    IsImage F (εIso F).symm (imageTensor u (imageDual u)) (η_ X (Xᘁ : 𝒟)) (η_ M (Mᘁ : C)) := by
  have h : (ε F ≫ F.map (η_ X (Xᘁ : 𝒟)) ≫ δ F X (Xᘁ : 𝒟)) ≫ F.obj X ◁ (mapRightDualIso F X).hom =
      η_ (F.obj X) ((F.obj X)ᘁ : C) :=
    (rightDualIso_spec (Functor.Monoidal.mapExactPairing F X (Xᘁ : 𝒟)) inferInstance).1
  have h1 : η_ (F.obj X) ((F.obj X)ᘁ : C) ≫ (u.hom ⊗ₘ u.invᘁ) = η_ M (Mᘁ : C) := by
    rw [tensorHom_def', ← Category.assoc, coevaluation_comp_rightAdjointMate, Category.assoc,
      ← comp_whiskerRight, u.inv_hom_id]
    simp
  have h2 : (u.hom ⊗ₘ (imageDual u).hom) = F.obj X ◁ (mapRightDualIso F X).hom ≫
      (u.hom ⊗ₘ u.invᘁ) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    rfl
  simp only [IsImage, imageTensor_hom]
  rw [h2, ← cancel_epi (ε F), ← h1, ← h]
  simp [εIso]

/-- **The mate of a morphism** goes to the mate of its image. -/
theorem IsImage.mate {f : X ⟶ Y} {g : M ⟶ N} (h : IsImage F u v f g) :
    IsImage F (imageDual v) (imageDual u) (fᘁ) (gᘁ) := by
  let k : (Nᘁ : C) ⟶ (Mᘁ : C) := (imageDual v).inv ≫ F.map (fᘁ) ≫ (imageDual u).hom
  have hk : IsImage F (imageDual v) (imageDual u) (fᘁ) k := by simp [IsImage, k]
  have h1 := (hk.whiskerRight (w := u)).comp isImage_evaluation
  have h2 := (h.whiskerLeft (w := imageDual v)).comp isImage_evaluation
  rw [rightAdjointMate_comp_evaluation] at h1
  have h3 := h1.unique h2
  rw [← rightAdjointMate_comp_evaluation] at h3
  rwa [whiskerRight_comp_evaluation_injective h3] at hk

variable {θ : 𝟭 𝒟 ≅ 𝟭 𝒟} {θ' : 𝟭 C ≅ 𝟭 C}

omit [RightRigidCategory 𝒟] [RightRigidCategory C] in
theorem isImage_twist (hF : PreservesTwist F θ θ') : IsImage F u u (θ.hom.app X) (θ'.hom.app M) :=
  (congrArg (· ≫ u.hom) (hF X)).trans (θ'.hom.naturality u.hom).symm

theorem isImage_evaluationTwisted (hF : PreservesTwist F θ θ') :
    IsImage F (imageTensor u (imageDual u)) (εIso F).symm (DefectTQFT.evaluationTwisted θ X)
      (DefectTQFT.evaluationTwisted θ' M) :=
  (isImage_twist hF).whiskerRight.comp (isImage_braiding.comp isImage_evaluation)

theorem isImage_coevaluationTwisted (hF : PreservesTwist F θ θ') :
    IsImage F (εIso F).symm (imageTensor (imageDual u) u) (coevaluationTwisted θ X)
      (coevaluationTwisted θ' M) :=
  isImage_coevaluation.comp (isImage_braiding.comp (isImage_twist hF).whiskerLeft)

end Rigid

end Braided

end TensorCat

end
