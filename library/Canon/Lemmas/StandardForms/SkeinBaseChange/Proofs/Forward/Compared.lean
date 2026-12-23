/-
The category of colours compared along a monoidal functor.
-/
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Recolour
import Canon.StandardForms.SkeinBaseChange.Recolour
import Canon.TensorCat.Ribbon

/-!
# Colours compared along a monoidal functor

For a monoidal functor `F : C ⥤ V` the category `Compared F` has as objects an object `X` of `C`,
an object `Y` of `V` and an isomorphism `F X ≅ Y`, and as morphisms those of `C`. It is equivalent
to `C`, and both projections carry tensor products, the unit and duals to themselves: a change of
colours along `F` is the lift to this category followed by a change of colours along a functor
that is strict on objects.

## Main definitions

* `StandardForms.SkeinBaseChange.Compared F`: the category.
* `StandardForms.SkeinBaseChange.Compared.fst`, `snd`: the two projections.
* `StandardForms.SkeinBaseChange.Compared.twist`: the twist of `C` on this category.

## Main results

* `StandardForms.SkeinBaseChange.Compared.isRecolouring_fst`, `isRecolouring_snd`.
-/

open CategoryTheory MonoidalCategory LatticeConjectures.Skein
open CategoryTheory.Functor.LaxMonoidal (ε μ)
open CategoryTheory.Functor.OplaxMonoidal (δ η)

universe v u v' u'

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {C : Type u} [Category.{v} C] {V : Type u'} [Category.{v'} V]

/-- An object of `C`, an object of `V` and an isomorphism of the image of the first with the
second. -/
structure ComparedObj (F : C ⥤ V) where
  /-- The object of the source. -/
  left : C
  /-- The object of the target. -/
  right : V
  /-- The comparison. -/
  iso : F.obj left ≅ right

/-- The category of compared objects, with the morphisms of the source. -/
abbrev Compared (F : C ⥤ V) : Type max u u' v' :=
  InducedCategory C (ComparedObj.left : ComparedObj F → C)

namespace Compared

variable {F : C ⥤ V}

/-- The object with the three given parts. -/
abbrev mk (X : C) (Y : V) (e : F.obj X ≅ Y) : Compared F :=
  ComparedObj.mk X Y e

variable (F) in
/-- An object of the source with its image. -/
def lift (X : C) : Compared F :=
  mk X (F.obj X) (Iso.refl _)

variable (F) in
/-- The projection to the source. -/
@[simps]
def fst : Compared F ⥤ C where
  obj P := P.left
  map f := f.hom

variable (F) in
/-- The projection to the target. -/
@[simps]
def snd : Compared F ⥤ V where
  obj P := P.right
  map {P Q} f := P.iso.inv ≫ F.map f.hom ≫ Q.iso.hom

variable [MonoidalCategory C] [MonoidalCategory V]

section Monoidal

variable [F.Monoidal]

/-- Compared objects with the componentwise tensor product. -/
instance instMonoidalCategoryStruct : MonoidalCategoryStruct (Compared F) where
  tensorObj P Q := mk (P.left ⊗ Q.left) (P.right ⊗ Q.right)
    ((Functor.Monoidal.μIso F _ _).symm ≪≫ (P.iso ⊗ᵢ Q.iso))
  whiskerLeft P _ _ f := InducedCategory.homMk (P.left ◁ f.hom)
  whiskerRight f P := InducedCategory.homMk (f.hom ▷ P.left)
  tensorHom f g := InducedCategory.homMk (f.hom ⊗ₘ g.hom)
  tensorUnit := mk (𝟙_ C) (𝟙_ V) (Functor.Monoidal.εIso F).symm
  associator P Q R := InducedCategory.isoMk (α_ P.left Q.left R.left)
  leftUnitor P := InducedCategory.isoMk (λ_ P.left)
  rightUnitor P := InducedCategory.isoMk (ρ_ P.left)

/-- The source of a tensor product. -/
@[simp] theorem tensor_left (P Q : Compared F) : (P ⊗ Q).left = (P.left ⊗ Q.left) := rfl

/-- The underlying morphism of a product. -/
@[simp] theorem tensorHom_hom {P Q P' Q' : Compared F} (f : P ⟶ Q) (g : P' ⟶ Q') :
    (f ⊗ₘ g).hom = f.hom ⊗ₘ g.hom := rfl

/-- The underlying morphism of an associator. -/
@[simp] theorem associator_hom (P Q R : Compared F) :
    (α_ P Q R).hom.hom = (α_ P.left Q.left R.left).hom := rfl

/-- The underlying morphism of a left unitor. -/
@[simp] theorem leftUnitor_hom (P : Compared F) : (λ_ P).hom.hom = (λ_ P.left).hom := rfl

/-- The underlying morphism of a right unitor. -/
@[simp] theorem rightUnitor_hom (P : Compared F) : (ρ_ P).hom.hom = (ρ_ P.left).hom := rfl

/-- Compared objects form a monoidal category. -/
instance instMonoidalCategory : MonoidalCategory (Compared F) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun P Q => InducedCategory.hom_ext (id_tensorHom_id P.left Q.left))
    (id_tensorHom := fun P _ _ f => InducedCategory.hom_ext (id_tensorHom P.left f.hom))
    (tensorHom_id := fun f P => InducedCategory.hom_ext (tensorHom_id f.hom P.left))
    (tensorHom_comp_tensorHom := fun f g h i =>
      InducedCategory.hom_ext (tensorHom_comp_tensorHom f.hom g.hom h.hom i.hom))
    (associator_naturality := fun f g h =>
      InducedCategory.hom_ext (associator_naturality f.hom g.hom h.hom))
    (leftUnitor_naturality := fun f => InducedCategory.hom_ext (by
      simp [MonoidalCategoryStruct.tensorUnit]))
    (rightUnitor_naturality := fun f => InducedCategory.hom_ext (by
      simp [MonoidalCategoryStruct.tensorUnit]))
    (pentagon := fun P Q R S =>
      InducedCategory.hom_ext (by simp))
    (triangle := fun P Q => InducedCategory.hom_ext (by
      simp [MonoidalCategoryStruct.tensorUnit]))

variable [RightRigidCategory C] [RightRigidCategory V]

variable (F) in
/-- The dual of an isomorphism, from the dual of its source. -/
def dualIso {X Y : V} (e : X ≅ Y) : (Xᘁ : V) ≅ (Yᘁ : V) where
  hom := e.invᘁ
  inv := e.homᘁ
  hom_inv_id := by rw [← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id]
  inv_hom_id := by rw [← comp_rightAdjointMate, e.inv_hom_id, rightAdjointMate_id]

/-- Every compared object has its componentwise dual as a right dual. -/
instance instRightRigidCategory : RightRigidCategory (Compared F) where
  rightDual P :=
    { rightDual := mk P.leftᘁ P.rightᘁ (dualComparison F P.left ≪≫ dualIso P.iso)
      exact :=
        { coevaluation' := InducedCategory.homMk (η_ P.left P.leftᘁ)
          evaluation' := InducedCategory.homMk (ε_ P.left P.leftᘁ)
          coevaluation_evaluation' := InducedCategory.hom_ext
            (ExactPairing.coevaluation_evaluation P.left P.leftᘁ)
          evaluation_coevaluation' := InducedCategory.hom_ext
            (ExactPairing.evaluation_coevaluation P.left P.leftᘁ) } }

/-- The first projection carries tensor products, the unit and duals to themselves. -/
theorem isStrictOnObjects_fst : IsStrictOnObjects (fst F) :=
  ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- The second projection carries tensor products, the unit and duals to themselves. -/
theorem isStrictOnObjects_snd : IsStrictOnObjects (snd F) :=
  ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩

omit [RightRigidCategory C] [RightRigidCategory V] in
/-- The second projection carries products of morphisms to products. -/
theorem snd_map_tensorHom {P Q P' Q' : Compared F} (f : P ⟶ Q) (g : P' ⟶ Q') :
    (snd F).map (f ⊗ₘ g) = (snd F).map f ⊗ₘ (snd F).map g := by
  change ((P.iso.inv ⊗ₘ P'.iso.inv) ≫ μ F _ _) ≫ F.map (f.hom ⊗ₘ g.hom) ≫
    δ F _ _ ≫ (Q.iso.hom ⊗ₘ Q'.iso.hom) = _
  rw [Category.assoc, ← Functor.LaxMonoidal.μ_natural_assoc, Functor.Monoidal.μ_δ_assoc,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  rfl

variable [BraidedCategory C] [BraidedCategory V]

/-- The braiding of the source. -/
instance instBraidedCategory : BraidedCategory (Compared F) where
  braiding P Q := InducedCategory.isoMk (β_ P.left Q.left)
  braiding_naturality_left f P := InducedCategory.hom_ext
    (BraidedCategory.braiding_naturality_left f.hom P.left)
  braiding_naturality_right P _ _ f := InducedCategory.hom_ext
    (BraidedCategory.braiding_naturality_right P.left f.hom)
  hexagon_forward P Q R := InducedCategory.hom_ext
    (BraidedCategory.hexagon_forward P.left Q.left R.left)
  hexagon_reverse P Q R := InducedCategory.hom_ext
    (BraidedCategory.hexagon_reverse P.left Q.left R.left)

/-- The first projection is monoidal with identities as comparisons. -/
instance instMonoidalFst : (fst F).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun P Q R => by
        change 𝟙 (P.left ⊗ Q.left) ▷ R.left ≫ 𝟙 _ ≫ (α_ P.left Q.left R.left).hom = _
        simp [fst, MonoidalCategoryStruct.tensorObj]
      left_unitality := fun P => by
        change (λ_ P.left).hom = 𝟙 (𝟙_ C) ▷ P.left ≫ 𝟙 _ ≫ (λ_ P.left).hom
        simp
      right_unitality := fun P => by
        change (ρ_ P.left).hom = P.left ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ (ρ_ P.left).hom
        simp }

/-- The first projection is braided. -/
instance instBraidedFst : (fst F).Braided where
  braided P Q := by
    change 𝟙 _ ≫ (β_ P.left Q.left).hom = (β_ P.left Q.left).hom ≫ 𝟙 _
    simp

variable (F) in
/-- The twist of the source on compared objects. -/
def twist (θ : 𝟭 C ≅ 𝟭 C) : 𝟭 (Compared F) ≅ 𝟭 (Compared F) :=
  NatIso.ofComponents (fun P => InducedCategory.isoMk (θ.app P.left))
    fun f => InducedCategory.hom_ext (θ.hom.naturality f.hom)

omit [BraidedCategory V] in
/-- The twist of the source is a ribbon structure on compared objects. -/
theorem isRibbon_twist {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) :
    TensorCat.IsRibbon (twist F θ) :=
  ⟨fun P Q => InducedCategory.hom_ext (hθ.1 P.left Q.left),
    fun P => InducedCategory.hom_ext (hθ.2 P.left)⟩

omit [BraidedCategory V] in
/-- The first projection is a recolouring. -/
theorem isRecolouring_fst (θ : 𝟭 C ≅ 𝟭 C) :
    LatticeConjectures.Skein.IsRecolouring (fst F) (twist F θ) θ where
  toIsStrictOnObjects := isStrictOnObjects_fst
  map_ε := HEq.rfl
  map_μ _ _ := HEq.rfl
  map_coevaluation _ := HEq.rfl
  map_evaluation _ := HEq.rfl
  map_twist _ := rfl

omit [RightRigidCategory C] [RightRigidCategory V] [BraidedCategory C] [BraidedCategory V] in
/-- The second projection is monoidal with identities as comparisons. -/
instance instMonoidalSnd : (snd F).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun {P Q} f R => by
        rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id f,
          snd_map_tensorHom, (snd F).map_id]
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun R f => by
        rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom R f,
          snd_map_tensorHom, (snd F).map_id]
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun P Q R => by
        change 𝟙 (P.right ⊗ Q.right) ▷ R.right ≫ 𝟙 _ ≫
            ((((P.iso.inv ⊗ₘ Q.iso.inv) ≫ μ F _ _) ⊗ₘ R.iso.inv) ≫ μ F _ _) ≫
              F.map (α_ P.left Q.left R.left).hom ≫ δ F _ _ ≫
                (P.iso.hom ⊗ₘ δ F _ _ ≫ (Q.iso.hom ⊗ₘ R.iso.hom)) =
          (α_ P.right Q.right R.right).hom ≫ P.right ◁ 𝟙 _ ≫ 𝟙 _
        have h : ((P.iso.inv ⊗ₘ Q.iso.inv) ≫ μ F P.left Q.left) ⊗ₘ R.iso.inv =
            ((P.iso.inv ⊗ₘ Q.iso.inv) ⊗ₘ R.iso.inv) ≫ μ F P.left Q.left ▷ F.obj R.left := by
          rw [← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
        rw [h]
        simp only [Category.assoc]
        rw [Functor.LaxMonoidal.associativity_assoc, Functor.Monoidal.μ_δ_assoc,
          associator_naturality_assoc, ← MonoidalCategory.id_tensorHom (F.obj P.left),
          tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Functor.Monoidal.μ_δ_assoc,
          tensorHom_comp_tensorHom]
        simp
      left_unitality := fun P => by
        change (λ_ P.right).hom = 𝟙 (𝟙_ V) ▷ P.right ≫ 𝟙 _ ≫
          ((ε F ⊗ₘ P.iso.inv) ≫ μ F _ _) ≫ F.map (λ_ P.left).hom ≫ P.iso.hom
        rw [MonoidalCategory.tensorHom_def', Category.assoc, Category.assoc,
          ← Functor.LaxMonoidal.left_unitality_assoc, leftUnitor_naturality_assoc,
          P.iso.inv_hom_id]
        simp
      right_unitality := fun P => by
        change (ρ_ P.right).hom = P.right ◁ 𝟙 (𝟙_ V) ≫ 𝟙 _ ≫
          ((P.iso.inv ⊗ₘ ε F) ≫ μ F _ _) ≫ F.map (ρ_ P.left).hom ≫ P.iso.hom
        rw [MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc,
          ← Functor.LaxMonoidal.right_unitality_assoc, rightUnitor_naturality_assoc,
          P.iso.inv_hom_id]
        simp }

end Monoidal

variable [RightRigidCategory C] [RightRigidCategory V] [BraidedCategory C] [BraidedCategory V]
  [F.Braided]

/-- The second projection is braided. -/
instance instBraidedSnd : (snd F).Braided where
  braided P Q := by
    change 𝟙 _ ≫ ((P.iso.inv ⊗ₘ Q.iso.inv) ≫ μ F _ _) ≫ F.map (β_ P.left Q.left).hom ≫
      δ F _ _ ≫ (Q.iso.hom ⊗ₘ P.iso.hom) = (β_ P.right Q.right).hom ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, Category.assoc,
      Functor.LaxBraided.braided_assoc, Functor.Monoidal.μ_δ_assoc,
      ← BraidedCategory.braiding_naturality, tensorHom_comp_tensorHom_assoc, P.iso.inv_hom_id,
      Q.iso.inv_hom_id]
    simp

/-- The coevaluation of the image pairing, read through the comparison of duals. -/
theorem coevaluation_dualComparison (X : C) :
    (ε F ≫ F.map (η_ X Xᘁ) ≫ δ F X Xᘁ) ≫ F.obj X ◁ (dualComparison F X).hom =
      η_ (F.obj X) (F.obj X)ᘁ := by
  refine ((@coevaluation_comp_rightAdjointMate _ _ _ (F.obj X) (F.obj X)
    ⟨(F.obj X)ᘁ⟩ (@HasRightDual.mk _ _ _ _ (F.obj Xᘁ) (Functor.Monoidal.mapExactPairing F X Xᘁ))
    (𝟙 _))).trans ?_
  simp

/-- The evaluation of the image pairing, read through the comparison of duals. -/
theorem dualComparison_evaluation (X : C) :
    (dualComparison F X).hom ▷ F.obj X ≫ ε_ (F.obj X) (F.obj X)ᘁ =
      μ F Xᘁ X ≫ F.map (ε_ X Xᘁ) ≫ η F := by
  refine ((@rightAdjointMate_comp_evaluation _ _ _ (F.obj X) (F.obj X)
    ⟨(F.obj X)ᘁ⟩ (@HasRightDual.mk _ _ _ _ (F.obj Xᘁ) (Functor.Monoidal.mapExactPairing F X Xᘁ))
    (𝟙 _))).trans ?_
  simp
  rfl

/-- The second projection is a recolouring. -/
theorem isRecolouring_snd {θ : 𝟭 C ≅ 𝟭 C} {θV : 𝟭 V ≅ 𝟭 V}
    (hF : ∀ X, F.map (θ.hom.app X) = θV.hom.app (F.obj X)) :
    LatticeConjectures.Skein.IsRecolouring (snd F) (twist F θ) θV where
  toIsStrictOnObjects := isStrictOnObjects_snd
  map_ε := HEq.rfl
  map_μ _ _ := HEq.rfl
  map_coevaluation P := heq_of_eq (by
    change ε F ≫ F.map (η_ P.left P.leftᘁ) ≫ δ F _ _ ≫
      (P.iso.hom ⊗ₘ (dualComparison F P.left).hom ≫ P.iso.invᘁ) = η_ P.right P.rightᘁ
    have h := coevaluation_dualComparison (F := F) P.left =≫ (P.iso.hom ⊗ₘ P.iso.invᘁ)
    simp only [Category.assoc] at h
    rw [← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp] at h
    rw [h, MonoidalCategory.tensorHom_def', coevaluation_comp_rightAdjointMate_assoc,
      ← comp_whiskerRight, P.iso.inv_hom_id, id_whiskerRight, Category.comp_id])
  map_evaluation P := heq_of_eq (by
    change (((P.iso.homᘁ ≫ (dualComparison F P.left).inv) ⊗ₘ P.iso.inv) ≫ μ F _ _) ≫
      F.map (ε_ P.left P.leftᘁ) ≫ η F = ε_ P.right P.rightᘁ
    rw [Category.assoc, ← dualComparison_evaluation, ← MonoidalCategory.tensorHom_id,
      tensorHom_comp_tensorHom_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.comp_id, MonoidalCategory.tensorHom_def', Category.assoc,
      rightAdjointMate_comp_evaluation, ← whiskerLeft_comp_assoc, P.iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp])
  map_twist P := by
    change P.iso.inv ≫ F.map (θ.hom.app P.left) ≫ P.iso.hom = θV.hom.app P.right
    rw [hF]
    simpa using P.iso.inv ≫= (θV.hom.naturality P.iso.hom).symm

end Compared

end StandardForms.SkeinBaseChange

end
