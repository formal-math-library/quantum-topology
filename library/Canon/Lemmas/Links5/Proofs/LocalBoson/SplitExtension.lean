/-
The extension of a monoidal functor to the idempotent completion of its source.
-/
import Canon.Lemmas.CategoryTheory.KaroubiExtension
import Canon.Other.Proofs.Lemmas.Category.Karoubi.Monoidal
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The images of idempotents under a monoidal functor

Let `F : D ⥤ E` be a functor to a category in which idempotents split.  Its extension to the
idempotent completion of `D`, Mathlib's `functorExtension`, sends an idempotent `p` of `X` to an
image of `F p`.  For a monoidal functor `F` the extension is monoidal, the tensorators being those
of `F` between the images.

## Main definitions

* `Links5.imageIncl F P`, `Links5.imageProj F P`: the inclusion of the image and the projection.
* `Links5.functorExtensionMonoidal F`: the extension of a monoidal functor is monoidal.
-/

universe v u v' u'

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory Functor.LaxMonoidal
  Functor.OplaxMonoidal

namespace Links5

variable {D : Type u} [Category.{v} D] {E : Type u'} [Category.{v'} E] [IsIdempotentComplete E]
variable (F : D ⥤ E)

/-- The inclusion of the image of an idempotent. -/
noncomputable def imageIncl (P : Karoubi D) : ((functorExtension D E).obj F).obj P ⟶ F.obj P.X :=
  ((toKaroubiEquivalence E).counitIso.hom.app (((functorExtension₂ D E).obj F).obj P)).f

/-- The projection to the image of an idempotent. -/
noncomputable def imageProj (P : Karoubi D) : F.obj P.X ⟶ ((functorExtension D E).obj F).obj P :=
  ((toKaroubiEquivalence E).counitIso.inv.app (((functorExtension₂ D E).obj F).obj P)).f

/-- The image of an idempotent is a retract. -/
@[reassoc (attr := simp)]
theorem imageIncl_imageProj (P : Karoubi D) : imageIncl F P ≫ imageProj F P = 𝟙 _ :=
  congrArg Karoubi.Hom.f ((toKaroubiEquivalence E).counitIso.hom_inv_id_app
    (((functorExtension₂ D E).obj F).obj P))

/-- The projection to the image of an idempotent, followed by the inclusion, is the idempotent. -/
@[reassoc (attr := simp)]
theorem imageProj_imageIncl (P : Karoubi D) : imageProj F P ≫ imageIncl F P = F.map P.p :=
  congrArg Karoubi.Hom.f ((toKaroubiEquivalence E).counitIso.inv_hom_id_app
    (((functorExtension₂ D E).obj F).obj P))

/-- A morphism of images followed by the inclusion. -/
@[reassoc (attr := simp)]
theorem map_imageIncl {P Q : Karoubi D} (f : P ⟶ Q) :
    ((functorExtension D E).obj F).map f ≫ imageIncl F Q = imageIncl F P ≫ F.map f.f :=
  congrArg Karoubi.Hom.f ((toKaroubiEquivalence E).counitIso.hom.naturality
    (((functorExtension₂ D E).obj F).map f))

instance (P : Karoubi D) : Mono (imageIncl F P) :=
  (SplitMono.mk (imageProj F P) (imageIncl_imageProj F P)).mono

/-- The inclusion of the image is fixed by the idempotent. -/
@[reassoc (attr := simp)]
theorem imageIncl_map_p (P : Karoubi D) : imageIncl F P ≫ F.map P.p = imageIncl F P := by
  rw [← imageProj_imageIncl, imageIncl_imageProj_assoc]

/-- The projection to the image absorbs the idempotent. -/
@[reassoc (attr := simp)]
theorem map_p_imageProj (P : Karoubi D) : F.map P.p ≫ imageProj F P = imageProj F P := by
  rw [← imageProj_imageIncl, Category.assoc, imageIncl_imageProj, Category.comp_id]

/-- Any splitting of the value of the functor at an idempotent is isomorphic to the image. -/
noncomputable def imageIso (P : Karoubi D) {Y : E} (i : Y ⟶ F.obj P.X) (r : F.obj P.X ⟶ Y)
    (hir : i ≫ r = 𝟙 Y) (hri : r ≫ i = F.map P.p) : Y ≅ ((functorExtension D E).obj F).obj P where
  hom := i ≫ imageProj F P
  inv := imageIncl F P ≫ r
  hom_inv_id := by
    rw [Category.assoc, imageProj_imageIncl_assoc, ← hri, Category.assoc, hir, Category.comp_id,
      hir]
  inv_hom_id := by
    rw [Category.assoc, reassoc_of% hri, map_p_imageProj, imageIncl_imageProj]

section Monoidal

variable [MonoidalCategory D] [MonoidalCategory E] [F.Monoidal]

attribute [local instance] Canon.karoubiMonoidal

/-- The unit and the image of the unit. -/
noncomputable def imageUnitIso :
    𝟙_ E ≅ ((functorExtension D E).obj F).obj (𝟙_ (Karoubi D)) where
  hom := ε F ≫ imageProj F (𝟙_ (Karoubi D))
  inv := imageIncl F (𝟙_ (Karoubi D)) ≫ η F
  hom_inv_id := by
    rw [Category.assoc, imageProj_imageIncl_assoc]
    change ε F ≫ F.map (𝟙 (𝟙_ D)) ≫ η F = _
    simp
  inv_hom_id := by
    rw [Category.assoc, Functor.Monoidal.η_ε_assoc, imageIncl_imageProj]

/-- The comparison of the units, followed by the inclusion. -/
@[reassoc]
theorem imageUnitIso_hom_imageIncl :
    (imageUnitIso F).hom ≫ imageIncl F (𝟙_ (Karoubi D)) = ε F := by
  change (ε F ≫ imageProj F (𝟙_ (Karoubi D))) ≫ imageIncl F (𝟙_ (Karoubi D)) = ε F
  rw [Category.assoc, imageProj_imageIncl]
  exact (congrArg (ε F ≫ ·) (F.map_id _)).trans (Category.comp_id _)

/-- The tensor product of the inclusions of two images, in the value of the functor at the tensor
product. -/
@[reassoc]
theorem imageIncl_tensor (P Q : Karoubi D) :
    (imageIncl F P ⊗ₘ imageIncl F Q) ≫ μ F P.X Q.X ≫ F.map (P ⊗ Q).p =
      (imageIncl F P ⊗ₘ imageIncl F Q) ≫ μ F P.X Q.X := by
  change _ ≫ _ ≫ F.map (P.p ⊗ₘ Q.p) = _
  rw [← μ_natural, tensorHom_comp_tensorHom_assoc, imageIncl_map_p, imageIncl_map_p]

/-- The tensor product of two images and the image of the tensor product. -/
noncomputable def imageTensorIso (P Q : Karoubi D) :
    ((functorExtension D E).obj F).obj P ⊗ ((functorExtension D E).obj F).obj Q ≅
      ((functorExtension D E).obj F).obj (P ⊗ Q) where
  hom := (imageIncl F P ⊗ₘ imageIncl F Q) ≫ μ F P.X Q.X ≫ imageProj F (P ⊗ Q)
  inv := imageIncl F (P ⊗ Q) ≫ δ F P.X Q.X ≫ (imageProj F P ⊗ₘ imageProj F Q)
  hom_inv_id := by
    simp only [Category.assoc, imageProj_imageIncl_assoc]
    rw [imageIncl_tensor_assoc, Functor.Monoidal.μ_δ_assoc, tensorHom_comp_tensorHom,
      imageIncl_imageProj, imageIncl_imageProj, id_tensorHom_id]
  inv_hom_id := by
    rw [← cancel_mono (imageIncl F (P ⊗ Q))]
    simp only [Category.assoc, imageProj_imageIncl, Category.id_comp]
    rw [imageIncl_tensor, tensorHom_comp_tensorHom_assoc, imageProj_imageIncl, imageProj_imageIncl,
      μ_natural, Functor.Monoidal.δ_μ_assoc]
    exact imageIncl_map_p F (P ⊗ Q)

/-- The comparison of the tensor products, followed by the inclusion. -/
@[reassoc]
theorem imageTensorIso_hom_imageIncl (P Q : Karoubi D) :
    (imageTensorIso F P Q).hom ≫ imageIncl F (P ⊗ Q) =
      (imageIncl F P ⊗ₘ imageIncl F Q) ≫ μ F P.X Q.X := by
  change ((imageIncl F P ⊗ₘ imageIncl F Q) ≫ μ F P.X Q.X ≫ imageProj F (P ⊗ Q)) ≫ _ = _
  simp only [Category.assoc, imageProj_imageIncl]
  exact imageIncl_tensor F P Q

/-- A tensor product of morphisms to two images, in the value of the functor at the tensor
product. -/
theorem comp_imageTensorIso_hom_imageIncl {X Y : E} (P Q : Karoubi D)
    (f : X ⟶ ((functorExtension D E).obj F).obj P) (g : Y ⟶ ((functorExtension D E).obj F).obj Q) :
    (f ⊗ₘ g) ≫ (imageTensorIso F P Q).hom ≫ imageIncl F (P ⊗ Q) =
      ((f ≫ imageIncl F P) ⊗ₘ (g ≫ imageIncl F Q)) ≫ μ F P.X Q.X := by
  rw [imageTensorIso_hom_imageIncl, tensorHom_comp_tensorHom_assoc]

/-- The extension of a monoidal functor to the idempotent completion of its source is monoidal. -/
@[instance_reducible]
noncomputable def functorExtensionMonoidal : ((functorExtension D E).obj F).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := imageUnitIso F
      μIso := imageTensorIso F
      μIso_hom_natural_left := fun {P P'} f Q => by
        rw [← cancel_mono (imageIncl F (P' ⊗ Q)), ← tensorHom_id, Category.assoc, Category.assoc,
          comp_imageTensorIso_hom_imageIncl, map_imageIncl, map_imageIncl,
          imageTensorIso_hom_imageIncl_assoc]
        change _ = _ ≫ _ ≫ F.map (f.f ⊗ₘ Q.p)
        rw [← μ_natural, tensorHom_comp_tensorHom_assoc, imageIncl_map_p, Category.id_comp]
      μIso_hom_natural_right := fun {Q Q'} P f => by
        rw [← cancel_mono (imageIncl F (P ⊗ Q')), ← id_tensorHom, Category.assoc, Category.assoc,
          comp_imageTensorIso_hom_imageIncl, map_imageIncl, map_imageIncl,
          imageTensorIso_hom_imageIncl_assoc]
        change _ = _ ≫ _ ≫ F.map (P.p ⊗ₘ f.f)
        rw [← μ_natural, tensorHom_comp_tensorHom_assoc, imageIncl_map_p, Category.id_comp]
      associativity := fun P Q R => by
        have h : imageIncl F ((P ⊗ Q) ⊗ R) ≫ F.map (α_ P Q R).hom.f =
            imageIncl F ((P ⊗ Q) ⊗ R) ≫ F.map (α_ P.X Q.X R.X).hom :=
          (congrArg (_ ≫ ·) (F.map_comp _ _)).trans
            (imageIncl_map_p_assoc F ((P ⊗ Q) ⊗ R) (F.map (α_ P.X Q.X R.X).hom))
        rw [← cancel_mono (imageIncl F (P ⊗ Q ⊗ R))]
        simp only [Category.assoc, map_imageIncl, h]
        rw [← tensorHom_id, ← id_tensorHom, comp_imageTensorIso_hom_imageIncl,
          reassoc_of% (comp_imageTensorIso_hom_imageIncl F (P ⊗ Q) R),
          imageTensorIso_hom_imageIncl, imageTensorIso_hom_imageIncl, Category.id_comp,
          Category.id_comp, ← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft_assoc,
          ← associator_naturality_assoc]
        exact congrArg (_ ≫ ·) (Functor.LaxMonoidal.associativity F P.X Q.X R.X)
      left_unitality := fun P => by
        have h : imageIncl F (𝟙_ (Karoubi D) ⊗ P) ≫ F.map (λ_ P).hom.f =
            imageIncl F (𝟙_ (Karoubi D) ⊗ P) ≫ F.map (λ_ P.X).hom := by
          have h1 : (λ_ P).hom.f = (𝟙_ (Karoubi D) ⊗ P).p ≫ (λ_ P.X).hom :=
            (leftUnitor_naturality P.p).symm.trans (congrArg (· ≫ _) (id_tensorHom _ _).symm)
          rw [h1, F.map_comp]
          exact imageIncl_map_p_assoc F (𝟙_ (Karoubi D) ⊗ P) (F.map (λ_ P.X).hom)
        rw [← cancel_mono (imageIncl F P)]
        simp only [Category.assoc, map_imageIncl, h]
        rw [← tensorHom_id, reassoc_of% (comp_imageTensorIso_hom_imageIncl F (𝟙_ (Karoubi D)) P),
          imageUnitIso_hom_imageIncl, Category.id_comp, MonoidalCategory.tensorHom_def',
          Category.assoc, ← leftUnitor_naturality]
        exact congrArg (_ ≫ ·) (Functor.LaxMonoidal.left_unitality F P.X)
      right_unitality := fun P => by
        have h : imageIncl F (P ⊗ 𝟙_ (Karoubi D)) ≫ F.map (ρ_ P).hom.f =
            imageIncl F (P ⊗ 𝟙_ (Karoubi D)) ≫ F.map (ρ_ P.X).hom := by
          have h1 : (ρ_ P).hom.f = (P ⊗ 𝟙_ (Karoubi D)).p ≫ (ρ_ P.X).hom :=
            (rightUnitor_naturality P.p).symm.trans (congrArg (· ≫ _) (tensorHom_id _ _).symm)
          rw [h1, F.map_comp]
          exact imageIncl_map_p_assoc F (P ⊗ 𝟙_ (Karoubi D)) (F.map (ρ_ P.X).hom)
        rw [← cancel_mono (imageIncl F P)]
        simp only [Category.assoc, map_imageIncl, h]
        rw [← id_tensorHom, reassoc_of% (comp_imageTensorIso_hom_imageIncl F P (𝟙_ (Karoubi D))),
          imageUnitIso_hom_imageIncl, Category.id_comp, MonoidalCategory.tensorHom_def,
          Category.assoc, ← rightUnitor_naturality]
        exact congrArg (_ ≫ ·) (Functor.LaxMonoidal.right_unitality F P.X) }

/-- A morphism between tensor products of images is determined by the morphism that it induces
between the values of the functor. -/
theorem eq_map_of_imageProj_comp {P Q P' Q' : Karoubi D} (f : P ⊗ Q ⟶ P' ⊗ Q')
    {c : ((functorExtension D E).obj F).obj P ⊗ ((functorExtension D E).obj F).obj Q ⟶
      ((functorExtension D E).obj F).obj P' ⊗ ((functorExtension D E).obj F).obj Q'}
    (h : (imageProj F P ⊗ₘ imageProj F Q) ≫ c ≫ (imageIncl F P' ⊗ₘ imageIncl F Q') =
      μ F P.X Q.X ≫ F.map f.f ≫ δ F P'.X Q'.X) :
    c = (imageTensorIso F P Q).hom ≫ ((functorExtension D E).obj F).map f ≫
      (imageTensorIso F P' Q').inv := by
  have h1 : (imageTensorIso F P Q).hom ≫ ((functorExtension D E).obj F).map f ≫
      (imageTensorIso F P' Q').inv = (imageIncl F P ⊗ₘ imageIncl F Q) ≫
        (μ F P.X Q.X ≫ F.map f.f ≫ δ F P'.X Q'.X) ≫ (imageProj F P' ⊗ₘ imageProj F Q') := by
    change _ ≫ _ ≫ imageIncl F (P' ⊗ Q') ≫ δ F P'.X Q'.X ≫ _ = _
    rw [map_imageIncl_assoc, imageTensorIso_hom_imageIncl_assoc]
    simp only [Category.assoc]
  rw [h1, ← h]
  simp only [Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc,
    imageIncl_imageProj, id_tensorHom_id, Category.comp_id, Category.id_comp]

end Monoidal

end Links5
