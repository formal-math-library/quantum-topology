import Canon.Lemmas.MainEquivalence.Families.ChainPoints

/-!
# Objects with chosen images

Let a category be cofibred in groupoids over a product.  An object over `ρ` in the first factor has
images along all maps out of `ρ`.  Objects with a choice of these images form a category with the
same morphisms, and images of such objects have images again.  So the images are a functor that
commutes with maps in the first factor on the nose.  Over algebras the objects with their images are
a prestack in groupoids.

## Main definitions and results

* `SatakeTheory.MainEquivalence.ImagedObject`: the objects with their images.
* `SatakeTheory.MainEquivalence.ImagedObject.imageFunctor`: the images.
* `SatakeTheory.MainEquivalence.ImagedObject.along_imageFunctor`: images of images.
* `SatakeTheory.MainEquivalence.imagedPrestack`: the prestack, with `imagedAlong`.
-/

universe u

open CategoryTheory Limits DerivedGeometry LanglandsSpectral

noncomputable section

namespace SatakeTheory.MainEquivalence

section General

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] (p : C ⥤ B × A)

/-- An object over `ρ` with an image over every object under `ρ`. -/
structure ImagedObject (ρ : B) where
  /-- The object. -/
  source : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ
  /-- The images. -/
  image (i : Under ρ) : C
  /-- The maps to the images. -/
  toImage (i : Under ρ) : source.1 ⟶ image i
  isHomLift (i : Under ρ) : p.IsHomLift (Prod.mkHom i.hom (𝟙 (p.obj source.1).2)) (toImage i)

namespace ImagedObject

variable {ρ σ τ : B}

instance : Category (ImagedObject p ρ) :=
  inferInstanceAs (Category (InducedCategory _ (source (p := p) (ρ := ρ))))

variable (ρ) in
/-- The objects without their images. -/
def forget : ImagedObject p ρ ⥤ C :=
  inducedFunctor source ⋙ Functor.Fiber.fiberInclusion

variable (ρ) in
/-- The objects over the second factor. -/
abbrev base : ImagedObject p ρ ⥤ A :=
  forget p ρ ⋙ p ⋙ CategoryTheory.Prod.snd _ _

theorem forget_comp : forget p ρ ⋙ p = Functor.prod' ((Functor.const _).obj ρ) (base p ρ) :=
  congrArg (fun F => Functor.prod' F (base p ρ)) (congrArg (inducedFunctor source ⋙ ·)
    (Functor.Fiber.fiberInclusion_comp_eq_const (p := p ⋙ CategoryTheory.Prod.fst _ _) (S := ρ)))

variable (ρ) in
/-- The images, as images of a family. -/
def images : FamilyImages p (base p ρ) (forget p ρ)
    ({ app i := i.hom } : (Functor.const _).obj ρ ⟶ Under.forget ρ) where
  obj i E := E.image i
  hom i E := E.toImage i
  isHomLift i E := E.isHomLift i

variable (hp : ∀ {a b : C} (φ : a ⟶ b), p.IsStronglyCocartesian (p.map φ) φ)

variable (ρ) in
/-- **The images**, as a functor. -/
def imageFunctor : Under ρ × ImagedObject p ρ ⥤ C :=
  (images p ρ).functor hp (forget_comp p)

/-- The images lie over the objects under `ρ`. -/
theorem imageFunctor_comp : imageFunctor p ρ hp ⋙ p = (Under.forget ρ).prod (base p ρ) :=
  (images p ρ).functor_comp hp (forget_comp p)

/-- The image over one object under `ρ`. -/
def imageAt (u : ρ ⟶ σ) : ImagedObject p ρ ⥤ (p ⋙ CategoryTheory.Prod.fst _ _).Fiber σ :=
  Functor.Fiber.inducedFunctor (F := CategoryTheory.Prod.sectR (Under.mk u) _ ⋙
    imageFunctor p ρ hp) (congrArg (CategoryTheory.Prod.sectR (Under.mk u) _ ⋙ · ⋙
      CategoryTheory.Prod.fst _ _) (imageFunctor_comp p hp))

/-- The image of an image. -/
theorem isHomLift_imageFunctor_map (E : ImagedObject p ρ) (u : ρ ⟶ σ) (j : Under σ) :
    p.IsHomLift (Prod.mkHom j.hom (𝟙 (p.obj (E.image (Under.mk u))).2))
      ((imageFunctor p ρ hp).map ((Under.homMk j.hom, 𝟙 E) :
        (Under.mk u, E) ⟶ ((Under.map u).obj j, E))) := by
  have h := isHomLift_of_comp_eq (imageFunctor_comp p hp) ((Under.homMk j.hom, 𝟙 E) :
    (Under.mk u, E) ⟶ ((Under.map u).obj j, E))
  have e := Functor.congr_obj (imageFunctor_comp p hp) (Under.mk u, E)
  have key : ∀ {y y' : A} {g : y' ⟶ y'} {a b : C} {φ : a ⟶ b}, y = y' → g = 𝟙 y' →
      p.IsHomLift (Prod.mkHom j.hom g) φ → p.IsHomLift (Prod.mkHom j.hom (𝟙 y)) φ := by
    rintro _ _ _ _ _ _ rfl rfl h
    exact h
  exact key (congrArg Prod.snd e) ((base p ρ).map_id E) h

/-- **The image over an object under `ρ`**, with the images under it. -/
def along (u : ρ ⟶ σ) : ImagedObject p ρ ⥤ ImagedObject p σ where
  obj E := ⟨(imageAt p hp u).obj E, fun j => E.image ((Under.map u).obj j), fun j =>
    (imageFunctor p ρ hp).map ((Under.homMk j.hom, 𝟙 E) : (Under.mk u, E) ⟶
      ((Under.map u).obj j, E)), isHomLift_imageFunctor_map p hp E u⟩
  map f := InducedCategory.homMk ((imageAt p hp u).map f)
  map_id E := InducedCategory.hom_ext ((imageAt p hp u).map_id E)
  map_comp f g := InducedCategory.hom_ext ((imageAt p hp u).map_comp f g)

/-- It lies over the second factor. -/
theorem along_base (u : ρ ⟶ σ) : along p hp u ⋙ base p σ = base p ρ :=
  (congrArg (CategoryTheory.Prod.sectR (Under.mk u) _ ⋙ · ⋙ CategoryTheory.Prod.snd _ _)
    (imageFunctor_comp p hp)).trans rfl

/-- The images of an image are images. -/
theorem along_imageFunctor (u : ρ ⟶ σ) :
    (𝟭 (Under σ)).prod (along p hp u) ⋙ imageFunctor p σ hp =
      (Under.map u).prod (𝟭 _) ⋙ imageFunctor p ρ hp := by
  let E : FamilyImages p (along p hp u ⋙ base p σ) (along p hp u ⋙ forget p σ)
      ({ app i := i.hom } : (Functor.const _).obj σ ⟶ Under.forget σ) :=
    ⟨fun j E => ((along p hp u).obj E).image j, fun j E => ((along p hp u).obj E).toImage j,
      fun j E => ((along p hp u).obj E).isHomLift j⟩
  have hc := congrArg (along p hp u ⋙ ·) (forget_comp p (ρ := σ))
  refine (E.functor_eq hp hc ?_ (fun _ => rfl) fun φ => ?_).trans
    (E.functor_eq hp hc ?_ (fun _ => rfl) fun φ => ?_).symm
  · exact congrArg ((𝟭 (Under σ)).prod (along p hp u) ⋙ ·) (imageFunctor_comp p hp)
  · refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Eq.trans ?_
      (congrArg (_ ≫ ·) (Category.comp_id _)).symm)
    exact (images p σ).hom_functor_map hp (forget_comp p) (((𝟭 _).prod (along p hp u)).map φ)
  · exact (congrArg ((Under.map u).prod (𝟭 _) ⋙ ·) (imageFunctor_comp p hp)).trans
      (congrArg ((Under.forget σ).prod ·) (along_base p hp u).symm)
  · refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Eq.trans ?_
      (congrArg (_ ≫ ·) (Category.comp_id _)).symm)
    refine ((imageFunctor p ρ hp).map_comp _ _).symm.trans (Eq.trans ?_
      ((imageFunctor p ρ hp).map_comp _ _))
    refine congrArg (imageFunctor p ρ hp).map (Prod.ext ?_ ?_)
    · exact Under.UnderMorphism.ext ((Under.w φ.1).trans (Category.id_comp _).symm)
    · exact (Category.id_comp _).trans (Category.comp_id _).symm

end ImagedObject

end General

section Prestack

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{0} B]
  {C : Type (u + 1)} [Category.{u} C] (p : C ⥤ B × CommAlgCat.{u} k)
  (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g) {ρ σ : B}

include hfac in
/-- Every map of objects is strongly cocartesian. -/
theorem isStronglyCocartesian_of_factors {a b : C} (φ : a ⟶ b) :
    p.IsStronglyCocartesian (p.map φ) φ :=
  ClassicalPrestack.isStronglyCocartesian_of_unique p φ fun g φ' h => hfac φ φ' g h.symm

include hlift in
/-- Every object has images. -/
theorem exists_imagedObject (a : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ) :
    ∃ E : ImagedObject p ρ, E.source = a := by
  obtain ⟨a, rfl⟩ := a
  choose b φ h using fun i : Under (p.obj a).1 => hlift a (Prod.mkHom i.hom (𝟙 (p.obj a).2))
  exact ⟨⟨⟨a, rfl⟩, b, φ, h⟩, rfl⟩

include hlift hfac in
variable (ρ) in
/-- **The objects over one operation with their images**, as a prestack in groupoids on algebras. -/
def imagedPrestack : ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor (ImagedObject.base p ρ)
  exists_lift a S f := by
    let g : (operationFibre p hlift hfac ρ).p.obj a.source ⟶ S := f
    obtain ⟨b, φ, hφ⟩ := (operationFibre p hlift hfac ρ).exists_lift a.source g
    have h := IsHomLift.fac' (operationFibre p hlift hfac ρ).p g φ
    have h' := IsHomLift.codomain_eq (operationFibre p hlift hfac ρ).p g φ
    obtain ⟨E, rfl⟩ := exists_imagedObject p hlift b
    exact ⟨E, InducedCategory.homMk φ, IsHomLift.of_fac' _ _ _ rfl h' h⟩
  isStronglyCocartesian {a b} φ :=
    ClassicalPrestack.isStronglyCocartesian_of_unique _ φ fun {c} g φ' h => by
      have key : ∀ {a b c : (operationFibre p hlift hfac ρ).obj} (φ : a ⟶ b) (φ' : a ⟶ c)
          (g : (operationFibre p hlift hfac ρ).p.obj b ⟶ (operationFibre p hlift hfac ρ).p.obj c),
          (operationFibre p hlift hfac ρ).p.map φ' = (operationFibre p hlift hfac ρ).p.map φ ≫ g →
          ∃! χ : b ⟶ c, (operationFibre p hlift hfac ρ).p.map χ = g ∧ φ ≫ χ = φ' := by
        intro a b c φ φ' g h
        have := (operationFibre p hlift hfac ρ).isStronglyCocartesian φ
        obtain ⟨χ, ⟨hχ, hc⟩, hu⟩ := Functor.IsStronglyCocartesian.universal_property
          (operationFibre p hlift hfac ρ).p ((operationFibre p hlift hfac ρ).p.map φ) φ g _ h φ'
        exact ⟨χ, ⟨(IsHomLift.eq_of_isHomLift _ g χ).symm, hc⟩, fun χ' h₁ =>
          hu χ' ⟨h₁.1 ▸ IsHomLift.map _ χ', h₁.2⟩⟩
      obtain ⟨χ, ⟨hχ, hc⟩, hu⟩ := key φ.hom φ'.hom g h
      exact ⟨InducedCategory.homMk χ, ⟨hχ, InducedCategory.hom_ext hc⟩, fun χ' h₁ =>
        InducedCategory.hom_ext (hu χ'.hom ⟨h₁.1, congrArg InducedCategory.Hom.hom h₁.2⟩)⟩

variable {p hlift hfac} in
/-- Images over an object under `ρ`, as a morphism of prestacks. -/
def imagedAlong (u : ρ ⟶ σ) : (imagedPrestack p hlift hfac ρ).toBasedCategory ⥤ᵇ
    (imagedPrestack p hlift hfac σ).toBasedCategory where
  toFunctor := ImagedObject.along p (isStronglyCocartesian_of_factors p hfac) u
  w := ImagedObject.along_base p _ u

end Prestack

end SatakeTheory.MainEquivalence

end
