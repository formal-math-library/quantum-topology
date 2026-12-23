import Canon.Lemmas.MainEquivalence.Families.ImagedObjects

/-!
# Functors on objects with chosen images

Two categories are cofibred in groupoids over the same product. A functor between them that lies
over the product carries objects with chosen images to such objects. It commutes on the nose with
the passage to an image.

## Main definitions and results

* `SatakeTheory.MainEquivalence.ImagedObject.map`: the objects with their images under a functor.
* `SatakeTheory.MainEquivalence.imagedMap`: the morphism of prestacks.
* `SatakeTheory.MainEquivalence.imagedAlong_imagedMap`: it commutes with images.
-/

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral

noncomputable section

namespace SatakeTheory.MainEquivalence

section General

variable {A B C C' : Type*} [Category* A] [Category* B] [Category* C] [Category* C']
  {p : C ⥤ B × A} {p' : C' ⥤ B × A} {F : C ⥤ C'}

/-- Functors over the base on the maps over given ones. -/
theorem isHomLift_imaged (hF : F ⋙ p' = p) {R S : B × A} {f : R ⟶ S} {a b : C} {φ : a ⟶ b}
    (h : p.IsHomLift f φ) : p'.IsHomLift f (F.map φ) := by
  subst hF
  exact IsHomLift.of_fac' _ _ _ (IsHomLift.domain_eq (F ⋙ p') f φ)
    (IsHomLift.codomain_eq (F ⋙ p') f φ) (IsHomLift.fac' (F ⋙ p') f φ)

namespace ImagedObject

variable (hF : F ⋙ p' = p) (ρ : B) {σ : B}

include hF in
theorem fiberInclusion_comp :
    (Functor.Fiber.fiberInclusion ⋙ F) ⋙ p' ⋙ CategoryTheory.Prod.fst _ _ =
      (Functor.const ((p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ)).obj ρ :=
  (congrArg (fun G => Functor.Fiber.fiberInclusion ⋙ G ⋙ CategoryTheory.Prod.fst _ _) hF).trans
    Functor.Fiber.fiberInclusion_comp_eq_const

/-- Objects with the same images and maps to them. -/
theorem mk_eq {s : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ} {i : Under ρ → C}
    {t t' : ∀ j, s.1 ⟶ i j} {h h'} (e : t = t') :
    (⟨s, i, t, h⟩ : ImagedObject p ρ) = ⟨s, i, t', h'⟩ := by
  subst e
  rfl

/-- Maps between equal objects. -/
theorem hom_heq {a b a' b' : ImagedObject p ρ} (ha : a = a') (hb : b = b') {f : a ⟶ b}
    {f' : a' ⟶ b'} (h : HEq f.hom.1 f'.hom.1) : HEq f f' := by
  subst ha hb
  exact heq_of_eq (InducedCategory.hom_ext (Subtype.ext (eq_of_heq h)))

/-- A functor over the base carries objects with their images. -/
def map : ImagedObject p ρ ⥤ ImagedObject p' ρ where
  obj E := ⟨(Functor.Fiber.inducedFunctor (fiberInclusion_comp hF ρ)).obj E.source,
    fun i => F.obj (E.image i), fun i => F.map (E.toImage i), fun i => by
      have h := isHomLift_imaged hF (E.isHomLift i)
      subst hF
      exact h⟩
  map f := InducedCategory.homMk
    ((Functor.Fiber.inducedFunctor (fiberInclusion_comp hF ρ)).map f.hom)
  map_id E := InducedCategory.hom_ext
    ((Functor.Fiber.inducedFunctor (fiberInclusion_comp hF ρ)).map_id E.source)
  map_comp f g := InducedCategory.hom_ext
    ((Functor.Fiber.inducedFunctor (fiberInclusion_comp hF ρ)).map_comp f.hom g.hom)

/-- It lies over the second factor. -/
theorem map_base : map hF ρ ⋙ base p' ρ = base p ρ :=
  (rfl : _ = forget p ρ ⋙ (F ⋙ p') ⋙ CategoryTheory.Prod.snd _ _).trans
    (congrArg (fun G => forget p ρ ⋙ G ⋙ CategoryTheory.Prod.snd _ _) hF)

variable (hp : ∀ {a b : C} (φ : a ⟶ b), p.IsStronglyCocartesian (p.map φ) φ)
  (hp' : ∀ {a b : C'} (φ : a ⟶ b), p'.IsStronglyCocartesian (p'.map φ) φ)

/-- The images go to the images. -/
theorem map_imageFunctor : imageFunctor p ρ hp ⋙ F =
    (𝟭 _).prod (map hF ρ) ⋙ imageFunctor p' ρ hp' := by
  let E : FamilyImages p' (base p ρ) (map hF ρ ⋙ forget p' ρ)
      ({ app i := i.hom } : (Functor.const _).obj ρ ⟶ Under.forget ρ) :=
    ⟨fun i E => ((map hF ρ).obj E).image i, fun i E => ((map hF ρ).obj E).toImage i,
      fun i E => isHomLift_imaged hF (E.isHomLift i)⟩
  have hc : (map hF ρ ⋙ forget p' ρ) ⋙ p' = Functor.prod' ((Functor.const _).obj ρ) (base p ρ) :=
    (congrArg (forget p ρ ⋙ ·) hF).trans (forget_comp p)
  refine (E.functor_eq hp' hc ?_ (fun _ => rfl) fun φ => ?_).trans
    (E.functor_eq hp' hc ?_ (fun _ => rfl) fun φ => ?_).symm
  · exact (congrArg (imageFunctor p ρ hp ⋙ ·) hF).trans (imageFunctor_comp p hp)
  · refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Eq.trans ?_
      (congrArg (_ ≫ ·) (Category.comp_id _)).symm)
    exact (F.map_comp _ _).symm.trans ((congrArg F.map ((images p ρ).hom_functor_map hp
      (forget_comp p) φ)).trans (F.map_comp _ _))
  · exact (congrArg ((𝟭 _).prod (map hF ρ) ⋙ ·) (imageFunctor_comp p' hp')).trans
      (congrArg ((Under.forget ρ).prod ·) (map_base hF ρ))
  · refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Eq.trans ?_
      (congrArg (_ ≫ ·) (Category.comp_id _)).symm)
    exact (images p' ρ).hom_functor_map hp' (forget_comp p') (((𝟭 _).prod (map hF ρ)).map φ)

/-- **The images go to the images** with their images. -/
theorem along_map (u : ρ ⟶ σ) : along p hp u ⋙ map hF σ = map hF ρ ⋙ along p' hp' u := by
  have h {x y} (φ : x ⟶ y) : F.map ((imageFunctor p ρ hp).map φ) =
      (imageFunctor p' ρ hp').map (((𝟭 _).prod (map hF ρ)).map φ) :=
    (Functor.congr_hom (map_imageFunctor hF ρ hp hp') φ).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  have ho (E : ImagedObject p ρ) : (along p hp u ⋙ map hF σ).obj E =
      (map hF ρ ⋙ along p' hp' u).obj E :=
    mk_eq σ (funext fun j => (h ((Under.homMk j.hom, 𝟙 E) :
      (Under.mk u, E) ⟶ ((Under.map u).obj j, E))).trans
        (congrArg (imageFunctor p' ρ hp').map (Prod.ext rfl ((map hF ρ).map_id E))))
  exact CategoryTheory.Functor.hext ho fun E E' f =>
    hom_heq σ (ho E) (ho E') (heq_of_eq (h ((𝟙 _, f) : (Under.mk u, E) ⟶ (Under.mk u, E'))))

end ImagedObject

end General

section Prestack

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{0} B] {C C' : Type (u + 1)}
  [Category.{u} C] [Category.{u} C'] {p : C ⥤ B × CommAlgCat.{u} k}
  {p' : C' ⥤ B × CommAlgCat.{u} k} {F : C ⥤ C'} (hF : F ⋙ p' = p)
  {hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
  {hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g}
  {hlift' : ∀ (a : C') {d : B × CommAlgCat.{u} k} (f : p'.obj a ⟶ d),
    ∃ (b : C') (φ : a ⟶ b), p'.IsHomLift f φ}
  {hfac' : ∀ {a b c : C'} (φ : a ⟶ b) (g : a ⟶ c) (w : p'.obj b ⟶ p'.obj c),
    p'.map φ ≫ w = p'.map g → ∃! χ : b ⟶ c, p'.map χ = w ∧ φ ≫ χ = g} (ρ : B) {σ : B}

/-- **Objects with their images under a functor over the base**, as a morphism of prestacks. -/
def imagedMap : (imagedPrestack p hlift hfac ρ).toBasedCategory ⥤ᵇ
    (imagedPrestack p' hlift' hfac' ρ).toBasedCategory where
  toFunctor := ImagedObject.map hF ρ
  w := ImagedObject.map_base hF ρ

/-- **It commutes with images**, on the nose. -/
theorem imagedAlong_imagedMap (u : ρ ⟶ σ) :
    (imagedAlong (hlift := hlift) (hfac := hfac) u).comp (imagedMap hF σ) =
      (imagedMap (hlift' := hlift') (hfac' := hfac') hF ρ).comp (imagedAlong u) := by
  have key : ∀ {F G : (imagedPrestack p hlift hfac ρ).toBasedCategory ⥤ᵇ
      (imagedPrestack p' hlift' hfac' σ).toBasedCategory}, F.toFunctor = G.toFunctor → F = G := by
    rintro ⟨_, _⟩ ⟨_, _⟩ rfl
    rfl
  exact key (ImagedObject.along_map hF ρ (isStronglyCocartesian_of_factors p hfac)
    (isStronglyCocartesian_of_factors p' hfac') u)

end Prestack

end SatakeTheory.MainEquivalence

end
