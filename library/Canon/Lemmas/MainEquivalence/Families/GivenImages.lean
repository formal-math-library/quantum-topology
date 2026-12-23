import Canon.Lemmas.MainEquivalence.Families.ImagedObjects

/-!
# Objects with given images

Let a category be cofibred in groupoids over a product, and let a functor give objects over some of
the objects under `ρ`, for all points of a prestack.  Then the object over `ρ` itself has these
images: there is a map from the prestack to the objects over `ρ` with chosen images whose images are
the given ones.

## Main results

* `SatakeTheory.MainEquivalence.exists_imagedLift`
-/

universe u

open CategoryTheory Limits DerivedGeometry LanglandsSpectral

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {B I : Type (u + 1)} [Category.{0} B] [Category.{0} I]
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ B × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g) {ρ : B}
  {P : ClassicalPrestack k} {J : I ⥤ Under ρ} (hJ : Function.Injective J.obj) {i₀ : I}
  (h₀ : IsInitial i₀) (hi₀ : J.obj i₀ = Under.mk (𝟙 ρ)) {K : I × P.obj ⥤ C}
  (hK : K ⋙ p = (J ⋙ Under.forget ρ).prod P.p)

/-- The map to an object under `ρ` from the first one. -/
theorem isHomLift_mkHom_hom {i j : Under ρ} (hi : i = Under.mk (𝟙 ρ)) (m : i ⟶ j)
    {R S : CommAlgCat.{u} k} {g : S ⟶ S} (hS : S = R) (hg : g = 𝟙 S) {a b : C} {φ : a ⟶ b}
    (h : p.IsHomLift (Prod.mkHom m.right g) φ) : p.IsHomLift (Prod.mkHom j.hom (𝟙 R)) φ := by
  subst hi hS hg
  have e : m.right = j.hom := (Category.id_comp _).symm.trans (Under.w m)
  exact e ▸ h

include hJ h₀ hi₀ hK in
/-- **Given images** are the images of objects with chosen images. -/
theorem exists_imagedLift : ∃ t : P.toBasedCategory ⥤ᵇ
      (imagedPrestack p hlift hfac ρ).toBasedCategory, J.prod t.toFunctor ⋙
    ImagedObject.imageFunctor p ρ (isStronglyCocartesian_of_factors p hfac) = K := by
  have hp {a b : C} (φ : a ⟶ b) := isStronglyCocartesian_of_factors p hfac φ
  have hobj (i s) : p.obj (K.obj (i, s)) = ((J.obj i).right, P.p.obj s) :=
    Functor.congr_obj hK (i, s)
  have hG : (CategoryTheory.Prod.sectR i₀ P.obj ⋙ K) ⋙ p ⋙ CategoryTheory.Prod.fst _ _ =
      (Functor.const _).obj ρ :=
    (congrArg (CategoryTheory.Prod.sectR i₀ _ ⋙ · ⋙ CategoryTheory.Prod.fst _ _) hK).trans
      (Eq.trans (b := (Functor.const _).obj (J.obj i₀).right) (CategoryTheory.Functor.hext
        (fun _ => rfl) fun _ _ _ => heq_of_eq ((J ⋙ Under.forget ρ).map_id i₀))
          (congrArg (Functor.const P.obj).obj (congrArg Comma.right hi₀)))
  let G := Functor.Fiber.inducedFunctor hG
  have key (s : P.obj) (i : Under ρ) : ∃ x : Σ b, K.obj (i₀, s) ⟶ b,
      p.IsHomLift (Prod.mkHom i.hom (𝟙 (p.obj (K.obj (i₀, s))).2)) x.2 ∧
        ∀ j, J.obj j = i → x = ⟨K.obj (j, s), K.map (Prod.mkHom (h₀.to j) (𝟙 s))⟩ := by
    by_cases h : ∃ j, J.obj j = i
    · obtain ⟨j, rfl⟩ := h
      refine ⟨⟨K.obj (j, s), K.map (Prod.mkHom (h₀.to j) (𝟙 s))⟩, ?_, fun j' hj => by rw [hJ hj]⟩
      exact isHomLift_mkHom_hom hi₀ (J.map (h₀.to j)) (congrArg Prod.snd (hobj i₀ s)).symm
        (P.p.map_id s) (isHomLift_of_comp_eq hK (Prod.mkHom (h₀.to j) (𝟙 s)))
    · obtain ⟨E, hE⟩ := exists_imagedObject p hlift (G.obj s)
      have e : ∀ a : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ, E.source = a →
          ∃ x : Σ b, a.1 ⟶ b, p.IsHomLift (Prod.mkHom i.hom (𝟙 (p.obj a.1).2)) x.2 := by
        rintro _ rfl
        exact ⟨⟨E.image i, E.toImage i⟩, E.isHomLift i⟩
      obtain ⟨x, hx⟩ := e _ hE
      exact ⟨x, hx, fun j hj => (h ⟨j, hj⟩).elim⟩
  choose x hx hx' using key
  let t : P.toBasedCategory ⥤ᵇ (imagedPrestack p hlift hfac ρ).toBasedCategory :=
    { obj := fun s => (⟨G.obj s, fun i => (x s i).1, fun i => (x s i).2, hx s⟩ : ImagedObject p ρ)
      map := fun f => InducedCategory.homMk (G.map f)
      map_id := fun s => InducedCategory.hom_ext (G.map_id s)
      map_comp := fun f g => InducedCategory.hom_ext (G.map_comp f g)
      w := congrArg (CategoryTheory.Prod.sectR i₀ _ ⋙ · ⋙ CategoryTheory.Prod.snd _ _) hK }
  let τ : (Functor.const I).obj ρ ⟶ J ⋙ Under.forget ρ :=
    { app := fun j => (J.obj j).hom
      naturality := fun _ _ m => (Category.id_comp _).trans (Under.w (J.map m)).symm }
  let E : FamilyImages p (t.toFunctor ⋙ ImagedObject.base p ρ)
      (t.toFunctor ⋙ ImagedObject.forget p ρ) τ :=
    ⟨fun j s => (t.obj s).image (J.obj j), fun j s => (t.obj s).toImage (J.obj j),
      fun j s => (t.obj s).isHomLift (J.obj j)⟩
  have hc := congrArg (t.toFunctor ⋙ ·) (ImagedObject.forget_comp p (ρ := ρ))
  have hx₂ (j s) {b} (m : K.obj (j, s) ⟶ b) : (x s (J.obj j)).2 ≫
      eqToHom (congrArg Sigma.fst (hx' s _ j rfl)) ≫ m =
        K.map (Prod.mkHom (h₀.to j) (𝟙 s)) ≫ m := by
    have e : ∀ {y z : Σ b, K.obj (i₀, s) ⟶ b} (h : y = z) (m : z.1 ⟶ b),
        y.2 ≫ eqToHom (congrArg Sigma.fst h) ≫ m = z.2 ≫ m := by
      rintro y _ rfl m
      exact congrArg (y.2 ≫ ·) (Category.id_comp m)
    exact e (hx' s _ j rfl) m
  refine ⟨t, (E.functor_eq hp hc ?_ (fun _ => rfl) fun φ => ?_).trans
    (E.functor_eq hp hc ?_ (fun z => (congrArg Sigma.fst (hx' z.2 _ z.1 rfl)).symm) fun {z z'} φ =>
      ?_).symm⟩
  · exact congrArg (J.prod t.toFunctor ⋙ ·) (ImagedObject.imageFunctor_comp p hp)
  · refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Eq.trans ?_
      (congrArg (_ ≫ ·) (Category.comp_id _)).symm)
    exact (ImagedObject.images p ρ).hom_functor_map hp (ImagedObject.forget_comp p)
      ((J.prod t.toFunctor).map φ)
  · exact hK.trans (congrArg ((J ⋙ Under.forget ρ).prod ·) t.w.symm)
  · refine (hx₂ z.1 z.2 (K.map φ)).trans ?_
    have h := hx₂ z'.1 z'.2 (𝟙 _)
    rw [Category.comp_id, Category.comp_id] at h
    refine Eq.trans ?_ (congrArg (K.map (Prod.mkHom (𝟙 i₀) φ.2) ≫ ·) h.symm)
    refine (K.map_comp _ _).symm.trans (Eq.trans (congrArg K.map (Prod.ext (h₀.hom_ext _ _) ?_))
      (K.map_comp _ _))
    exact (Category.id_comp _).trans (Category.comp_id _).symm

end SatakeTheory.MainEquivalence

end
