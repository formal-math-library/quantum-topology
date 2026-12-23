import Canon.Lemmas.CategoryTheory.FiberedCategory.BaseChange
import Canon.Lemmas.MainEquivalence.Families.ImagedObjects

/-!
# Functors with values in the objects with images

A functor with parameters and values in a category over a product gives, for every object of the
first factor, objects with images.  If a category is cofibred in groupoids over a product, then so
is its base change along a functor to the first factor.  So any family of chains over the operations
of a functor comes, on the nose, from the chains with images over these operations.

## Main definitions and results

* `SatakeTheory.MainEquivalence.ImagedObject.ofFunctor`: the values with their images.
* `SatakeTheory.MainEquivalence.ImagedObject.ofFunctor_imageFunctor`: their images are the values.
* `SatakeTheory.MainEquivalence.pulledBase`: objects over the values of a functor.
* `SatakeTheory.MainEquivalence.familyPrestack`: the chains with images over the operations of a
  functor, as a prestack.
* `SatakeTheory.MainEquivalence.toFamily`: chains with parameters, as a map to this prestack;
  `SatakeTheory.MainEquivalence.toFamily_familyChains` gives them back.
-/

universe u

open CategoryTheory Limits DerivedGeometry LanglandsSpectral
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Values

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  {p : C ⥤ B × A} {q : D ⥤ A} {Φ : B × D ⥤ C} (hΦ : Φ ⋙ p = (𝟭 B).prod q)

namespace ImagedObject

/-- The values of a functor over an object of the base. -/
def valuesAt (ρ : B) : D ⥤ (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ :=
  Functor.Fiber.inducedFunctor (F := CategoryTheory.Prod.sectR ρ _ ⋙ Φ)
    (congrArg (CategoryTheory.Prod.sectR ρ _ ⋙ · ⋙ CategoryTheory.Prod.fst _ _) hΦ)

/-- **The values of a functor**, with their images. -/
def ofFunctor (ρ : B) : D ⥤ ImagedObject p ρ where
  obj x := ⟨(valuesAt hΦ ρ).obj x, fun i => Φ.obj (i.right, x), fun i =>
    Φ.map ((i.hom, 𝟙 x) : (ρ, x) ⟶ (i.right, x)), fun i => by
      have h := isHomLift_of_comp_eq hΦ ((i.hom, 𝟙 x) : (ρ, x) ⟶ (i.right, x))
      have e := Functor.congr_obj hΦ (ρ, x)
      have key : ∀ {y y' : A} {g : y' ⟶ y'} {a b : C} {φ : a ⟶ b}, y = y' → g = 𝟙 y' →
          p.IsHomLift (Prod.mkHom i.hom g) φ → p.IsHomLift (Prod.mkHom i.hom (𝟙 y)) φ := by
        rintro _ _ _ _ _ _ rfl rfl h
        exact h
      exact key (congrArg Prod.snd e) (q.map_id x) h⟩
  map f := InducedCategory.homMk ((valuesAt hΦ ρ).map f)
  map_id x := InducedCategory.hom_ext ((valuesAt hΦ ρ).map_id x)
  map_comp f g := InducedCategory.hom_ext ((valuesAt hΦ ρ).map_comp f g)

/-- They lie over the second factor. -/
theorem ofFunctor_base (ρ : B) : ofFunctor hΦ ρ ⋙ base p ρ = q :=
  congrArg (CategoryTheory.Prod.sectR ρ _ ⋙ · ⋙ CategoryTheory.Prod.snd _ _) hΦ

/-- **The images of the values are values.** -/
theorem ofFunctor_imageFunctor (hp : ∀ {a b : C} (φ : a ⟶ b), p.IsStronglyCocartesian (p.map φ) φ)
    (ρ : B) : (𝟭 (Under ρ)).prod (ofFunctor hΦ ρ) ⋙ imageFunctor p ρ hp =
      (Under.forget ρ).prod (𝟭 D) ⋙ Φ := by
  let E : FamilyImages p (ofFunctor hΦ ρ ⋙ base p ρ) (ofFunctor hΦ ρ ⋙ forget p ρ)
      ({ app i := i.hom } : (Functor.const _).obj ρ ⟶ Under.forget ρ) :=
    ⟨fun j E => ((ofFunctor hΦ ρ).obj E).image j, fun j E => ((ofFunctor hΦ ρ).obj E).toImage j,
      fun j E => ((ofFunctor hΦ ρ).obj E).isHomLift j⟩
  have hc := congrArg (ofFunctor hΦ ρ ⋙ ·) (forget_comp p (ρ := ρ))
  refine (E.functor_eq hp hc ?_ (fun _ => rfl) fun φ => ?_).trans
    (E.functor_eq hp hc ?_ (fun _ => rfl) fun φ => ?_).symm
  · exact congrArg ((𝟭 (Under ρ)).prod (ofFunctor hΦ ρ) ⋙ ·) (imageFunctor_comp p hp)
  · refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Eq.trans ?_
      (congrArg (_ ≫ ·) (Category.comp_id _)).symm)
    exact (images p ρ).hom_functor_map hp (forget_comp p) (((𝟭 _).prod (ofFunctor hΦ ρ)).map φ)
  · exact (congrArg ((Under.forget ρ).prod (𝟭 D) ⋙ ·) hΦ).trans
      (congrArg ((Under.forget ρ).prod ·) (ofFunctor_base hΦ ρ).symm)
  · refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Eq.trans ?_
      (congrArg (_ ≫ ·) (Category.comp_id _)).symm)
    refine (Φ.map_comp _ _).symm.trans (Eq.trans ?_ (Φ.map_comp _ _))
    refine congrArg Φ.map (Prod.ext ?_ ?_)
    · exact (Under.w φ.1).trans (Category.id_comp _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm

end ImagedObject

end Values

section Base

variable {A B B' C : Type*} [Category* A] [Category* B] [Category* B'] [Category* C] (Γ : B' ⥤ B)
  (p : C ⥤ B × A)

/-- Objects over the values of a functor. -/
abbrev pulledBase : BaseChange (Γ.prod (𝟭 A)) p ⥤ B' × A :=
  BaseChange.toBase _ _

variable {Γ p} in
theorem map_pulledTotal {a b : BaseChange (Γ.prod (𝟭 A)) p} (φ : a ⟶ b) :
    p.map φ.total = eqToHom a.obj_total ≫ (Γ.prod (𝟭 A)).map φ.base ≫ eqToHom b.obj_total.symm :=
  @IsHomLift.fac' _ _ _ _ p _ _ _ _ _ φ.total φ.isHomLift

/-- They lie over these values. -/
theorem pulledTotal_comp :
    BaseChange.toTotal (Γ.prod (𝟭 A)) p ⋙ p = pulledBase Γ p ⋙ Γ.prod (𝟭 A) :=
  CategoryTheory.Functor.ext (fun a => a.obj_total) fun _ _ φ => map_pulledTotal φ

variable {p}

/-- Maps of the base lift. -/
theorem exists_isHomLift_pulledBase (hlift : ∀ (a : C) {d : B × A} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ) (a : BaseChange (Γ.prod (𝟭 A)) p) {d : B' × A}
    (f : (pulledBase Γ p).obj a ⟶ d) : ∃ (b : _) (φ : a ⟶ b), (pulledBase Γ p).IsHomLift f φ := by
  obtain ⟨b, φ, h⟩ := hlift a.total (eqToHom a.obj_total ≫ (Γ.prod (𝟭 A)).map f)
  have h' := (IsHomLift.lift_eqToHom_comp_iff _ _ _ _).1 h
  let m : a ⟶ ⟨d, b, IsHomLift.codomain_eq p (eqToHom a.obj_total ≫ (Γ.prod (𝟭 A)).map f) φ⟩ :=
    ⟨f, φ, h'⟩
  exact ⟨_, m, IsHomLift.map (pulledBase Γ p) m⟩

/-- Factorisations lift. -/
theorem existsUnique_pulledBase (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c)
    (w : p.obj b ⟶ p.obj c), p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
    {a b c : BaseChange (Γ.prod (𝟭 A)) p} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (pulledBase Γ p).obj b ⟶ (pulledBase Γ p).obj c)
    (h : (pulledBase Γ p).map φ ≫ w = (pulledBase Γ p).map g) :
    ∃! χ : b ⟶ c, (pulledBase Γ p).map χ = w ∧ φ ≫ χ = g := by
  have hw : p.map φ.total ≫ eqToHom b.obj_total ≫ (Γ.prod (𝟭 A)).map w ≫
      eqToHom c.obj_total.symm = p.map g.total := by
    rw [map_pulledTotal, map_pulledTotal]
    have e := congrArg (Γ.prod (𝟭 A)).map h
    rw [CategoryTheory.Functor.map_comp] at e
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact congrArg (eqToHom _ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e))
  obtain ⟨χ, ⟨hχ, hc⟩, hu⟩ := hfac φ.total g.total _ hw
  refine ⟨⟨w, χ, IsHomLift.of_fac' _ _ _ b.obj_total c.obj_total hχ⟩,
    ⟨rfl, BaseChange.Hom.ext h hc⟩, fun χ' hχ' => BaseChange.Hom.ext hχ'.1 (hu _ ⟨?_, ?_⟩)⟩
  · obtain ⟨rfl, -⟩ := hχ'
    exact map_pulledTotal χ'
  · exact congrArg BaseChange.Hom.total hχ'.2

end Base

section Prestack

variable {k : Type u} [CommRing k] {B I : Type (u + 1)} [Category.{0} B] [Category.{0} I]
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ B × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  (Γ : I ⥤ B) {ρ : I} (hρ : IsInitial ρ)

variable (ρ) in
/-- **The objects over an initial value** of a functor, with images over all values. -/
abbrev familyPrestack : ClassicalPrestack k :=
  imagedPrestack (pulledBase Γ p) (exists_isHomLift_pulledBase Γ hlift)
    (existsUnique_pulledBase Γ hfac) ρ

/-- Every object is under an initial one. -/
def toUnderInitial : I ⥤ Under ρ where
  obj i := Under.mk (hρ.to i)
  map f := Under.homMk f (hρ.hom_ext _ _)

/-- **The images.** -/
def familyChains : I × (familyPrestack hlift hfac Γ ρ).obj ⥤ C :=
  (toUnderInitial hρ).prod (𝟭 _) ⋙ ImagedObject.imageFunctor (pulledBase Γ p) ρ
    (isStronglyCocartesian_of_factors _ (existsUnique_pulledBase Γ hfac)) ⋙ BaseChange.toTotal _ _

/-- They lie over the values. -/
theorem familyChains_comp :
    familyChains hlift hfac Γ hρ ⋙ p = Γ.prod (familyPrestack hlift hfac Γ ρ).p := by
  let G := ImagedObject.imageFunctor (pulledBase Γ p) ρ
    (isStronglyCocartesian_of_factors _ (existsUnique_pulledBase Γ hfac))
  have h : G ⋙ pulledBase Γ p = (Under.forget ρ).prod _ := ImagedObject.imageFunctor_comp _ _
  refine (congrArg (fun F => (toUnderInitial hρ).prod (𝟭 _) ⋙ G ⋙ F)
    (pulledTotal_comp Γ p)).trans ?_
  exact congrArg (fun F => (toUnderInitial hρ).prod (𝟭 _) ⋙ F ⋙ Γ.prod (𝟭 _)) h

variable {P : ClassicalPrestack k} {Φ : I × P.obj ⥤ C} (hΦ : Φ ⋙ p = Γ.prod P.p)

/-- The values of a functor over the base, as objects of the base change. -/
def pulledValues : I × P.obj ⥤ BaseChange (Γ.prod (𝟭 _)) p :=
  BaseChange.lift _ _ ((𝟭 I).prod P.p) Φ fun f => isHomLift_of_comp_eq hΦ f

/-- **A family of objects over the values of a functor** comes from the universal one. -/
def toFamily (ρ : I) : P.toBasedCategory ⥤ᵇ (familyPrestack hlift hfac Γ ρ).toBasedCategory where
  toFunctor := ImagedObject.ofFunctor (Φ := pulledValues Γ hΦ) rfl ρ
  w := ImagedObject.ofFunctor_base _ ρ

theorem toFamily_familyChains :
    (𝟭 I).prod (toFamily hlift hfac Γ hΦ ρ).toFunctor ⋙ familyChains hlift hfac Γ hρ = Φ := by
  have h := ImagedObject.ofFunctor_imageFunctor (Φ := pulledValues Γ hΦ) (p := pulledBase Γ p) rfl
    (isStronglyCocartesian_of_factors _ (existsUnique_pulledBase Γ hfac)) ρ
  exact congrArg (fun F => (toUnderInitial hρ).prod (𝟭 _) ⋙ F ⋙ BaseChange.toTotal _ _) h

end Prestack

end SatakeTheory.MainEquivalence

end
