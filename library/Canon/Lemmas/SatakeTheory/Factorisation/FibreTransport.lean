import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Transport between the fibres of a functor cofibred in groupoids

When maps out of images lift and all morphisms are cocartesian, a map of the base carries one
fibre to the other, functorially up to isomorphism, and a family of maps out of one object gives
a functor to the product of the fibres.  This is fully faithful when morphisms of the fibre are
families of morphisms to the images.

## Main results

* `SatakeTheory.Factorisation.transport`, `transportCompIso`
* `SatakeTheory.Factorisation.faithful_toProduct`, `full_toProduct`, `mem_essImage_toProduct`
-/

noncomputable section

universe v v' u u' t

open CategoryTheory Functor

namespace SatakeTheory.Factorisation

variable {C : Type u} [Category.{v} C] {S : Type u'} [Category.{v'} S] {p : C ⥤ S}

/-- The map `w` of the base lifts at every object over its source. -/
abbrev HasLifts (p : C ⥤ S) : Prop :=
  ∀ (a : C) {t : S} (w : p.obj a ⟶ t), ∃ (b : C) (φ : a ⟶ b), p.IsHomLift w φ

/-- Every morphism is cocartesian. -/
abbrev HasFactors (p : C ⥤ S) : Prop :=
  ∀ {a b : C} (φ : a ⟶ b) ⦃c : C⦄ (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g

/-- Every lift is cocartesian. -/
theorem isCocartesian_of_hasFactors (hfac : HasFactors p) {s t : S} (w : s ⟶ t) {a b : C}
    (φ : a ⟶ b) [p.IsHomLift w φ] : p.IsCocartesian w φ where
  universal_property {b'} φ' _ := by
    have hb := IsHomLift.codomain_eq p w φ
    have hb' := IsHomLift.codomain_eq p w φ'
    obtain ⟨χ, ⟨hχ, hχ'⟩, huniq⟩ := hfac φ φ' (eqToHom (hb.trans hb'.symm))
      (by rw [IsHomLift.fac' p w φ, IsHomLift.fac' p w φ']; simp)
    refine ⟨χ, ⟨IsHomLift.of_commsq _ _ _ hb hb' (by simp [hχ]), hχ'⟩, fun χ' ⟨h, h'⟩ => ?_⟩
    refine huniq χ' ⟨?_, h'⟩
    have := h
    rw [IsHomLift.fac' p (𝟙 t) χ']
    simp

variable (hlift : HasLifts p) {s t r : S} (w : s ⟶ t)

include hlift in
/-- An object of the fibre has a lift of a map out of its image. -/
theorem exists_lift (A : Fiber p s) :
    ∃ (B : Fiber p t) (m : A.1 ⟶ B.1), p.IsHomLift w m := by
  obtain ⟨A, rfl⟩ := A
  obtain ⟨b, φ, hφ⟩ := hlift A w
  exact ⟨⟨b, IsHomLift.codomain_eq p w φ⟩, φ, hφ⟩

/-- The image of an object of the fibre along a map of the base. -/
def transportObj (A : Fiber p s) : Fiber p t :=
  (exists_lift hlift w A).choose

/-- The morphism to the image. -/
def transportMap (A : Fiber p s) : A.1 ⟶ (transportObj hlift w A).1 :=
  (exists_lift hlift w A).choose_spec.choose

theorem isHomLift_transportMap (A : Fiber p s) : p.IsHomLift w (transportMap hlift w A) :=
  (exists_lift hlift w A).choose_spec.choose_spec

variable (hfac : HasFactors p)

include hfac in
/-- Morphisms out of an image agree when they do after the morphism to it. -/
theorem hom_ext_transportMap {A : Fiber p s} {B : Fiber p t}
    {g g' : transportObj hlift w A ⟶ B}
    (h : transportMap hlift w A ≫ g.1 = transportMap hlift w A ≫ g'.1) : g = g' := by
  have := isHomLift_transportMap hlift w A
  have := isCocartesian_of_hasFactors hfac w (transportMap hlift w A)
  have := g.2
  have := g'.2
  exact Fiber.hom_ext (IsCocartesian.ext p w (transportMap hlift w A) g.1 g'.1 h)

/-- The morphism out of the image given by one over the map of the base. -/
def transportDesc {A : Fiber p s} {B : Fiber p t} (g : A.1 ⟶ B.1) (hg : p.IsHomLift w g) :
    transportObj hlift w A ⟶ B :=
  haveI := isHomLift_transportMap hlift w A
  haveI := isCocartesian_of_hasFactors hfac w (transportMap hlift w A)
  haveI := hg
  ⟨IsCocartesian.map p w (transportMap hlift w A) g, inferInstance⟩

@[reassoc]
theorem transportMap_desc {A : Fiber p s} {B : Fiber p t} (g : A.1 ⟶ B.1)
    (hg : p.IsHomLift w g) :
    transportMap hlift w A ≫ (transportDesc hlift w hfac g hg).1 = g :=
  haveI := isHomLift_transportMap hlift w A
  haveI := isCocartesian_of_hasFactors hfac w (transportMap hlift w A)
  haveI := hg
  IsCocartesian.fac p w (transportMap hlift w A) g

theorem isHomLift_comp_transportMap {A B : Fiber p s} (g : A ⟶ B) :
    p.IsHomLift w (g.1 ≫ transportMap hlift w B) :=
  haveI := g.2
  haveI := isHomLift_transportMap hlift w B
  inferInstance

/-- **Transport of fibres** along a map of the base. -/
def transport : Fiber p s ⥤ Fiber p t where
  obj := transportObj hlift w
  map {_ B} g := transportDesc hlift w hfac (g.1 ≫ transportMap hlift w B)
    (isHomLift_comp_transportMap hlift w g)
  map_id A := hom_ext_transportMap hlift w hfac <| by
    rw [transportMap_desc]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  map_comp {A B C} g g' := hom_ext_transportMap hlift w hfac <| by
    rw [transportMap_desc]
    show (g.1 ≫ g'.1) ≫ _ = _ ≫ (_ ≫ _)
    rw [transportMap_desc_assoc, Category.assoc, Category.assoc, transportMap_desc]

theorem transportMap_naturality {A B : Fiber p s} (g : A ⟶ B) :
    transportMap hlift w A ≫ ((transport hlift w hfac).map g).1 = g.1 ≫ transportMap hlift w B :=
  transportMap_desc hlift w hfac _ _

variable (w' : t ⟶ r)

/-- The morphism to the image of the image is over the composite. -/
theorem isHomLift_transportMap_comp (A : Fiber p s) :
    p.IsHomLift (w ≫ w')
      (transportMap hlift w A ≫ transportMap hlift w' (transportObj hlift w A)) :=
  haveI := isHomLift_transportMap hlift w A
  haveI := isHomLift_transportMap hlift w' (transportObj hlift w A)
  inferInstance

/-- The image along a composite is the image of the image. -/
def transportCompObjIso (A : Fiber p s) :
    transportObj hlift (w ≫ w') A ≅ transportObj hlift w' (transportObj hlift w A) :=
  haveI := isHomLift_transportMap hlift (w ≫ w') A
  haveI := isHomLift_transportMap_comp hlift w w' A
  haveI := isCocartesian_of_hasFactors hfac (w ≫ w') (transportMap hlift (w ≫ w') A)
  haveI : p.IsCocartesian (w ≫ w')
      (transportMap hlift w A ≫ transportMap hlift w' (transportObj hlift w A)) :=
    isCocartesian_of_hasFactors hfac (w ≫ w') _
  let e := IsCocartesian.codomainUniqueUpToIso p (w ≫ w') (transportMap hlift (w ≫ w') A)
    (transportMap hlift w A ≫ transportMap hlift w' (transportObj hlift w A))
  { hom := ⟨e.hom, IsCocartesian.map_isHomLift p (w ≫ w') (transportMap hlift (w ≫ w') A)
      (transportMap hlift w A ≫ transportMap hlift w' (transportObj hlift w A))⟩
    inv := ⟨e.inv, IsCocartesian.map_isHomLift p (w ≫ w')
      (transportMap hlift w A ≫ transportMap hlift w' (transportObj hlift w A))
      (transportMap hlift (w ≫ w') A)⟩
    hom_inv_id := Fiber.hom_ext e.hom_inv_id
    inv_hom_id := Fiber.hom_ext e.inv_hom_id }

@[reassoc]
theorem transportMap_compObjIso (A : Fiber p s) :
    transportMap hlift (w ≫ w') A ≫ (transportCompObjIso hlift w hfac w' A).hom.1 =
      transportMap hlift w A ≫ transportMap hlift w' (transportObj hlift w A) :=
  haveI := isHomLift_transportMap hlift (w ≫ w') A
  haveI := isHomLift_transportMap_comp hlift w w' A
  haveI := isCocartesian_of_hasFactors hfac (w ≫ w') (transportMap hlift (w ≫ w') A)
  IsCocartesian.fac p (w ≫ w') (transportMap hlift (w ≫ w') A) _

/-- **Transport along a composite is the composite of the transports.** -/
def transportCompIso :
    transport hlift (w ≫ w') hfac ≅ transport hlift w hfac ⋙ transport hlift w' hfac :=
  NatIso.ofComponents (transportCompObjIso hlift w hfac w') fun {A B} g =>
    hom_ext_transportMap hlift (w ≫ w') hfac <| by
      refine ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (transportCompObjIso hlift w hfac w' B).hom.1)
          (transportMap_naturality hlift (w ≫ w') hfac g))).trans ?_
      refine ((Category.assoc _ _ _).trans
        (congrArg (g.1 ≫ ·) (transportMap_compObjIso hlift w hfac w' B))).trans ?_
      refine Eq.trans ?_ (transportMap_compObjIso_assoc hlift w hfac w' A _).symm
      refine ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ transportMap hlift w' (transportObj hlift w B))
          (transportMap_naturality hlift w hfac g).symm)).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg (transportMap hlift w A ≫ ·)
        (transportMap_naturality hlift w' hfac ((transport hlift w hfac).map g)).symm)

variable {α : Type t} {tgt : α → S} (maps : ∀ a, s ⟶ tgt a)

/-- The functor from a fibre to the product of those at the ends of a family of maps. -/
abbrev toProduct : Fiber p s ⥤ ∀ a, Fiber p (tgt a) :=
  Functor.pi' fun a => transport hlift (maps a) hfac

/-- A morphism of the fibre is determined by its composites to the images. -/
theorem faithful_toProduct
    (hext : ∀ {A B : Fiber p s} (f f' : A ⟶ B),
      (∀ a, f.1 ≫ transportMap hlift (maps a) B = f'.1 ≫ transportMap hlift (maps a) B) →
        f = f') : (toProduct hlift hfac maps).Faithful where
  map_injective {A _} f f' h := hext f f' fun a =>
    (transportMap_naturality hlift (maps a) hfac f).symm.trans
      ((congrArg (fun x => transportMap hlift (maps a) A ≫ (x a).1) h).trans
        (transportMap_naturality hlift (maps a) hfac f'))

/-- Families of morphisms to the images come from morphisms of the fibre. -/
theorem full_toProduct
    (hex : ∀ {A B : Fiber p s} (g : ∀ a, A.1 ⟶ (transportObj hlift (maps a) B).1),
      (∀ a, p.IsHomLift (maps a) (g a)) →
        ∃ f : A ⟶ B, ∀ a, f.1 ≫ transportMap hlift (maps a) B = g a) :
    (toProduct hlift hfac maps).Full where
  map_surjective {A _} g := by
    obtain ⟨f, hf⟩ := hex (fun a => transportMap hlift (maps a) A ≫ (g a).1) fun a =>
      @IsHomLift.comp_lift_id_right _ _ _ _ p _ _ _ _ _ (maps a) _
        (isHomLift_transportMap hlift (maps a) A) _ (g a).2
    exact ⟨f, funext fun a => hom_ext_transportMap hlift (maps a) hfac
      ((transportMap_naturality hlift (maps a) hfac f).trans (hf a))⟩

/-- A family of objects with morphisms from one object over the maps is in the image. -/
theorem mem_essImage_toProduct {A : Fiber p s} {Y : ∀ a, Fiber p (tgt a)}
    (m : ∀ a, A.1 ⟶ (Y a).1) (hm : ∀ a, p.IsHomLift (maps a) (m a)) :
    (toProduct hlift hfac maps).essImage Y := by
  have hc := fun a =>
    haveI := isHomLift_transportMap hlift (maps a) A
    isCocartesian_of_hasFactors hfac (maps a) (transportMap hlift (maps a) A)
  have hc' : ∀ a, p.IsCocartesian (maps a) (m a) := fun a =>
    haveI := hm a
    isCocartesian_of_hasFactors hfac (maps a) _
  let e := fun a =>
    haveI := hc a
    haveI := hc' a
    IsCocartesian.codomainUniqueUpToIso p (maps a) (transportMap hlift (maps a) A) (m a)
  refine ⟨A, ⟨Pi.isoMk fun a => ?_⟩⟩
  haveI := hc a
  haveI := hc' a
  exact
    { hom := ⟨(e a).hom,
        IsCocartesian.map_isHomLift p (maps a) (transportMap hlift (maps a) A) (m a)⟩
      inv := ⟨(e a).inv,
        IsCocartesian.map_isHomLift p (maps a) (m a) (transportMap hlift (maps a) A)⟩
      hom_inv_id := Fiber.hom_ext (e a).hom_inv_id
      inv_hom_id := Fiber.hom_ext (e a).inv_hom_id }

end SatakeTheory.Factorisation
