import Canon.Other.Proofs.Category.Biequivalence
import Mathlib.CategoryTheory.Bicategory.InducedBicategory
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Inverses of equivalences of bicategories

Conjugating by chosen adjoint equivalences `e c : p c ≌ c` gives a pseudofunctor from a bicategory
to the one induced along `p`, and a pseudofunctor that is an equivalence on each category of
1-morphisms can be inverted on the bicategory induced along its object map. Their composite shows
that equivalence of bicategories is symmetric.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace Canon

open CategoryTheory Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- The comparison of a conjugate of a composite with the composite of the conjugates. -/
def conjugateCompIso {p : C → C} (e : ∀ c, p c ≌ c) {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    (e a).hom ≫ (f ≫ g) ≫ (e c).inv ≅
      ((e a).hom ≫ f ≫ (e b).inv) ≫ (e b).hom ≫ g ≫ (e c).inv :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (e a).hom (whiskerLeftIso f
    (whiskerRightIso (e b).counit.symm (g ≫ (e c).inv))) ≪⊗≫ Iso.refl _

/-- Conjugation by chosen adjoint equivalences, as a pseudofunctor to an induced bicategory. -/
def conjugatePseudofunctor {p : C → C} (e : ∀ c, p c ≌ c) : C ⥤ᵖ InducedBicategory C p where
  obj c := c
  map {a b} f := InducedBicategory.mkHom ((e a).hom ≫ f ≫ (e b).inv)
  map₂ {a b} {f g} η := InducedBicategory.mkHom₂ ((e a).hom ◁ η ▷ (e b).inv)
  map₂_id f := by ext; simp; rfl
  map₂_comp η θ := by ext; simp; rfl
  mapId a := InducedBicategory.isoMk (whiskerLeftIso _ (λ_ _) ≪≫ (e a).unit.symm)
  mapComp f g := InducedBicategory.isoMk (conjugateCompIso e f g)
  map₂_whisker_left {a b c} f {g h} η := by
    ext
    change (e a).hom ◁ (f ◁ η) ▷ (e c).inv = (conjugateCompIso e f g).hom ≫
      _ ◁ ((e b).hom ◁ η ▷ (e c).inv) ≫ (conjugateCompIso e f h).inv
    simp only [conjugateCompIso, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv,
      whiskerRightIso_hom, whiskerRightIso_inv, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      Iso.symm_inv, Iso.refl_hom, Iso.refl_inv]
    symm
    calc
      _ = 𝟙 _ ⊗≫ (e a).hom ◁ f ◁ ((e b).counit.inv ▷ (g ≫ (e c).inv) ≫
            ((e b).inv ≫ (e b).hom) ◁ η ▷ (e c).inv) ⊗≫
            (e a).hom ◁ f ◁ (e b).counit.hom ▷ (h ≫ (e c).inv) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (e a).hom ◁ f ◁ (𝟙 b ◁ η ▷ (e c).inv ≫
            ((e b).counit.inv ≫ (e b).counit.hom) ▷ (h ≫ (e c).inv)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  map₂_whisker_right {a b c} {f g} η h := by
    ext
    change (e a).hom ◁ (η ▷ h) ▷ (e c).inv = (conjugateCompIso e f h).hom ≫
      ((e a).hom ◁ η ▷ (e b).inv) ▷ _ ≫ (conjugateCompIso e g h).inv
    simp only [conjugateCompIso, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv,
      whiskerRightIso_hom, whiskerRightIso_inv, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      Iso.symm_inv, Iso.refl_hom, Iso.refl_inv]
    symm
    calc
      _ = 𝟙 _ ⊗≫ (e a).hom ◁ (f ◁ (e b).counit.inv ▷ (h ≫ (e c).inv) ≫
            η ▷ (((e b).inv ≫ (e b).hom) ≫ h ≫ (e c).inv)) ⊗≫
            (e a).hom ◁ g ◁ (e b).counit.hom ▷ (h ≫ (e c).inv) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (e a).hom ◁ (η ▷ (𝟙 b ≫ h ≫ (e c).inv) ≫
            g ◁ ((e b).counit.inv ≫ (e b).counit.hom) ▷ (h ≫ (e c).inv)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  map₂_associator {a b c d} f g h := by
    ext
    change (e a).hom ◁ (α_ f g h).hom ▷ (e d).inv = (conjugateCompIso e (f ≫ g) h).hom ≫
      (conjugateCompIso e f g).hom ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ (conjugateCompIso e g h).inv ≫
      (conjugateCompIso e f (g ≫ h)).inv
    simp only [conjugateCompIso, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv,
      whiskerRightIso_hom, whiskerRightIso_inv, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      Iso.symm_inv, Iso.refl_hom, Iso.refl_inv]
    symm
    calc
      _ = 𝟙 _ ⊗≫ (e a).hom ◁ f ◁ (𝟙 b ◁ g ◁ (e c).counit.inv ▷ (h ≫ (e d).inv) ≫
            (e b).counit.inv ▷ (g ≫ ((e c).inv ≫ (e c).hom) ≫ h ≫ (e d).inv)) ⊗≫
            (e a).hom ◁ f ◁ (((e b).inv ≫ (e b).hom) ◁ g ◁ (e c).counit.hom ▷ (h ≫ (e d).inv) ≫
            (e b).counit.hom ▷ (g ≫ 𝟙 c ≫ h ≫ (e d).inv)) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (e a).hom ◁ f ◁ (e b).counit.inv ▷ (g ≫ 𝟙 c ≫ h ≫ (e d).inv) ⊗≫
            (e a).hom ◁ f ◁ ((e b).inv ≫ (e b).hom) ◁ g ◁
              ((e c).counit.inv ≫ (e c).counit.hom) ▷ (h ≫ (e d).inv) ⊗≫
            (e a).hom ◁ f ◁ (e b).counit.hom ▷ (g ≫ 𝟙 c ≫ h ≫ (e d).inv) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (e a).hom ◁ f ◁
            ((e b).counit.inv ≫ (e b).counit.hom) ▷ (g ≫ h ≫ (e d).inv) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  map₂_left_unitor {a b} f := by
    ext
    change (e a).hom ◁ (λ_ f).hom ▷ (e b).inv = (conjugateCompIso e (𝟙 a) f).hom ≫
      ((e a).hom ◁ (λ_ (e a).inv).hom ≫ (e a).unit.inv) ▷ _ ≫ (λ_ _).hom
    simp only [conjugateCompIso, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerRightIso_hom,
      Iso.trans_hom, Iso.symm_hom, Iso.refl_hom]
    symm
    calc
      _ = 𝟙 _ ⊗≫ ((e a).hom ◁ (e a).counit.inv ⊗≫ (e a).unit.inv ▷ (e a).hom) ▷
            (f ≫ (e b).inv) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by
        rw [show (e a).hom ◁ (e a).counit.inv ⊗≫ (e a).unit.inv ▷ (e a).hom =
          rightZigzag (e a).counit.inv (e a).unit.inv from rfl,
          ← leftZigzagIso_inv, (e a).left_triangle]
        simp only [Iso.trans_inv, Iso.symm_inv]
        bicategory
  map₂_right_unitor {a b} f := by
    ext
    change (e a).hom ◁ (ρ_ f).hom ▷ (e b).inv = (conjugateCompIso e f (𝟙 b)).hom ≫
      _ ◁ ((e b).hom ◁ (λ_ (e b).inv).hom ≫ (e b).unit.inv) ≫ (ρ_ _).hom
    simp only [conjugateCompIso, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerRightIso_hom,
      Iso.trans_hom, Iso.symm_hom, Iso.refl_hom]
    symm
    calc
      _ = 𝟙 _ ⊗≫ (e a).hom ◁ f ◁ ((e b).counit.inv ▷ (e b).inv ⊗≫
            (e b).inv ◁ (e b).unit.inv) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by
        rw [show (e b).counit.inv ▷ (e b).inv ⊗≫ (e b).inv ◁ (e b).unit.inv =
          leftZigzag (e b).counit.inv (e b).unit.inv from rfl,
          ← rightZigzagIso_inv, (e b).right_triangle]
        simp only [Iso.trans_inv, Iso.symm_inv]
        bicategory

section

variable {α : Type*} (F : B ⥤ᵖ C) (o : α → B)
  [hF : ∀ a b : B, (F.mapFunctor a b).IsEquivalence]

/-- A chosen 1-morphism over one between image objects. -/
noncomputable def liftMap {x y : InducedBicategory C (F.obj ∘ o)} (f : x ⟶ y) : o x ⟶ o y :=
  (F.mapFunctor (o x) (o y)).objPreimage f.hom

/-- The 2-isomorphism from the image of a chosen 1-morphism to the given one. -/
noncomputable def liftMapIso {x y : InducedBicategory C (F.obj ∘ o)} (f : x ⟶ y) :
    F.map (liftMap F o f) ≅ f.hom :=
  (F.mapFunctor (o x) (o y)).objObjPreimageIso f.hom

/-- The 2-morphism with a given image. -/
noncomputable def preimage₂ {a b : B} {f g : a ⟶ b} (η : F.map f ⟶ F.map g) : f ⟶ g :=
  (F.mapFunctor a b).preimage η

/-- The image of the preimage of a 2-morphism between images is that 2-morphism. -/
@[simp]
theorem map₂_preimage₂ {a b : B} {f g : a ⟶ b} (η : F.map f ⟶ F.map g) :
    F.map₂ (preimage₂ F η) = η :=
  (F.mapFunctor a b).map_preimage η

/-- The 2-isomorphism with a given image. -/
@[simps]
noncomputable def preimageIso₂ {a b : B} {f g : a ⟶ b} (η : F.map f ≅ F.map g) : f ≅ g where
  hom := preimage₂ F η.hom
  inv := preimage₂ F η.inv
  hom_inv_id := (F.mapFunctor a b).map_injective <| by
    change F.map₂ _ = F.map₂ _
    simp
  inv_hom_id := (F.mapFunctor a b).map_injective <| by
    change F.map₂ _ = F.map₂ _
    simp

/-- The chosen 2-morphism over one between the given 1-morphisms. -/
noncomputable def liftMap₂ {x y : InducedBicategory C (F.obj ∘ o)} {f g : x ⟶ y} (η : f ⟶ g) :
    liftMap F o f ⟶ liftMap F o g :=
  preimage₂ F ((liftMapIso F o f).hom ≫ η.hom ≫ (liftMapIso F o g).inv)

/-- The image of a chosen 2-morphism is the given one, conjugated. -/
theorem map₂_liftMap₂ {x y : InducedBicategory C (F.obj ∘ o)} {f g : x ⟶ y} (η : f ⟶ g) :
    F.map₂ (liftMap₂ F o η) = (liftMapIso F o f).hom ≫ η.hom ≫ (liftMapIso F o g).inv :=
  map₂_preimage₂ F _

/-- A pseudofunctor that is an equivalence on each category of 1-morphisms, inverted on the
bicategory induced along its object map. -/
noncomputable def liftPseudofunctor : InducedBicategory C (F.obj ∘ o) ⥤ᵖ B where
  obj x := o x
  map f := liftMap F o f
  map₂ η := liftMap₂ F o η
  map₂_id f := (F.mapFunctor _ _).map_injective <| by
    change F.map₂ _ = F.map₂ _
    rw [map₂_liftMap₂, PrelaxFunctor.map₂_id]
    change _ ≫ 𝟙 _ ≫ _ = _
    simp
  map₂_comp η θ := (F.mapFunctor _ _).map_injective <| by
    change F.map₂ _ = F.map₂ _
    rw [map₂_liftMap₂, PrelaxFunctor.map₂_comp, map₂_liftMap₂, map₂_liftMap₂]
    change _ ≫ (η.hom ≫ θ.hom) ≫ _ = _
    simp
  mapId x := preimageIso₂ F (liftMapIso F o (𝟙 x) ≪≫ (F.mapId (o x)).symm)
  mapComp f g := preimageIso₂ F (liftMapIso F o (f ≫ g) ≪≫
    whiskerRightIso (liftMapIso F o f).symm g.hom ≪≫
    whiskerLeftIso (F.map (liftMap F o f)) (liftMapIso F o g).symm ≪≫
    (F.mapComp (liftMap F o f) (liftMap F o g)).symm)
  map₂_whisker_left f g h η := (F.mapFunctor _ _).map_injective <| by
    change F.map₂ _ = F.map₂ _
    simp [map₂_liftMap₂, whisker_exchange_assoc]
  map₂_whisker_right η h := (F.mapFunctor _ _).map_injective <| by
    change F.map₂ _ = F.map₂ _
    simp [map₂_liftMap₂, whisker_exchange_assoc]
  map₂_associator f g h := (F.mapFunctor _ _).map_injective <| by
    change F.map₂ _ = F.map₂ _
    simp [map₂_liftMap₂, whisker_exchange_assoc]
    symm
    calc
      _ = 𝟙 _ ⊗≫ f.hom ◁ g.hom ◁ (liftMapIso F o h).inv ⊗≫
            ((liftMapIso F o f).inv ▷ (g.hom ≫ F.map (liftMap F o h)) ≫
              F.map (liftMap F o f) ◁ g.hom ◁ (liftMapIso F o h).hom) ⊗≫
            (liftMapIso F o f).hom ▷ (g.hom ≫ h.hom) ⊗≫ (liftMapIso F o (f ≫ g ≫ h)).inv := by
        bicategory
      _ = 𝟙 _ ⊗≫ f.hom ◁ g.hom ◁ ((liftMapIso F o h).inv ≫ (liftMapIso F o h).hom) ⊗≫
            ((liftMapIso F o f).inv ≫ (liftMapIso F o f).hom) ▷ (g.hom ≫ h.hom) ⊗≫
            (liftMapIso F o (f ≫ g ≫ h)).inv := by
        rw [← whisker_exchange]; bicategory
      _ = _ := by rw [Iso.inv_hom_id, Iso.inv_hom_id]; bicategory
  map₂_left_unitor f := (F.mapFunctor _ _).map_injective <| by
    change F.map₂ _ = F.map₂ _
    simp [map₂_liftMap₂, whisker_exchange_assoc]
    exact (leftUnitor_naturality _).symm
  map₂_right_unitor f := (F.mapFunctor _ _).map_injective <| by
    change F.map₂ _ = F.map₂ _
    simp [map₂_liftMap₂]

/-- The inversion on an induced bicategory is an equivalence on each category of 1-morphisms. -/
theorem isEquivalence_liftPseudofunctor (x y : InducedBicategory C (F.obj ∘ o)) :
    ((liftPseudofunctor F o).mapFunctor x y).IsEquivalence := by
  have : ((liftPseudofunctor F o).mapFunctor x y).Faithful := ⟨fun {f g η θ} h => by
    have h' : F.map₂ (liftMap₂ F o η) = F.map₂ (liftMap₂ F o θ) := congrArg F.map₂ h
    rw [map₂_liftMap₂, map₂_liftMap₂, cancel_epi, cancel_mono] at h'
    exact InducedBicategory.hom₂_ext h'⟩
  have : ((liftPseudofunctor F o).mapFunctor x y).Full := ⟨fun {f g} θ =>
    ⟨⟨(liftMapIso F o f).inv ≫ F.map₂ θ ≫ (liftMapIso F o g).hom⟩,
      (F.mapFunctor (o x) (o y)).map_injective <| by
        change F.map₂ (liftMap₂ F o _) = F.map₂ θ
        simp [map₂_liftMap₂]
        exact (Iso.comp_inv_eq _).2 rfl⟩⟩
  have : ((liftPseudofunctor F o).mapFunctor x y).EssSurj := ⟨fun f =>
    ⟨InducedBicategory.mkHom (F.map f), ⟨(preimageIso₂ F
      (liftMapIso F o (InducedBicategory.mkHom (F.map f))) : liftMap F o _ ≅ f)⟩⟩⟩
  exact { }

end

/-- Conjugation by adjoint equivalences is an equivalence on each category of 1-morphisms. -/
theorem isEquivalence_conjugatePseudofunctor {p : C → C} (e : ∀ c, p c ≌ c) (a b : C) :
    ((conjugatePseudofunctor e).mapFunctor a b).IsEquivalence := by
  have pre : ∀ {u v : C} (d : u ≌ v) (x : C), ((precomposing u v x).obj d.hom).IsEquivalence :=
    fun {u v} d x => (CategoryTheory.Equivalence.mk ((precomposing u v x).obj d.hom)
      ((precomposing v u x).obj d.inv)
      ((leftUnitorNatIso v x).symm ≪≫ (precomposing v v x).mapIso d.counit.symm ≪≫
        associatorNatIsoRight d.inv d.hom x)
      ((associatorNatIsoRight d.hom d.inv x).symm ≪≫ (precomposing u u x).mapIso d.unit.symm ≪≫
        leftUnitorNatIso u x)).isEquivalence_functor
  have post : ∀ {u v : C} (d : u ≌ v) (x : C), ((postcomposing x v u).obj d.inv).IsEquivalence :=
    fun {u v} d x => (CategoryTheory.Equivalence.mk ((postcomposing x v u).obj d.inv)
      ((postcomposing x u v).obj d.hom)
      ((rightUnitorNatIso x v).symm ≪≫ (postcomposing x v v).mapIso d.counit.symm ≪≫
        (associatorNatIsoLeft x d.inv d.hom).symm)
      (associatorNatIsoLeft x d.hom d.inv ≪≫ (postcomposing x u u).mapIso d.unit.symm ≪≫
        rightUnitorNatIso x u)).isEquivalence_functor
  let G := (postcomposing a b (p b)).obj (e b).inv ⋙ (precomposing (p a) a (p b)).obj (e a).hom
  have := pre (e a) (p b)
  have := post (e b) a
  have hG : G.IsEquivalence := inferInstanceAs
    ((postcomposing a b (p b)).obj (e b).inv ⋙
      (precomposing (p a) a (p b)).obj (e a).hom).IsEquivalence
  have : ((conjugatePseudofunctor e).mapFunctor a b).Faithful :=
    ⟨fun h => G.map_injective (congrArg InducedBicategory.Hom₂.hom h)⟩
  have : ((conjugatePseudofunctor e).mapFunctor a b).Full :=
    ⟨fun θ => ⟨G.preimage θ.hom, InducedBicategory.hom₂_ext (G.map_preimage θ.hom)⟩⟩
  have : ((conjugatePseudofunctor e).mapFunctor a b).EssSurj :=
    ⟨fun f => ⟨G.objPreimage f.hom, ⟨InducedBicategory.isoMk (G.objObjPreimageIso f.hom)⟩⟩⟩
  exact { }

/-- Equivalence of bicategories is symmetric. -/
theorem Biequivalent.symm (h : Biequivalent B C) : Biequivalent C B := by
  obtain ⟨F, hF⟩ := h
  choose o f g η ε using hF.essSurj
  let e : ∀ c, F.obj (o c) ≌ c := fun c =>
    Equivalence.mkOfAdjointifyCounit (η c).some (ε c).some
  have := hF.isEquivalence_mapFunctor
  refine ⟨(conjugatePseudofunctor e).comp (liftPseudofunctor F o), ⟨fun b => ?_, fun a c => ?_⟩⟩
  · let φ : F.map ((F.mapFunctor (o (F.obj b)) b).objPreimage (e (F.obj b)).hom) ≅
        (e (F.obj b)).hom := (F.mapFunctor _ b).objObjPreimageIso _
    let ψ : F.map ((F.mapFunctor b (o (F.obj b))).objPreimage (e (F.obj b)).inv) ≅
        (e (F.obj b)).inv := (F.mapFunctor b _).objObjPreimageIso _
    exact ⟨F.obj b, _, (F.mapFunctor b (o (F.obj b))).objPreimage (e (F.obj b)).inv,
      ⟨preimageIso₂ F (F.mapId _ ≪≫ (e (F.obj b)).unit ≪≫ whiskerRightIso φ.symm _ ≪≫
        whiskerLeftIso _ ψ.symm ≪≫ (F.mapComp _ _).symm)⟩,
      ⟨preimageIso₂ F (F.mapComp _ _ ≪≫ whiskerRightIso ψ _ ≪≫
        whiskerLeftIso _ φ ≪≫ (e (F.obj b)).counit ≪≫ (F.mapId _).symm)⟩⟩
  · have := isEquivalence_conjugatePseudofunctor e a c
    have : ((liftPseudofunctor F o).mapFunctor ((conjugatePseudofunctor e).obj a)
        ((conjugatePseudofunctor e).obj c)).IsEquivalence :=
      isEquivalence_liftPseudofunctor F o _ _
    exact Functor.isEquivalence_trans ((conjugatePseudofunctor e).mapFunctor a c)
      ((liftPseudofunctor F o).mapFunctor ((conjugatePseudofunctor e).obj a)
        ((conjugatePseudofunctor e).obj c))

end Canon
