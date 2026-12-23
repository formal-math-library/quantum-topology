/-
The tensor homomorphism of a choice of products of module categories.
-/
import Canon.Lemmas.TensorCat.Suspension.Products
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Bicategory.Product

/-!
# The product of module categories as a homomorphism of bicategories

The comparisons of `⊠` with identities and composites are fixed by the objects `x ⊠ y`, and the
laws of a homomorphism hold because both sides are carried there.

## Main definitions

* `TensorCat.Suspension.Products.tensorId`, `TensorCat.Suspension.Products.tensorComp`: the
  comparisons.
* `TensorCat.Suspension.Products.tensor`: the homomorphism.
-/

universe w v u v₁ u₁

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

noncomputable section

namespace TensorCat.Suspension

open SemisimpleModuleCat

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]

namespace Multi

open MonoidalCategory MonoidalRightAction Functor.OplaxRightLinear

open scoped MonoidalRightAction

variable {X X' X'' Y Y' Y'' T : SemisimpleModuleCat.{v, u} k A}

/-- Pulling back along identities does nothing. -/
def reindexOfHomId (q : Pairing X Y T) :
    q.reindex ((ShapeMap.ofHom (𝟙 X)).prodMap (ShapeMap.ofHom (𝟙 Y))) ≅ q :=
  isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm) fun s i c => by
    rcases s with s | t <;>
    · change 𝟙 _ ≫ (q.lin _ i c).hom = (q.functor.map (𝟙 _) ≫ (q.lin _ i c).hom) ≫ 𝟙 _ ⊵ᵣ c
      simp

/-- Pulling back along composites is pulling back twice. -/
def reindexOfHomComp (q : Pairing X'' Y'' T) (F : X ⟶ X') (F' : X' ⟶ X'') (G : Y ⟶ Y')
    (G' : Y' ⟶ Y'') :
    q.reindex ((ShapeMap.ofHom (F ≫ F')).prodMap (ShapeMap.ofHom (G ≫ G'))) ≅
      (q.reindex ((ShapeMap.ofHom F').prodMap (ShapeMap.ofHom G'))).reindex
        ((ShapeMap.ofHom F).prodMap (ShapeMap.ofHom G)) :=
  isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm) fun s i c => by
    refine (Category.id_comp _).trans (Eq.trans ?_
      ((congrArg (_ ≫ ·) (id_actionHomLeft _ _)).trans (Category.comp_id _)).symm)
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (q.functor.map_comp _ _).symm)).trans ?_
    rcases s with s | t
    · exact congrArg (· ≫ _) (congrArg q.functor.map (Prod.ext rfl
        ((congrArg (· ≫ _) (G'.functor.map_id _)).trans (Category.id_comp _))))
    · exact congrArg (· ≫ _) (congrArg q.functor.map (Prod.ext
        ((congrArg (· ≫ _) (F'.functor.map_id _)).trans (Category.id_comp _)) rfl))

end Multi

variable [BraidedCategory A]

namespace Products

variable (P : Products.{w, v, u} k A) {X X' X'' Y Y' Y'' : SemisimpleModuleCat.{v, u} k A}

variable (X Y) in
/-- The comparison `𝟙 ⊠ 𝟙 ≅ 𝟙`. -/
def tensorId : P.tensorHom (𝟙 X) (𝟙 Y) ≅ 𝟙 (P.obj X Y) :=
  (P.isUniversal X Y).dense.liftIso
    (P.tensorHomIso (𝟙 X) (𝟙 Y) ≪≫ Multi.reindexOfHomId _ ≪≫ (Multi.pushId _).symm)

/-- The comparison `(F ≫ F') ⊠ (G ≫ G') ≅ (F ⊠ G) ≫ (F' ⊠ G')`. -/
def tensorComp (F : X ⟶ X') (F' : X' ⟶ X'') (G : Y ⟶ Y') (G' : Y' ⟶ Y'') :
    P.tensorHom (F ≫ F') (G ≫ G') ≅ P.tensorHom F G ≫ P.tensorHom F' G' :=
  (P.isUniversal X Y).dense.liftIso
    (P.tensorHomIso _ _ ≪≫ Multi.reindexOfHomComp _ F F' G G' ≪≫
      Multi.reindexIso _ (P.tensorHomIso F' G').symm ≪≫ (Multi.pushReindex _ _ _).symm ≪≫
        (Multi.push (P.tensorHom F' G')).mapIso (P.tensorHomIso F G).symm ≪≫
          (Multi.pushComp _ _ _).symm)

theorem tensorId_app (x : X.carrier) (y : Y.carrier) :
    (P.tensorId X Y).hom.1.app (P.pure x y) = (P.boxMap (𝟙 X) (𝟙 Y) x y).hom := by
  refine ((P.isUniversal X Y).dense.lift_app _ (x, y)).trans ?_
  change (P.boxMap (𝟙 X) (𝟙 Y) x y).hom ≫ 𝟙 _ ≫ 𝟙 _ = _
  exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Category.comp_id _)

@[reassoc]
theorem tensorComp_app (F : X ⟶ X') (F' : X' ⟶ X'') (G : Y ⟶ Y') (G' : Y' ⟶ Y'') (x : X.carrier)
    (y : Y.carrier) :
    (P.tensorComp F F' G G').hom.1.app (P.pure x y) ≫
        (P.tensorHom F' G').functor.map (P.boxMap F G x y).hom ≫
          (P.boxMap F' G' (F.functor.obj x) (G.functor.obj y)).hom =
      (P.boxMap (F ≫ F') (G ≫ G') x y).hom := by
  have h : (P.tensorComp F F' G G').hom.1.app (P.pure x y) =
      (P.boxMap (F ≫ F') (G ≫ G') x y).hom ≫
        (P.boxMap F' G' (F.functor.obj x) (G.functor.obj y)).inv ≫
          (P.tensorHom F' G').functor.map (P.boxMap F G x y).inv := by
    refine ((P.isUniversal X Y).dense.lift_app _ (x, y)).trans ?_
    change (P.boxMap (F ≫ F') (G ≫ G') x y).hom ≫ 𝟙 _ ≫
      (P.boxMap F' G' (F.functor.obj x) (G.functor.obj y)).inv ≫ 𝟙 _ ≫
        (P.tensorHom F' G').functor.map (P.boxMap F G x y).inv ≫ 𝟙 _ = _
    refine congrArg (_ ≫ ·) ((Category.id_comp _).trans (congrArg (_ ≫ ·) ?_))
    exact (Category.id_comp _).trans (Category.comp_id _)
  rw [h]
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id]

/-- The comparison with identities is carried. -/
theorem carried_tensorId (x : X.carrier) (y : Y.carrier) :
    Carried (P.pure x y) (P.tensorId X Y).hom := by
  change (P.tensorId X Y).hom.1.app (P.pure x y) ≫ 𝟙 _ =
    (P.boxMap (𝟙 X) (𝟙 Y) x y).hom ≫ P.pureHom (𝟙 x) (𝟙 y)
  exact (congrArg (· ≫ _) (P.tensorId_app x y)).trans
    (congrArg (_ ≫ ·) (P.pureHom_id x y).symm)

/-- The comparison with composites is carried. -/
theorem carried_tensorComp (F : X ⟶ X') (F' : X' ⟶ X'') (G : Y ⟶ Y') (G' : Y' ⟶ Y'')
    (x : X.carrier) (y : Y.carrier) {x' : X'.carrier} {x'' : X''.carrier} {y' : Y'.carrier}
    {y'' : Y''.carrier} [f : Maps F x x'] [f' : Maps F' x' x''] [g : Maps G y y']
    [g' : Maps G' y' y''] : Carried (P.pure x y) (P.tensorComp F F' G G').hom := by
  change (P.tensorComp F F' G G').hom.1.app (P.pure x y) ≫
      (P.tensorHom F' G').functor.map ((P.boxMap F G x y).hom ≫ P.pureHom f.iso.hom g.iso.hom) ≫
        (P.boxMap F' G' x' y').hom ≫ P.pureHom f'.iso.hom g'.iso.hom =
    (P.boxMap (F ≫ F') (G ≫ G') x y).hom ≫ P.pureHom (F'.functor.map f.iso.hom ≫ f'.iso.hom)
      (G'.functor.map g.iso.hom ≫ g'.iso.hom)
  rw [Functor.map_comp, Category.assoc, boxMap_natural_assoc, tensorComp_app_assoc, pureHom_comp]

theorem tensorHom₂_whiskerLeft (F : X ⟶ X') (G : Y ⟶ Y') {F' F'' : X' ⟶ X''} {G' G'' : Y' ⟶ Y''}
    (η : F' ⟶ F'') (θ : G' ⟶ G'') :
    P.tensorHom₂ (F ◁ η) (G ◁ θ) =
      (P.tensorComp F F' G G').hom ≫ P.tensorHom F G ◁ P.tensorHom₂ η θ ≫
        (P.tensorComp F F'' G G'').inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  refine P.ext₂ fun x y => ?_
  change (P.tensorHom₂ (F ◁ η) (G ◁ θ)).1.app _ ≫ (P.tensorComp F F'' G G'').hom.1.app _ =
    (P.tensorComp F F' G G').hom.1.app _ ≫
      (P.tensorHom₂ η θ).1.app ((P.tensorHom F G).functor.obj (P.pure x y))
  rw [← cancel_mono ((P.tensorHom F'' G'').functor.map (P.boxMap F G x y).hom ≫
    (P.boxMap F'' G'' (F.functor.obj x) (G.functor.obj y)).hom)]
  simp only [Category.assoc]
  rw [tensorComp_app]
  erw [tensorHom₂_app, ← NatTrans.naturality_assoc, tensorHom₂_app, tensorComp_app_assoc]
  rfl

theorem tensorHom₂_whiskerRight {F F' : X ⟶ X'} {G G' : Y ⟶ Y'} (η : F ⟶ F') (θ : G ⟶ G')
    (H : X' ⟶ X'') (K : Y' ⟶ Y'') :
    P.tensorHom₂ (η ▷ H) (θ ▷ K) =
      (P.tensorComp F H G K).hom ≫ P.tensorHom₂ η θ ▷ P.tensorHom H K ≫
        (P.tensorComp F' H G' K).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  refine P.ext₂ fun x y => ?_
  change (P.tensorHom₂ (η ▷ H) (θ ▷ K)).1.app _ ≫ (P.tensorComp F' H G' K).hom.1.app _ =
    (P.tensorComp F H G K).hom.1.app _ ≫
      (P.tensorHom H K).functor.map ((P.tensorHom₂ η θ).1.app (P.pure x y))
  rw [← cancel_mono ((P.tensorHom H K).functor.map (P.boxMap F' G' x y).hom ≫
    (P.boxMap H K (F'.functor.obj x) (G'.functor.obj y)).hom)]
  simp only [Category.assoc]
  rw [tensorComp_app, ← Functor.map_comp_assoc, tensorHom₂_app, tensorHom₂_app, Functor.map_comp,
    Category.assoc, boxMap_natural, tensorComp_app_assoc]
  rfl

theorem tensorHom₂_associator {X₀ X₁ X₂ X₃ Y₀ Y₁ Y₂ Y₃ : SemisimpleModuleCat.{v, u} k A}
    (f₁ : X₀ ⟶ X₁) (g₁ : X₁ ⟶ X₂) (h₁ : X₂ ⟶ X₃) (f₂ : Y₀ ⟶ Y₁) (g₂ : Y₁ ⟶ Y₂) (h₂ : Y₂ ⟶ Y₃) :
    P.tensorHom₂ (α_ f₁ g₁ h₁).hom (α_ f₂ g₂ h₂).hom =
      (P.tensorComp (f₁ ≫ g₁) h₁ (f₂ ≫ g₂) h₂).hom ≫
        (P.tensorComp f₁ g₁ f₂ g₂).hom ▷ P.tensorHom h₁ h₂ ≫
          (α_ (P.tensorHom f₁ f₂) (P.tensorHom g₁ g₂) (P.tensorHom h₁ h₂)).hom ≫
            P.tensorHom f₁ f₂ ◁ (P.tensorComp g₁ h₁ g₂ h₂).inv ≫
              (P.tensorComp f₁ (g₁ ≫ h₁) f₂ (g₂ ≫ h₂)).inv :=
  P.ext₂ fun x y => Carried.eq
    ((carried_associator x f₁ g₁ h₁).tensorHom₂ P (carried_associator y f₂ g₂ h₂))
    ((P.carried_tensorComp _ _ _ _ x y).comp
      (((P.carried_tensorComp f₁ g₁ f₂ g₂ x y).whiskerRight _).comp
        ((carried_associator _ _ _ _).comp
          ((Carried.whiskerLeft (P.carried_tensorComp g₁ h₁ g₂ h₂ _ _).inv).comp
            (P.carried_tensorComp _ _ _ _ x y).inv))))

theorem tensorHom₂_leftUnitor (F : X ⟶ X') (G : Y ⟶ Y') :
    P.tensorHom₂ (λ_ F).hom (λ_ G).hom =
      (P.tensorComp (𝟙 X) F (𝟙 Y) G).hom ≫ (P.tensorId X Y).hom ▷ P.tensorHom F G ≫
        (λ_ (P.tensorHom F G)).hom :=
  P.ext₂ fun x y => Carried.eq
    ((carried_leftUnitor x F).tensorHom₂ P (carried_leftUnitor y G))
    ((P.carried_tensorComp _ _ _ _ x y).comp
      (((P.carried_tensorId x y).whiskerRight _).comp (carried_leftUnitor _ _)))

theorem tensorHom₂_rightUnitor (F : X ⟶ X') (G : Y ⟶ Y') :
    P.tensorHom₂ (ρ_ F).hom (ρ_ G).hom =
      (P.tensorComp F (𝟙 X') G (𝟙 Y')).hom ≫ P.tensorHom F G ◁ (P.tensorId X' Y').hom ≫
        (ρ_ (P.tensorHom F G)).hom :=
  P.ext₂ fun x y => Carried.eq
    ((carried_rightUnitor x F).tensorHom₂ P (carried_rightUnitor y G))
    ((P.carried_tensorComp _ _ _ _ x y).comp
      ((Carried.whiskerLeft (P.carried_tensorId _ _)).comp (carried_rightUnitor _ _)))

/-- The product as a homomorphism of bicategories. -/
def tensor : SemisimpleModuleCat.{v, u} k A × SemisimpleModuleCat.{v, u} k A ⥤ᵖ
    SemisimpleModuleCat.{v, u} k A where
  obj X := P.obj X.1 X.2
  map f := P.tensorHom f.1 f.2
  map₂ η := P.tensorHom₂ η.1 η.2
  map₂_id _ := P.tensorHom₂_id
  map₂_comp η θ := P.tensorHom₂_comp η.1 θ.1 η.2 θ.2
  mapId X := P.tensorId X.1 X.2
  mapComp f g := P.tensorComp f.1 g.1 f.2 g.2
  map₂_whisker_left f _ _ η := P.tensorHom₂_whiskerLeft f.1 f.2 η.1 η.2
  map₂_whisker_right η h := P.tensorHom₂_whiskerRight η.1 η.2 h.1 h.2
  map₂_associator f g h := P.tensorHom₂_associator f.1 g.1 h.1 f.2 g.2 h.2
  map₂_left_unitor f := P.tensorHom₂_leftUnitor f.1 f.2
  map₂_right_unitor f := P.tensorHom₂_rightUnitor f.1 f.2

end Products

end TensorCat.Suspension

end
