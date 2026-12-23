/-
The associator of the chosen products of module categories.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Basic
import Canon.Lemmas.Bicategory.PointwiseEquivalence
import Canon.Lemmas.TensorCat.Suspension.AssociatorCells

/-!
# The associator

The reassociations are pseudonatural, the naturality cells being carried at all `(x ⊠ y) ⊠ z`,
and form an equivalence of homomorphisms.

## Main definitions

* `TensorCat.Suspension.Products.assocNatIso`: the naturality cells.
* `TensorCat.Suspension.Products.assocData`: the tensor with this associator.
-/

universe w v u v₁ u₁

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace TensorCat.Suspension

open SemisimpleModuleCat

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [BraidedCategory A]

namespace Products

variable (P : Products.{w, v, u} k A) {X X' Y Y' Z Z' : SemisimpleModuleCat.{v, u} k A}

/-- The path through the product of three module functors first, on all `(x ⊠ y) ⊠ z`. -/
def assocNatLeft (F : X ⟶ X') (G : Y ⟶ Y') (K : Z ⟶ Z') :
    Multi.pushObj (P.tensorHom (P.tensorHom F G) K ≫ P.assocHom X' Y' Z') (P.probe₃ X Y Z) ≅
      (P.boxes (Multi.pushObj F (Multi.leafProbe X)) (P.boxes (Multi.pushObj G (Multi.leafProbe Y))
        (Multi.pushObj K (Multi.leafProbe Z)))).reindex (ShapeMap.reassoc _ _ _) :=
  Multi.pushComp (P.tensorHom (P.tensorHom F G) K) (P.assocHom X' Y' Z') (P.probe₃ X Y Z) ≪≫
    Multi.pushIso (P.assocHom X' Y' Z')
      (P.tensorBox (P.tensorHom F G) K
        (P.tensorBox F G (Iso.refl (Multi.pushObj F (Multi.leafProbe X)))
          (Iso.refl (Multi.pushObj G (Multi.leafProbe Y))))
        (Iso.refl (Multi.pushObj K (Multi.leafProbe Z)))) ≪≫
    P.assocBox (Multi.pushObj F (Multi.leafProbe X)) (Multi.pushObj G (Multi.leafProbe Y))
      (Multi.pushObj K (Multi.leafProbe Z))

/-- The path through the reassociation first, on all `(x ⊠ y) ⊠ z`. -/
def assocNatRight (F : X ⟶ X') (G : Y ⟶ Y') (K : Z ⟶ Z') :
    Multi.pushObj (P.assocHom X Y Z ≫ P.tensorHom F (P.tensorHom G K)) (P.probe₃ X Y Z) ≅
      (P.boxes (Multi.pushObj F (Multi.leafProbe X)) (P.boxes (Multi.pushObj G (Multi.leafProbe Y))
        (Multi.pushObj K (Multi.leafProbe Z)))).reindex (ShapeMap.reassoc _ _ _) :=
  Multi.pushComp (P.assocHom X Y Z) (P.tensorHom F (P.tensorHom G K)) (P.probe₃ X Y Z) ≪≫
    Multi.pushIso (P.tensorHom F (P.tensorHom G K))
      (P.assocBox (Multi.leafProbe X) (Multi.leafProbe Y) (Multi.leafProbe Z)) ≪≫
    Multi.pushReindex (P.tensorHom F (P.tensorHom G K)) (ShapeMap.reassoc _ _ _)
      (P.probe₃' X Y Z) ≪≫
    Multi.reindexIso (ShapeMap.reassoc _ _ _)
      (P.tensorBox F (P.tensorHom G K) (Iso.refl (Multi.pushObj F (Multi.leafProbe X)))
        (P.tensorBox G K (Iso.refl (Multi.pushObj G (Multi.leafProbe Y)))
          (Iso.refl (Multi.pushObj K (Multi.leafProbe Z)))))

/-- The naturality cell of the reassociation. -/
def assocNatIso (F : X ⟶ X') (G : Y ⟶ Y') (K : Z ⟶ Z') :
    P.tensorHom (P.tensorHom F G) K ≫ P.assocHom X' Y' Z' ≅
      P.assocHom X Y Z ≫ P.tensorHom F (P.tensorHom G K) :=
  (P.isDense_probe₃ X Y Z).liftIso (P.assocNatLeft F G K ≪≫ (P.assocNatRight F G K).symm)

theorem assocNatLeft_app (F : X ⟶ X') (G : Y ⟶ Y') (K : Z ⟶ Z') (x : X.carrier) (y : Y.carrier)
    (z : Z.carrier) :
    (P.assocNatLeft F G K).hom.nat.app ((x, y), z) =
      (P.assocHom X' Y' Z').functor.map ((P.boxMap (P.tensorHom F G) K (P.pure x y) z).hom ≫
          P.pureHom (P.boxMap F G x y).hom (𝟙 _)) ≫
        (P.boxAssoc (F.functor.obj x) (G.functor.obj y) (K.functor.obj z)).hom := by
  have h₁ : (P.tensorBox F G (Iso.refl (Multi.pushObj F (Multi.leafProbe X)))
      (Iso.refl (Multi.pushObj G (Multi.leafProbe Y)))).hom.nat.app (x, y) =
      (P.boxMap F G x y).hom :=
    P.tensorBox_refl_app F G (Multi.leafProbe X) (Multi.leafProbe Y) x y
  rw [assocNatLeft, Multi.trans_app, Multi.trans_app, Multi.pushComp_app, Multi.pushIso_app,
    assocBox_app, tensorBox_app, h₁]
  exact Category.id_comp _

theorem assocNatRight_app (F : X ⟶ X') (G : Y ⟶ Y') (K : Z ⟶ Z') (x : X.carrier) (y : Y.carrier)
    (z : Z.carrier) :
    (P.assocNatRight F G K).hom.nat.app ((x, y), z) =
      (P.tensorHom F (P.tensorHom G K)).functor.map (P.boxAssoc x y z).hom ≫
        (P.boxMap F (P.tensorHom G K) x (P.pure y z)).hom ≫
          P.pureHom (𝟙 _) (P.boxMap G K y z).hom := by
  have h₁ : (P.tensorBox G K (Iso.refl (Multi.pushObj G (Multi.leafProbe Y)))
      (Iso.refl (Multi.pushObj K (Multi.leafProbe Z)))).hom.nat.app (y, z) =
      (P.boxMap G K y z).hom :=
    P.tensorBox_refl_app G K (Multi.leafProbe Y) (Multi.leafProbe Z) y z
  have h₂ : (P.assocBox (Multi.leafProbe X) (Multi.leafProbe Y)
      (Multi.leafProbe Z)).hom.nat.app ((x, y), z) = (P.boxAssoc x y z).hom :=
    P.assocBox_app (Multi.leafProbe X) (Multi.leafProbe Y) (Multi.leafProbe Z) x y z
  have h₃ := P.tensorBox_app F (P.tensorHom G K)
    (Iso.refl (Multi.pushObj F (Multi.leafProbe X)))
    (P.tensorBox G K (Iso.refl (Multi.pushObj G (Multi.leafProbe Y)))
      (Iso.refl (Multi.pushObj K (Multi.leafProbe Z)))) x (y, z)
  rw [h₁] at h₃
  rw [assocNatRight, Multi.trans_app, Multi.trans_app, Multi.trans_app, Multi.pushComp_app,
    Multi.pushIso_app, Multi.pushReindex_app, Multi.reindexIso_app, h₂]
  exact (Category.id_comp _).trans (congrArg (_ ≫ ·) ((Category.id_comp _).trans h₃))

theorem assocNatIso_app (F : X ⟶ X') (G : Y ⟶ Y') (K : Z ⟶ Z') (x : X.carrier) (y : Y.carrier)
    (z : Z.carrier) :
    (P.assocNatIso F G K).hom.1.app (P.pure (P.pure x y) z) ≫
        (P.tensorHom F (P.tensorHom G K)).functor.map (P.boxAssoc x y z).hom ≫
          (P.boxMap F (P.tensorHom G K) x (P.pure y z)).hom ≫
            P.pureHom (𝟙 _) (P.boxMap G K y z).hom =
      (P.assocHom X' Y' Z').functor.map ((P.boxMap (P.tensorHom F G) K (P.pure x y) z).hom ≫
          P.pureHom (P.boxMap F G x y).hom (𝟙 _)) ≫
        (P.boxAssoc (F.functor.obj x) (G.functor.obj y) (K.functor.obj z)).hom := by
  have h : (P.assocNatIso F G K).hom.1.app (P.pure (P.pure x y) z) =
      (P.assocNatLeft F G K).hom.nat.app ((x, y), z) ≫
        (P.assocNatRight F G K).inv.nat.app ((x, y), z) :=
    (P.isDense_probe₃ X Y Z).lift_app _ ((x, y), z)
  rw [h, ← assocNatLeft_app, ← assocNatRight_app]
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Multi.inv_hom_app _ _)).trans (Category.comp_id _))

/-- The naturality cells are carried. -/
theorem carried_assocNatIso (F : X ⟶ X') (G : Y ⟶ Y') (K : Z ⟶ Z') (x : X.carrier)
    (y : Y.carrier) (z : Z.carrier) {x' : X'.carrier} {y' : Y'.carrier} {z' : Z'.carrier}
    [f : Maps F x x'] [g : Maps G y y'] [h : Maps K z z'] :
    Carried (P.pure (P.pure x y) z) (P.assocNatIso F G K).hom := by
  change (P.assocNatIso F G K).hom.1.app _ ≫
      (P.tensorHom F (P.tensorHom G K)).functor.map (P.boxAssoc x y z).hom ≫
        (P.boxMap F (P.tensorHom G K) x (P.pure y z)).hom ≫
          P.pureHom f.iso.hom ((P.boxMap G K y z).hom ≫ P.pureHom g.iso.hom h.iso.hom) =
    (P.assocHom X' Y' Z').functor.map ((P.boxMap (P.tensorHom F G) K (P.pure x y) z).hom ≫
        P.pureHom ((P.boxMap F G x y).hom ≫ P.pureHom f.iso.hom g.iso.hom) h.iso.hom) ≫
      (P.boxAssoc x' y' z').hom
  have h₁ : P.pureHom f.iso.hom ((P.boxMap G K y z).hom ≫ P.pureHom g.iso.hom h.iso.hom) =
      P.pureHom (𝟙 _) (P.boxMap G K y z).hom ≫
        P.pureHom f.iso.hom (P.pureHom g.iso.hom h.iso.hom) := by
    rw [pureHom_comp, Category.id_comp]
  have h₂ : P.pureHom ((P.boxMap F G x y).hom ≫ P.pureHom f.iso.hom g.iso.hom) h.iso.hom =
      P.pureHom (P.boxMap F G x y).hom (𝟙 _) ≫
        P.pureHom (P.pureHom f.iso.hom g.iso.hom) h.iso.hom := by
    rw [pureHom_comp, Category.id_comp]
  rw [h₁, h₂, ← Category.assoc (P.boxMap (P.tensorHom F G) K (P.pure x y) z).hom,
    Functor.map_comp, Category.assoc, boxAssoc_natural, ← Category.assoc, ← Category.assoc,
    ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  simp only [Category.assoc]
  exact P.assocNatIso_app F G K x y z

variable {F F' : X ⟶ X'} {G G' : Y ⟶ Y'} {K K' : Z ⟶ Z'}

/-- The reassociation commutes with products of module transformations. -/
theorem assocNatIso_naturality (η : F ⟶ F') (θ : G ⟶ G') (κ : K ⟶ K') :
    P.tensorHom₂ (P.tensorHom₂ η θ) κ ▷ P.assocHom X' Y' Z' ≫ (P.assocNatIso F' G' K').hom =
      (P.assocNatIso F G K).hom ≫ P.assocHom X Y Z ◁ P.tensorHom₂ η (P.tensorHom₂ θ κ) := by
  refine P.ext₃ fun x y z => ?_
  change (P.assocHom X' Y' Z').functor.map ((P.tensorHom₂ (P.tensorHom₂ η θ) κ).1.app _) ≫
      (P.assocNatIso F' G' K').hom.1.app _ =
    (P.assocNatIso F G K).hom.1.app _ ≫
      (P.tensorHom₂ η (P.tensorHom₂ θ κ)).1.app ((P.assocHom X Y Z).functor.obj _)
  rw [← cancel_mono ((P.tensorHom F' (P.tensorHom G' K')).functor.mapIso (P.boxAssoc x y z) ≪≫
    P.boxMap F' (P.tensorHom G' K') x (P.pure y z) ≪≫
      P.pureIso (Iso.refl _) (P.boxMap G' K' y z)).hom]
  simp only [Iso.trans_hom, Functor.mapIso_hom, pureIso_hom, Iso.refl_hom, Category.assoc]
  erw [assocNatIso_app, ← NatTrans.naturality_assoc, tensorHom₂_app_assoc, pureHom_comp,
    Category.comp_id, tensorHom₂_app]
  have h₁ : P.pureHom (η.1.app x) ((P.boxMap G K y z).hom ≫ P.pureHom (θ.1.app y) (κ.1.app z)) =
      P.pureHom (𝟙 _) (P.boxMap G K y z).hom ≫
        P.pureHom (η.1.app x) (P.pureHom (θ.1.app y) (κ.1.app z)) := by
    rw [pureHom_comp, Category.id_comp]
  erw [h₁, reassoc_of% (P.assocNatIso_app F G K x y z)]
  rw [← boxAssoc_natural, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc,
    pureHom_comp, Category.id_comp, tensorHom₂_app_assoc, pureHom_comp, Category.comp_id,
    tensorHom₂_app]

set_option maxHeartbeats 2000000 in
/-- The reassociations as a strong transformation. -/
def assocTrans : tensorLeftAssoc P.tensor ⟶ tensorRightAssoc P.tensor where
  app X := P.assocHom X.1.1 X.1.2 X.2
  naturality f := P.assocNatIso f.1.1 f.1.2 f.2
  naturality_naturality η := P.assocNatIso_naturality η.1.1 η.1.2 η.2
  naturality_id X := by
    obtain ⟨⟨A, B⟩, C⟩ := X
    dsimp [tensorLeftAssoc, tensorRightAssoc, tensor, Pseudofunctor.prod, Pseudofunctor.comp,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, Bicategory.Prod.reassoc,
      Pseudofunctor.id, PrelaxFunctor.id, PrelaxFunctorStruct.id, StrictPseudofunctor.mk',
      Prefunctor.id, PrelaxFunctor.map₂Iso, PrelaxFunctor.mapFunctor, Functor.mapIso, Iso.trans,
      Iso.prod, Iso.refl]
    refine P.ext₃ fun x y z => Carried.eq ?_ ?_
    all_goals repeat' first
      | with_reducible exact carried_id _ _
      | with_reducible exact P.carried_tensorId _ _
      | with_reducible exact P.carried_assocNatIso _ _ _ _ _ _
      | with_reducible exact carried_leftUnitor _ _
      | with_reducible exact carried_rightUnitor_inv _ _
      | with_reducible apply Carried.comp
      | with_reducible apply Carried.whiskerLeft
      | with_reducible apply Carried.whiskerRight
      | with_reducible apply Carried.tensorHom₂
  naturality_comp := by
    intro X Y Z f g
    obtain ⟨⟨A, B⟩, C⟩ := X
    obtain ⟨⟨A', B'⟩, C'⟩ := Y
    obtain ⟨⟨A'', B''⟩, C''⟩ := Z
    obtain ⟨⟨f₁, f₂⟩, f₃⟩ := f
    obtain ⟨⟨g₁, g₂⟩, g₃⟩ := g
    dsimp [tensorLeftAssoc, tensorRightAssoc, tensor, Pseudofunctor.prod, Pseudofunctor.comp,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, Bicategory.Prod.reassoc,
      Pseudofunctor.id, PrelaxFunctor.id, PrelaxFunctorStruct.id, StrictPseudofunctor.mk',
      Prefunctor.id, PrelaxFunctor.map₂Iso, PrelaxFunctor.mapFunctor, Functor.mapIso, Iso.trans,
      Iso.prod, Iso.refl]
    refine P.ext₃ fun x y z => Carried.eq ?_ ?_
    all_goals repeat' first
      | with_reducible exact carried_id _ _
      | with_reducible exact P.carried_tensorComp _ _ _ _ _ _
      | with_reducible exact (P.carried_tensorComp _ _ _ _ _ _).inv
      | with_reducible exact P.carried_assocNatIso _ _ _ _ _ _
      | with_reducible exact carried_associator _ _ _ _
      | with_reducible exact carried_associator_inv _ _ _ _
      | with_reducible apply Carried.comp
      | with_reducible apply Carried.whiskerLeft
      | with_reducible apply Carried.whiskerRight
      | with_reducible apply Carried.tensorHom₂

theorem isEquivalence_assocTrans : Bicategory.IsEquivalence P.assocTrans :=
  Pseudofunctor.StrongTrans.isEquivalence_of_app P.assocTrans fun X =>
    P.isEquivalence_assocHom X.1.1 X.1.2 X.2

/-- The tensor homomorphism with the reassociations as associator. -/
abbrev assocData : TensorAssociator (SemisimpleModuleCat.{v, u} k A) where
  tensor := P.tensor
  associator :=
    Bicategory.Equivalence.mkOfAdjointifyCounit (P.isEquivalence_assocTrans.choose_spec.1.some)
      (P.isEquivalence_assocTrans.choose_spec.2.some)

end Products

end TensorCat.Suspension

end
