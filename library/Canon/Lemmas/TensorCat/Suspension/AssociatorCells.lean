/-
The reassociation of three chosen products of module categories.
-/
import Canon.Lemmas.TensorCat.Suspension.Bracketing

/-!
# Reassociation of three products

The two bracketings `(x ⊠ y) ⊠ z` and `x ⊠ (y ⊠ z)` are both dense and lift each other, so the
two module functors between the products of three module categories are inverse to each other.

## Main definitions

* `TensorCat.Suspension.Products.assocHom`, `TensorCat.Suspension.Products.assocInvHom`: the
  reassociations, with `Products.assocUnit` and `Products.assocCounit`.
* `TensorCat.Suspension.Products.boxAssoc`: `(x ⊠ y) ⊠ z ↦ x ⊠ (y ⊠ z)`.
* `TensorCat.Suspension.Products.assocBox`: the reassociation on boxes.
-/

universe w v u v₁ u₁

open CategoryTheory MonoidalCategory

noncomputable section

namespace TensorCat.Suspension

open SemisimpleModuleCat

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [BraidedCategory A]

namespace Products

variable (P : Products.{w, v, u} k A) (X Y Z : SemisimpleModuleCat.{v, u} k A)

/-- All `(x ⊠ y) ⊠ z`. -/
abbrev probe₃ : Multi (((ActionShape.leaf X).prod (ActionShape.leaf Y)).prod (ActionShape.leaf Z))
    (P.obj (P.obj X Y) Z) :=
  P.boxes (P.boxes (Multi.leafProbe X) (Multi.leafProbe Y)) (Multi.leafProbe Z)

/-- All `x ⊠ (y ⊠ z)`. -/
abbrev probe₃' : Multi ((ActionShape.leaf X).prod ((ActionShape.leaf Y).prod (ActionShape.leaf Z)))
    (P.obj X (P.obj Y Z)) :=
  P.boxes (Multi.leafProbe X) (P.boxes (Multi.leafProbe Y) (Multi.leafProbe Z))

theorem isDense_probe₂ : (P.boxes (Multi.leafProbe X) (Multi.leafProbe Y)).IsDense :=
  P.isDense_boxes Multi.isDense_leafProbe Multi.isDense_leafProbe

theorem isDense_probe₃ : (P.probe₃ X Y Z).IsDense :=
  P.isDense_boxes (P.isDense_probe₂ X Y) Multi.isDense_leafProbe

theorem isDense_probe₃' : (P.probe₃' X Y Z).IsDense :=
  P.isDense_boxes Multi.isDense_leafProbe (P.isDense_probe₂ Y Z)

variable {X Y Z} {T : SemisimpleModuleCat.{v, u} k A}

/-- A crossed pairing is a restriction along the box of the identities. -/
theorem lifts_probe₂ (q : Pairing X Y T) (h : q.Crossed) :
    (P.boxes (Multi.leafProbe X) (Multi.leafProbe Y)).Lifts q :=
  Multi.lifts_box (P.isUniversal X Y) Multi.isDense_leafProbe Multi.isDense_leafProbe h
    (fun _ => Multi.lifts_leafProbe _) fun _ _ _ _ => Multi.lifts_leafProbe _

variable (X Y Z)

theorem exists_assocHom :
    (P.probe₃ X Y Z).Lifts ((P.probe₃' X Y Z).reindex (ShapeMap.reassoc _ _ _)) := by
  have h := P.crossed_boxes (Multi.leafProbe X) (P.boxes (Multi.leafProbe Y) (Multi.leafProbe Z))
  refine Multi.lifts_box (P.isUniversal _ _) (P.isDense_probe₂ X Y) Multi.isDense_leafProbe
    (h.reassoc fun i => Multi.Crossed.box_right _ _ (P.crossed_boxes _ _) i)
    (fun l => P.lifts_probe₂ _ (h.left_reassoc l)) fun _ _ _ _ => Multi.lifts_leafProbe _

theorem exists_assocInvHom :
    (P.probe₃' X Y Z).Lifts ((P.probe₃ X Y Z).reindex (ShapeMap.reassocInv _ _ _)) := by
  have h := P.crossed_boxes (P.boxes (Multi.leafProbe X) (Multi.leafProbe Y)) (Multi.leafProbe Z)
  refine Multi.lifts_box (P.isUniversal _ _) Multi.isDense_leafProbe (P.isDense_probe₂ Y Z)
    (h.reassocInv fun l => Multi.Crossed.box_left _ (P.crossed_boxes _ _) _ l)
    (fun _ => Multi.lifts_leafProbe _) fun Ω _ he x => ?_
  obtain ⟨e⟩ := he
  refine P.lifts_probe₂ _ ((h.right_reassocInv x).of_iso (Iso.symm (Multi.isoMk
    (NatIso.ofComponents (fun j => Multi.appIso e (x, j)) fun {j j'} g => ?_) fun t j c => ?_)))
  · exact e.hom.nat.naturality (X := (x, j)) (Y := (x, j')) (𝟙 x, g)
  · exact e.hom.comm (.inr t) (x, j) c

/-- The reassociation `(X ⊠ Y) ⊠ Z ⟶ X ⊠ (Y ⊠ Z)`. -/
def assocHom : P.obj (P.obj X Y) Z ⟶ P.obj X (P.obj Y Z) :=
  (P.exists_assocHom X Y Z).choose

/-- The reassociation on all `(x ⊠ y) ⊠ z`. -/
def assocHomIso : Multi.pushObj (P.assocHom X Y Z) (P.probe₃ X Y Z) ≅
    (P.probe₃' X Y Z).reindex (ShapeMap.reassoc _ _ _) :=
  (P.exists_assocHom X Y Z).choose_spec.some

/-- The reassociation `X ⊠ (Y ⊠ Z) ⟶ (X ⊠ Y) ⊠ Z`. -/
def assocInvHom : P.obj X (P.obj Y Z) ⟶ P.obj (P.obj X Y) Z :=
  (P.exists_assocInvHom X Y Z).choose

/-- The inverse reassociation on all `x ⊠ (y ⊠ z)`. -/
def assocInvHomIso : Multi.pushObj (P.assocInvHom X Y Z) (P.probe₃' X Y Z) ≅
    (P.probe₃ X Y Z).reindex (ShapeMap.reassocInv _ _ _) :=
  (P.exists_assocInvHom X Y Z).choose_spec.some

/-- The reassociations compose to the identity. -/
def assocUnit : 𝟙 (P.obj (P.obj X Y) Z) ≅ P.assocHom X Y Z ≫ P.assocInvHom X Y Z :=
  (P.isDense_probe₃ X Y Z).liftIso
    (Multi.pushId _ ≪≫ (Multi.reindexReassocInv _).symm ≪≫
      Multi.reindexIso _ (P.assocInvHomIso X Y Z).symm ≪≫ (Multi.pushReindex _ _ _).symm ≪≫
        (Multi.push _).mapIso (P.assocHomIso X Y Z).symm ≪≫ (Multi.pushComp _ _ _).symm)

/-- The reassociations compose to the identity in the other order. -/
def assocCounit : P.assocInvHom X Y Z ≫ P.assocHom X Y Z ≅ 𝟙 (P.obj X (P.obj Y Z)) :=
  (P.isDense_probe₃' X Y Z).liftIso
    (Multi.pushComp _ _ _ ≪≫ (Multi.push _).mapIso (P.assocInvHomIso X Y Z) ≪≫
      Multi.pushReindex _ _ _ ≪≫ Multi.reindexIso _ (P.assocHomIso X Y Z) ≪≫
        Multi.reindexReassoc _ ≪≫ (Multi.pushId _).symm)

theorem isEquivalence_assocHom : Bicategory.IsEquivalence (P.assocHom X Y Z) :=
  ⟨P.assocInvHom X Y Z, ⟨P.assocUnit X Y Z⟩, ⟨P.assocCounit X Y Z⟩⟩

variable {X Y Z}

/-- The isomorphism `a ((x ⊠ y) ⊠ z) ≅ x ⊠ (y ⊠ z)`. -/
def boxAssoc (x : X.carrier) (y : Y.carrier) (z : Z.carrier) :
    (P.assocHom X Y Z).functor.obj (P.pure (P.pure x y) z) ≅ P.pure x (P.pure y z) :=
  Multi.appIso (P.assocHomIso X Y Z) ((x, y), z)

@[reassoc]
theorem boxAssoc_natural {x x' : X.carrier} {y y' : Y.carrier} {z z' : Z.carrier} (f : x ⟶ x')
    (g : y ⟶ y') (h : z ⟶ z') :
    (P.assocHom X Y Z).functor.map (P.pureHom (P.pureHom f g) h) ≫ (P.boxAssoc x' y' z').hom =
      (P.boxAssoc x y z).hom ≫ P.pureHom f (P.pureHom g h) :=
  (P.assocHomIso X Y Z).hom.nat.naturality (X := ((x, y), z)) (Y := ((x', y'), z')) ((f, g), h)

/-- The reassociation sends `(x ⊠ y) ⊠ z` to `x ⊠ (y ⊠ z)`. -/
instance mapsAssocHom (x : X.carrier) (y : Y.carrier) (z : Z.carrier) :
    Maps (P.assocHom X Y Z) (P.pure (P.pure x y) z) (P.pure x (P.pure y z)) :=
  ⟨P.boxAssoc x y z⟩

/-- Transformations out of a triple product agree once they agree on all `(x ⊠ y) ⊠ z`. -/
theorem ext₃ {F G : P.obj (P.obj X Y) Z ⟶ T} {η θ : F ⟶ G}
    (h : ∀ x y z, η.1.app (P.pure (P.pure x y) z) = θ.1.app (P.pure (P.pure x y) z)) : η = θ :=
  (P.isDense_probe₃ X Y Z).hom_ext fun i => h i.1.1 i.1.2 i.2

variable {Sh₁ Sh₂ Sh₃ : ActionShape.{w, v, u} k A}

/-- A box of boxes is a pullback of the box of identities, bracketed on the left. -/
def probeLeft (Φ : Multi Sh₁ X) (Ψ : Multi Sh₂ Y) (Χ : Multi Sh₃ Z) :
    (P.probe₃ X Y Z).reindex (((ShapeMap.ofMulti Φ).prodMap (ShapeMap.ofMulti Ψ)).prodMap
      (ShapeMap.ofMulti Χ)) ≅ P.boxes (P.boxes Φ Ψ) Χ :=
  (P.boxesReindex _ _ _ _).symm ≪≫ P.boxesCongr ((P.boxesReindex _ _ _ _).symm ≪≫
    P.boxesCongr (Multi.leafReindex Φ) (Multi.leafReindex Ψ)) (Multi.leafReindex Χ)

/-- A box of boxes is a pullback of the box of identities, bracketed on the right. -/
def probeRight (Φ : Multi Sh₁ X) (Ψ : Multi Sh₂ Y) (Χ : Multi Sh₃ Z) :
    (P.probe₃' X Y Z).reindex ((ShapeMap.ofMulti Φ).prodMap ((ShapeMap.ofMulti Ψ).prodMap
      (ShapeMap.ofMulti Χ))) ≅ P.boxes Φ (P.boxes Ψ Χ) :=
  (P.boxesReindex _ _ _ _).symm ≪≫ P.boxesCongr (Multi.leafReindex Φ)
    ((P.boxesReindex _ _ _ _).symm ≪≫
      P.boxesCongr (Multi.leafReindex Ψ) (Multi.leafReindex Χ))

/-- The reassociation carries a box of boxes to the other bracketing. -/
def assocBox (Φ : Multi Sh₁ X) (Ψ : Multi Sh₂ Y) (Χ : Multi Sh₃ Z) :
    Multi.pushObj (P.assocHom X Y Z) (P.boxes (P.boxes Φ Ψ) Χ) ≅
      (P.boxes Φ (P.boxes Ψ Χ)).reindex (ShapeMap.reassoc Sh₁ Sh₂ Sh₃) :=
  (Multi.push _).mapIso (P.probeLeft Φ Ψ Χ).symm ≪≫ Multi.pushReindex _ _ _ ≪≫
    Multi.reindexIso _ (P.assocHomIso X Y Z) ≪≫ Multi.reassocSquare _ _ _ _ ≪≫
      Multi.reindexIso _ (P.probeRight Φ Ψ Χ)

theorem probeLeft_app (Φ : Multi Sh₁ X) (Ψ : Multi Sh₂ Y) (Χ : Multi Sh₃ Z)
    (i : ((Sh₁.prod Sh₂).prod Sh₃).I) : (P.probeLeft Φ Ψ Χ).hom.nat.app i = 𝟙 _ := by
  change 𝟙 _ ≫ (P.boxesCongr _ _).hom.nat.app (i.1, i.2) = _
  refine (Category.id_comp _).trans ((P.boxesCongr_app _ _ _ _).trans ?_)
  change P.pureHom (𝟙 _ ≫ (P.boxesCongr (Multi.leafReindex Φ) (Multi.leafReindex Ψ)).hom.nat.app
    (i.1.1, i.1.2)) (𝟙 _) = _
  rw [boxesCongr_app]
  exact (congrArg (P.pureHom · _) ((Category.id_comp _).trans (P.pureHom_id _ _))).trans
    (P.pureHom_id _ _)

theorem probeRight_app (Φ : Multi Sh₁ X) (Ψ : Multi Sh₂ Y) (Χ : Multi Sh₃ Z)
    (i : (Sh₁.prod (Sh₂.prod Sh₃)).I) : (P.probeRight Φ Ψ Χ).hom.nat.app i = 𝟙 _ := by
  change 𝟙 _ ≫ (P.boxesCongr _ _).hom.nat.app (i.1, i.2) = _
  refine (Category.id_comp _).trans ((P.boxesCongr_app _ _ _ _).trans ?_)
  change P.pureHom (𝟙 _) (𝟙 _ ≫ (P.boxesCongr (Multi.leafReindex Ψ) (Multi.leafReindex Χ)).hom.nat.app
    (i.2.1, i.2.2)) = _
  rw [boxesCongr_app]
  exact (congrArg (P.pureHom _) ((Category.id_comp _).trans (P.pureHom_id _ _))).trans
    (P.pureHom_id _ _)

theorem assocBox_app (Φ : Multi Sh₁ X) (Ψ : Multi Sh₂ Y) (Χ : Multi Sh₃ Z) (i : Sh₁.I)
    (j : Sh₂.I) (l : Sh₃.I) :
    (P.assocBox Φ Ψ Χ).hom.nat.app ((i, j), l) =
      (P.boxAssoc (Φ.functor.obj i) (Ψ.functor.obj j) (Χ.functor.obj l)).hom := by
  change (P.assocHom X Y Z).functor.map ((P.probeLeft Φ Ψ Χ).inv.nat.app ((i, j), l)) ≫ 𝟙 _ ≫
      (P.boxAssoc _ _ _).hom ≫ 𝟙 _ ≫ (P.probeRight Φ Ψ Χ).hom.nat.app (i, j, l) = _
  have h : (P.probeLeft Φ Ψ Χ).inv.nat.app ((i, j), l) = 𝟙 _ := by
    have := Multi.inv_hom_app (P.probeLeft Φ Ψ Χ) ((i, j), l)
    rw [probeLeft_app] at this
    exact (Category.comp_id _).symm.trans this
  rw [h, probeRight_app]
  refine (congrArg (_ ≫ ·) ((Category.id_comp _).trans
    ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (Category.comp_id _)))).trans ?_
  exact (congrArg (· ≫ _) ((P.assocHom X Y Z).functor.map_id _)).trans (Category.id_comp _)

end Products

end TensorCat.Suspension

end
