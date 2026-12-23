/-
Boxes of boxes in chosen products of module categories.
-/
import Canon.Lemmas.TensorCat.Suspension.Tensor

/-!
# Boxes of boxes

Every multilinear functor is a pullback of the identity of its target, so a nested box is a
pullback of the nested box of identities. A product of module functors acts on boxes factor by
factor.

## Main definitions

* `TensorCat.Suspension.ShapeMap.ofMulti`: a multilinear functor as a map of shapes.
* `TensorCat.Suspension.Products.boxes`: boxes in the chosen pairings.
* `TensorCat.Suspension.Products.tensorBox`: products of module functors on boxes.
* `TensorCat.Suspension.Products.boxesReindex`: boxes of pullbacks.
-/

universe w v u v₁ u₁

open CategoryTheory MonoidalCategory MonoidalRightAction Functor.OplaxRightLinear

open scoped MonoidalRightAction

noncomputable section

namespace TensorCat.Suspension

open SemisimpleModuleCat

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]

variable {Sh Sh₁ Sh₁' Sh₂ Sh₂' : ActionShape.{w, v, u} k A}
  {X X' Y Y' T : SemisimpleModuleCat.{v, u} k A}

/-- A multilinear functor as a map from its shape to the shape of its target. -/
@[simps, reducible]
def ShapeMap.ofMulti (Φ : Multi Sh X) : ShapeMap Sh (ActionShape.leaf X) where
  functor := Φ.functor
  var _ := ()
  act s i c := Φ.lin s i c
  act_natural s _ _ f c := Φ.lin_natural s f c
  act_naturalA s i _ _ g := Φ.lin_naturalA s i g
  act_assoc s i c c' := Φ.lin_assoc s i c c'
  act_unit s i := Φ.lin_unit s i
  map_rel h := Φ.map_rel h

namespace Multi

/-- A multilinear functor is the pullback of the identity of its target. -/
def leafReindex (Φ : Multi Sh X) : (leafProbe X).reindex (ShapeMap.ofMulti Φ) ≅ Φ :=
  isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm) fun s i c => by
    change 𝟙 _ ≫ (Φ.lin s i c).hom = ((Φ.lin s i c).hom ≫ 𝟙 _) ≫ 𝟙 _ ⊵ᵣ c
    simp

/-- Pulling back along an identity does nothing. -/
def reindexId (Φ : Multi Sh X) : Φ.reindex (ShapeMap.id Sh) ≅ Φ :=
  isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm) fun s i c => by
    change 𝟙 _ ≫ (Φ.lin s i c).hom =
      (Φ.functor.map (𝟙 _) ≫ (Φ.lin s i c).hom) ≫ 𝟙 _ ⊵ᵣ c
    simp

theorem trans_app {Φ Φ' Φ'' : Multi Sh X} (e : Φ ≅ Φ') (e' : Φ' ≅ Φ'') (i : Sh.I) :
    (e ≪≫ e').hom.nat.app i = e.hom.nat.app i ≫ e'.hom.nat.app i := rfl

/-- Transport of an isomorphism along a module functor. -/
abbrev pushIso (F : X ⟶ T) {Φ Φ' : Multi Sh X} (e : Φ ≅ Φ') : pushObj F Φ ≅ pushObj F Φ' :=
  (push F).mapIso e

theorem pushIso_app (F : X ⟶ T) {Φ Φ' : Multi Sh X} (e : Φ ≅ Φ') (i : Sh.I) :
    (pushIso F e).hom.nat.app i = F.functor.map (e.hom.nat.app i) := rfl

theorem pushComp_app {T' : SemisimpleModuleCat.{v, u} k A} (F : X ⟶ T) (G : T ⟶ T')
    (Φ : Multi Sh X) (i : Sh.I) :
    (pushComp F G Φ).hom.nat.app i = 𝟙 (G.functor.obj (F.functor.obj (Φ.functor.obj i))) := rfl

theorem pushReindex_app {Sh' : ActionShape.{w, v, u} k A} (F : X ⟶ T) (r : ShapeMap Sh Sh')
    (Φ : Multi Sh' X) (i : Sh.I) :
    (pushReindex F r Φ).hom.nat.app i = 𝟙 (F.functor.obj (Φ.functor.obj (r.functor.obj i))) := rfl

theorem reindexIso_app {Sh' : ActionShape.{w, v, u} k A} (r : ShapeMap Sh Sh') {Φ Φ' : Multi Sh' X}
    (e : Φ ≅ Φ') (i : Sh.I) :
    (reindexIso r e).hom.nat.app i = e.hom.nat.app (r.functor.obj i) := rfl

/-- The components of a substitution of isomorphisms in a box. -/
theorem boxCongr_app (q : Pairing X Y T) {Φ Φ' : Multi Sh₁ X} (η : Φ ≅ Φ') {Ψ Ψ' : Multi Sh₂ Y}
    (θ : Ψ ≅ Ψ') (i : Sh₁.I) (j : Sh₂.I) :
    (boxCongr q η θ).hom.nat.app (i, j) =
      q.functor.map (X := (_, _)) (Y := (_, _)) (η.hom.nat.app i, θ.hom.nat.app j) := by
  change q.functor.map (X := (_, _)) (Y := (_, _)) (𝟙 (Φ.functor.obj i), θ.hom.nat.app j) ≫
    q.functor.map (X := (_, _)) (Y := (_, _)) (η.hom.nat.app i, Ψ'.functor.map (𝟙 j)) = _
  rw [← Functor.map_comp, Ψ'.functor.map_id]
  exact congrArg q.functor.map (Prod.ext (Category.id_comp _) (Category.comp_id _))

end Multi

namespace Products

variable [BraidedCategory A] (P : Products.{w, v, u} k A)

/-- The box `(i, j) ↦ Φ i ⊠ Ψ j`. -/
abbrev boxes (Φ : Multi Sh₁ X) (Ψ : Multi Sh₂ Y) : Multi (Sh₁.prod Sh₂) (P.obj X Y) :=
  (P.pairing X Y).box Φ Ψ

/-- Substitution of isomorphisms in a box. -/
def boxesCongr {Φ Φ' : Multi Sh₁ X} (η : Φ ≅ Φ') {Ψ Ψ' : Multi Sh₂ Y} (θ : Ψ ≅ Ψ') :
    P.boxes Φ Ψ ≅ P.boxes Φ' Ψ' :=
  Multi.boxCongr (P.pairing X Y) η θ

theorem boxesCongr_app {Φ Φ' : Multi Sh₁ X} (η : Φ ≅ Φ') {Ψ Ψ' : Multi Sh₂ Y} (θ : Ψ ≅ Ψ')
    (i : Sh₁.I) (j : Sh₂.I) :
    (P.boxesCongr η θ).hom.nat.app (i, j) = P.pureHom (η.hom.nat.app i) (θ.hom.nat.app j) :=
  Multi.boxCongr_app _ η θ i j

/-- A box of pullbacks is a pullback of the box. -/
def boxesReindex (r₁ : ShapeMap Sh₁ Sh₁') (r₂ : ShapeMap Sh₂ Sh₂') (Φ : Multi Sh₁' X)
    (Ψ : Multi Sh₂' Y) :
    P.boxes (Φ.reindex r₁) (Ψ.reindex r₂) ≅ (P.boxes Φ Ψ).reindex (r₁.prodMap r₂) :=
  Multi.boxReindex _ r₁ r₂ Φ Ψ

theorem boxesReindex_app (r₁ : ShapeMap Sh₁ Sh₁') (r₂ : ShapeMap Sh₂ Sh₂') (Φ : Multi Sh₁' X)
    (Ψ : Multi Sh₂' Y) (i : (Sh₁.prod Sh₂).I) :
    (P.boxesReindex r₁ r₂ Φ Ψ).hom.nat.app i = 𝟙 _ := rfl

theorem isDense_boxes {Φ : Multi Sh₁ X} (hΦ : Φ.IsDense) {Ψ : Multi Sh₂ Y} (hΨ : Ψ.IsDense) :
    (P.boxes Φ Ψ).IsDense :=
  Multi.isDense_box (P.isUniversal X Y).crossed (P.isUniversal X Y).dense hΦ hΨ

theorem crossed_boxes (Φ : Multi Sh₁ X) (Ψ : Multi Sh₂ Y) : (P.boxes Φ Ψ).Crossed :=
  (P.isUniversal X Y).crossed.box Φ Ψ

/-- A product of module functors acts on a box factor by factor. -/
def tensorBox (F : X ⟶ X') (G : Y ⟶ Y') {Φ : Multi Sh₁ X} {Φ' : Multi Sh₁ X'}
    (η : Multi.pushObj F Φ ≅ Φ') {Ψ : Multi Sh₂ Y} {Ψ' : Multi Sh₂ Y'}
    (θ : Multi.pushObj G Ψ ≅ Ψ') :
    Multi.pushObj (P.tensorHom F G) (P.boxes Φ Ψ) ≅ P.boxes Φ' Ψ' :=
  Multi.pushBox _ _ Φ Ψ ≪≫ Multi.boxIso (P.tensorHomIso F G) Φ Ψ ≪≫ Multi.boxPush _ F G Φ Ψ ≪≫
    P.boxesCongr η θ

theorem tensorBox_app (F : X ⟶ X') (G : Y ⟶ Y') {Φ : Multi Sh₁ X} {Φ' : Multi Sh₁ X'}
    (η : Multi.pushObj F Φ ≅ Φ') {Ψ : Multi Sh₂ Y} {Ψ' : Multi Sh₂ Y'}
    (θ : Multi.pushObj G Ψ ≅ Ψ') (i : Sh₁.I) (j : Sh₂.I) :
    (P.tensorBox F G η θ).hom.nat.app (i, j) =
      (P.boxMap F G (Φ.functor.obj i) (Ψ.functor.obj j)).hom ≫
        P.pureHom (η.hom.nat.app i) (θ.hom.nat.app j) := by
  change (Multi.pushBox _ _ Φ Ψ).hom.nat.app (i, j) ≫
    (P.boxMap F G (Φ.functor.obj i) (Ψ.functor.obj j)).hom ≫ 𝟙 _ ≫
      (P.boxesCongr η θ).hom.nat.app (i, j) = _
  rw [Multi.pushBox_hom_app, boxesCongr_app]
  exact (Category.id_comp _).trans (congrArg (_ ≫ ·) (Category.id_comp _))

theorem tensorBox_refl_app (F : X ⟶ X') (G : Y ⟶ Y') (Φ : Multi Sh₁ X) (Ψ : Multi Sh₂ Y)
    (i : Sh₁.I) (j : Sh₂.I) :
    (P.tensorBox F G (Iso.refl (Multi.pushObj F Φ))
        (Iso.refl (Multi.pushObj G Ψ))).hom.nat.app (i, j) =
      (P.boxMap F G (Φ.functor.obj i) (Ψ.functor.obj j)).hom := by
  rw [tensorBox_app]
  exact (congrArg (_ ≫ ·) (P.pureHom_id (F.functor.obj (Φ.functor.obj i))
    (G.functor.obj (Ψ.functor.obj j)))).trans (Category.comp_id _)

end Products

end TensorCat.Suspension

end
