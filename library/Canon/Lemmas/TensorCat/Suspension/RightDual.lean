/-
Right duals of module categories.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.DualPair
import Canon.Lemmas.Bicategory.Monoidal.CuspExchange
import Canon.Lemmas.TensorCat.Suspension.DualEval
import Canon.Lemmas.TensorCat.Suspension.DualSection
import Canon.Lemmas.TensorCat.Suspension.TwoUnitors

/-!
# Right duals of module categories

In the monoidal bicategory of the chosen products the category `Y` of module functors from `X` to
the regular module category, with evaluation, is a right dual of `X`. The coevaluation is the
orbit of an object whose slice is the identity, so the left cusp is the identity; the right one
follows as evaluation detects the identity.

## Main results

* `TensorCat.Suspension.Products.leftCuspPathIso`: the left cusp composite of an orbit is a slice.
* `TensorCat.Suspension.Products.exists_rightDual_of_generator`: the right dual.
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory MonoidalRightAction
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans MonoidalRightAction

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace TensorCat.Suspension

open SemisimpleModuleCat

variable {k : Type w} [Field k] {A : Type (max u v)} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [IsFiniteAbelian k A]
  [IsSemisimple A] [BraidedCategory A]

namespace Products

variable (P : Products.{w, v, max u v} k A) {X Y : SemisimpleModuleCat.{v, max u v} k A}

/-- The inverse right unitor of the monoidal bicategory is `x ↦ x ⊠ 1`. -/
def rInvIso : P.monoidalBicategory.rInv X ≅ P.rightInvHom X :=
  let c : P.rightInvHom X ≫ P.rightHom X ≅ 𝟙 X := Multi.isDense_leafProbe.liftIso
    (Multi.pushComp _ _ _ ≪≫ Multi.pushIso (P.rightHom X) (Multi.toHomIso (P.probeRightUnit X)) ≪≫
      P.rightHomIso X ≪≫ (Multi.pushId _).symm)
  (Bicategory.leftUnitor _).symm ≪≫ whiskerRightIso c.symm (P.monoidalBicategory.rInv X) ≪≫
    Bicategory.associator _ _ _ ≪≫
    whiskerLeftIso (P.rightInvHom X) (P.monoidalBicategory.rHomInvId X) ≪≫
    Bicategory.rightUnitor _

/-- `x ↦ x ⊠ 1` and then a coevaluation is the slice of the pairing at the image of the unit. -/
def rightInvTensorIso (c : regular k A ⟶ Y) {W : Y.carrier}
    (i : c.functor.obj (𝟙_ A) ≅ W) :
    Multi.pushObj (P.rightInvHom X ≫ P.tensorHom (𝟙 X) c) (Multi.leafProbe X) ≅
      (P.pairing X Y).left W :=
  Multi.pushComp _ _ _ ≪≫
    Multi.pushIso (P.tensorHom (𝟙 X) c) (Multi.toHomIso (P.probeRightUnit X)) ≪≫
    Multi.pushLeft _ _ _ ≪≫ Multi.leftIso (P.tensorHomIso (𝟙 X) c) (𝟙_ A) ≪≫
    Multi.leftReindex _ _ _ _ ≪≫ Multi.leafReindexId _ ≪≫
    { hom := Multi.leftMap _ i.hom
      inv := Multi.leftMap _ i.inv
      hom_inv_id := Multi.hom_ext fun x =>
        ((P.pairing X Y).right x).functor.mapIso i |>.hom_inv_id
      inv_hom_id := Multi.hom_ext fun x =>
        ((P.pairing X Y).right x).functor.mapIso i |>.inv_hom_id }

/-- The part of the left cusp path after the coevaluation. -/
abbrev cuspEnd (ev : P.obj X Y ⟶ regular k A) : P.obj X (P.obj Y X) ⟶ X :=
  P.monoidalBicategory.assocInvApp X Y X ≫ P.tensorHom ev (𝟙 X) ≫ P.leftHom X

/-- The left cusp composite of an orbit is a slice. -/
def leftCuspPathIso (ev : P.obj X Y ⟶ regular k A) (W : (P.obj Y X).carrier) :
    P.monoidalBicategory.leftCuspPath ev (orbit (P.obj Y X) W) ≅
      Multi.toHom ((Multi.pushObj (P.cuspEnd ev) (P.pairing X (P.obj Y X))).left W) :=
  whiskerRightIso P.rInvIso _ ≪≫ (Bicategory.associator _ _ _).symm ≪≫
    Multi.isDense_leafProbe.liftIso (Multi.pushComp _ _ _ ≪≫
      Multi.pushIso (P.cuspEnd ev) (P.rightInvTensorIso (orbit (P.obj Y X) W) (ρᵣ W)) ≪≫
      Multi.pushLeft _ _ _ ≪≫ (Multi.toHomIso _).symm)

/-- The trilinear functor under the left cusp path. -/
def cuspEndBox (ev : P.obj X Y ⟶ regular k A) {q : Pairing X Y (regular k A)}
    (i : Multi.pushObj ev (P.pairing X Y) ≅ q) :
    ((Multi.pushObj (P.cuspEnd ev) (P.pairing X (P.obj Y X))).box (Multi.leafProbe X)
        (P.boxes (Multi.leafProbe Y) (Multi.leafProbe X))).reindex (ShapeMap.reassoc _ _ _) ≅
      (leftAct X).box q (Multi.leafProbe X) :=
  Multi.reindexIso _ (Multi.pushBox _ _ _ _).symm ≪≫ (Multi.pushReindex _ _ _).symm ≪≫
    Multi.pushIso _ (P.assocHomIso X Y X).symm ≪≫ (Multi.pushComp _ _ _).symm ≪≫
    ((P.probe₃ X Y X).restrict X).mapIso ((Bicategory.associator _ _ _).symm ≪≫
      whiskerRightIso (P.monoidalBicategory.assocHomInvId X Y X) _ ≪≫
      Bicategory.leftUnitor _) ≪≫
    Multi.pushComp _ _ _ ≪≫
    Multi.pushIso (P.leftHom X) (P.tensorBox ev (𝟙 X)
      (Multi.pushBox _ _ _ _ ≪≫ Multi.boxIso i _ _ ≪≫ Multi.boxLeaf q)
      (Multi.pushId (Multi.leafProbe X))) ≪≫
    Multi.pushBox _ _ _ _ ≪≫
    Multi.boxIso (leftActIso ((P.isUniversal _ X).crossed.pushObj (P.leftHom X))
      ((Multi.pushRight _ _ _).symm ≪≫ P.leftHomIso X)) q (Multi.leafProbe X)

/-- **A right dual of a module category with a generator.** -/
theorem exists_rightDual_of_generator {x₀ : X.carrier} (hx : IsGenerator x₀)
    (hs : Linear.IsFiniteSemisimple k (X ⟶ regular k A))
    (hX : Linear.IsFiniteSemisimple k (X ⟶ X)) (ha : ∀ g : regular k A ⟶ X, HasAdjoints g) :
    ∃ D : P.monoidalBicategory.DualPair, D.left = X := by
  obtain ⟨ev, ⟨i⟩⟩ := (P.isUniversal X (HomAt.module X (regular k A) x₀ hx hs)).lifts
    (HomAt.eval hx hs) (HomAt.eval_crossed hx hs)
  obtain ⟨W, ⟨eW⟩⟩ := exists_slice_iso_id (P.cuspEndBox ev i) hX ha
  let α := P.leftCuspPathIso ev W ≪≫ eW
  obtain ⟨β⟩ := P.monoidalBicategory.nonempty_rightCusp_iso ev (orbit _ W)
    P.monoidalBicategory.unitorComparison α fun G ⟨j⟩ => HomAt.nonempty_iso_id G
      (Multi.reindexIso _ i.symm ≪≫ (Multi.pushReindex _ _ _).symm ≪≫
        Multi.pushIso ev (P.tensorHomIso (𝟙 X) G).symm ≪≫ (Multi.pushComp _ _ _).symm ≪≫
        ((P.pairing X _).restrict (regular k A)).mapIso j ≪≫ i)
  exact ⟨⟨X, _, ev, orbit _ W, α, β⟩, rfl⟩

end Products

end TensorCat.Suspension

end
