/-
The Drinfeld centre of a finite tensor category acts on its bimodule categories by
2-morphisms.
-/
import Canon.Lemmas.TensorCat.ActionCounit
import Canon.Lemmas.TensorCat.CenterActionRight
import Canon.Lemmas.TensorCat.Dual.DualOpBimodule
import Canon.Lemmas.TensorCat.ModuleAdjoint.Bimodule
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.TC.Bicategory

/-!
# Central objects act on bimodule categories by bimodule functors

Let `M` be a bimodule category from `A` to `B`. An object `X` of the Drinfeld centre of `A`
gives the bimodule functor `X ⊙ₗ - : M ⥤ M`: it commutes with the left action through the
half-braiding of `X` (`TensorCat.centerAction`) and with the right action through the middle
associator. An object `Y` of the Drinfeld centre of `B` gives the bimodule functor
`- ⊙ᵣ Y : M ⥤ M` in the same way.

## Main declarations

* `TensorCat.BimoduleCategory.rightLinearActionLeft`,
  `TensorCat.BimoduleCategory.leftLinearActionRight`: acting on one side by an object
  commutes with the action on the other side, through the middle associator.
* `TensorCat.centerAction_middle`, `TensorCat.centerActionRight_middle`: the isomorphisms of
  a half-braiding are compatible with the middle associators.
* `TensorCat.FinBimodCat.actCenter M`: the functor from the Drinfeld centre of `A` to the
  category of 2-morphisms `M ⟶ M` of the 3-category of finite tensor categories, `X ↦ X ⊙ₗ -`.
* `TensorCat.FinBimodCat.actCenterRight M`: the functor from the Drinfeld centre of `B` to
  the category of 2-morphisms `M ⟶ M`, `Y ↦ - ⊙ᵣ Y`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

section Middle

variable {C D M : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [BimoduleCategory C D M]

/-- Acting on the left by an object of `C` commutes with the right action of `D`, through
the middle associator. -/
@[instance_reducible]
def BimoduleCategory.rightLinearActionLeft (c : C) : (actionLeft M c).RightLinear D :=
  rightLinearOfIso (actionLeft M c) (fun m d => BimoduleCategory.middleAssocIso c m d)
    (fun m _ _ f => BimoduleCategory.actionHomRight_middleAssocIso_hom c m f)
    (fun f d => actionHomRight_actionHomLeft_comp_middleAssocIso_hom c f d)
    (fun m d d' => BimoduleCategory.pentagon_right c m d d')
    (fun m => (BimoduleCategory.triangle_right c m).symm)

/-- Acting on the right by an object of `D` commutes with the left action of `C`, through
the inverse of the middle associator. -/
@[instance_reducible]
def BimoduleCategory.leftLinearActionRight (d : D) : (actionRight M d).LeftLinear C :=
  leftLinearOfIso (actionRight M d) (fun c m => (BimoduleCategory.middleAssocIso c m d).symm)
    (fun f m => BimoduleCategory.actionHomLeft_middleAssocIso_inv f m d)
    (fun c _ _ g => BimoduleCategory.actionHomRight_middleAssocIso_inv c g d)
    (fun c c' m => by
      have h := BimoduleCategory.pentagon_left c c' m d
      change (BimoduleCategory.middleAssocIso (c ⊗ c') m d).inv ≫ (αₗ c c' m).hom ⊵ᵣ d =
        (αₗ c c' (m ⊙ᵣ d)).hom ≫ c ⊴ₗ (BimoduleCategory.middleAssocIso c' m d).inv ≫
          (BimoduleCategory.middleAssocIso c (c' ⊙ₗ m) d).inv
      rw [Iso.inv_comp_eq, ← reassoc_of% h]
      simp)
    (fun m => by
      have h := BimoduleCategory.triangle_left (C := C) m d
      change (λₗ (m ⊙ᵣ d)).hom =
        (BimoduleCategory.middleAssocIso (𝟙_ C) m d).inv ≫ (λₗ m).hom ⊵ᵣ d
      rw [← h, Iso.inv_hom_id_assoc])

/-- The isomorphism of the half-braiding of a central object of `C` is compatible with the
middle associators. -/
theorem centerAction_middle (Z : Center C) (c : C) (m : M) (d : D) :
    Z.1 ⊴ₗ (BimoduleCategory.middleAssocIso c m d).hom ≫ (centerAction Z c (m ⊙ᵣ d)).inv ≫
        c ⊴ₗ (BimoduleCategory.middleAssocIso Z.1 m d).inv =
      (BimoduleCategory.middleAssocIso Z.1 (c ⊙ₗ m) d).inv ≫ (centerAction Z c m).inv ⊵ᵣ d ≫
        (BimoduleCategory.middleAssocIso c (Z.1 ⊙ₗ m) d).hom := by
  have h₁ := BimoduleCategory.pentagon_left Z.1 c m d
  have h₂ := BimoduleCategory.pentagon_left c Z.1 m d
  have h₃ := BimoduleCategory.actionHomLeft_middleAssocIso_hom (Z.2.β c).hom m d
  have e₁ : (BimoduleCategory.middleAssocIso Z.1 (c ⊙ₗ m) d).inv ≫ (αₗ Z.1 c m).inv ⊵ᵣ d =
      Z.1 ⊴ₗ (BimoduleCategory.middleAssocIso c m d).hom ≫ (αₗ Z.1 c (m ⊙ᵣ d)).inv ≫
        (BimoduleCategory.middleAssocIso (Z.1 ⊗ c) m d).inv := by
    rw [Iso.inv_comp_eq, ← cancel_epi ((αₗ Z.1 c m).hom ⊵ᵣ d),
      MonoidalRightAction.hom_inv_actionHomLeft, reassoc_of% h₁]
    simp
  have e₂ : (αₗ c Z.1 m).hom ⊵ᵣ d ≫ (BimoduleCategory.middleAssocIso c (Z.1 ⊙ₗ m) d).hom =
      (BimoduleCategory.middleAssocIso (c ⊗ Z.1) m d).hom ≫ (αₗ c Z.1 (m ⊙ᵣ d)).hom ≫
        c ⊴ₗ (BimoduleCategory.middleAssocIso Z.1 m d).inv := by
    rw [← reassoc_of% h₂]
    simp
  rw [centerAction_inv, centerAction_inv]
  simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
  rw [reassoc_of% e₁, e₂, reassoc_of% h₃]
  simp

/-- The isomorphism of the half-braiding of a central object of `D`, for the right action, is
compatible with the middle associators. -/
theorem centerActionRight_middle (Z : Center D) (c : C) (m : M) (d : D) :
    (BimoduleCategory.middleAssocIso c m d).hom ⊵ᵣ Z.1 ≫
        (BimoduleCategory.middleAssocIso c (m ⊙ᵣ d) Z.1).hom ≫
          c ⊴ₗ (centerActionRight Z m d).inv =
      (centerActionRight Z (c ⊙ₗ m) d).inv ≫ (BimoduleCategory.middleAssocIso c m Z.1).hom ⊵ᵣ d ≫
        (BimoduleCategory.middleAssocIso c (m ⊙ᵣ Z.1) d).hom := by
  have h₁ := BimoduleCategory.pentagon_right c m d Z.1
  have h₂ := BimoduleCategory.pentagon_right c m Z.1 d
  have h₃ := BimoduleCategory.actionHomRight_middleAssocIso_hom c m (Z.2.β d).inv
  have e₁ : (BimoduleCategory.middleAssocIso c m d).hom ⊵ᵣ Z.1 ≫
      (BimoduleCategory.middleAssocIso c (m ⊙ᵣ d) Z.1).hom ≫ c ⊴ₗ (αᵣ m d Z.1).inv =
        (αᵣ (c ⊙ₗ m) d Z.1).inv ≫ (BimoduleCategory.middleAssocIso c m (d ⊗ Z.1)).hom := by
    rw [Iso.eq_inv_comp, ← reassoc_of% h₁]
    simp
  rw [centerActionRight_inv, centerActionRight_inv]
  simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  rw [reassoc_of% e₁, ← reassoc_of% h₃, h₂]

end Middle

namespace FinBimodCat

variable {k : Type w} [Field k] {A B : FinTensorCat.{w, v, u} k} (M : FinBimodCat k A B)

/-- The 2-morphism `Z ⊙ₗ - : M ⟶ M` of the 3-category of finite tensor categories given by a
central object `Z` of `A`, for a bimodule category `M` from `A` to `B`: it commutes with the
left action through the half-braiding of `Z` and with the right action through the middle
associator. -/
def actCenterObj (Z : Center A.carrier) : M ⟶ M where
  toFunctor := actionLeft M.carrier Z.1
  leftLinear := leftLinearOfIso _ (fun c m => centerAction Z c m)
    (fun f m => centerAction_naturality_left Z f m)
    (fun c _ _ f => centerAction_naturality_right Z c f)
    (fun c c' m => centerAction_associativity Z c c' m)
    (fun m => centerAction_unitality Z m)
  rightLinear := BimoduleCategory.rightLinearActionLeft Z.1
  isRightExactLinear := M.leftAction_bilinear.1 Z.1
  middle c m d := centerAction_middle Z c m d

/-- The 3-morphism `Z ⊙ₗ - ⟶ Z' ⊙ₗ -` given by a morphism `f : Z ⟶ Z'` of central objects of
`A`, with components `f ⊵ₗ m`. -/
def actCenterMap {Z Z' : Center A.carrier} (f : Z ⟶ Z') :
    M.actCenterObj Z ⟶ M.actCenterObj Z' :=
  ⟨(MonoidalLeftAction.curriedAction A.carrier M.carrier).map f.f, fun c m => by
    change (centerAction Z c m).inv ≫ c ⊴ₗ (f.f ⊵ₗ m) =
      f.f ⊵ₗ (c ⊙ₗ m) ≫ (centerAction Z' c m).inv
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact centerAction_naturality_middle c f m, fun m d =>
    (BimoduleCategory.actionHomLeft_middleAssocIso_inv f.f m d).symm⟩

/-- The functor from the Drinfeld centre of `A` to the category of 2-morphisms `M ⟶ M` of
the 3-category of finite tensor categories, for a bimodule category `M` from `A` to `B`: an
object `X` of the centre goes to `X ⊙ₗ -` and a morphism `f` to the 3-morphism with
components `f ⊵ₗ m`. -/
def actCenter : DrinfeldCenter A.carrier ⥤ (M ⟶ M) where
  obj X := M.actCenterObj X
  map f := M.actCenterMap f
  map_id X := by
    apply BimoduleFunctor.hom_ext
    exact (MonoidalLeftAction.curriedAction A.carrier M.carrier).map_id _
  map_comp f g := by
    apply BimoduleFunctor.hom_ext
    exact (MonoidalLeftAction.curriedAction A.carrier M.carrier).map_comp _ _

/-- The 2-morphism of a central object `X` commutes with the left action through the
half-braiding of `X`. -/
theorem δₗ_actCenter (X : DrinfeldCenter A.carrier) (c : A.carrier) (m : M.carrier) :
    δₗ (M.actCenter.obj X).toFunctor c m =
      (αₗ ((DrinfeldCenter.forget A.carrier).obj X) c m).inv ≫
        (DrinfeldCenter.halfBraiding X c).hom ⊵ₗ m ≫
          (αₗ c ((DrinfeldCenter.forget A.carrier).obj X) m).hom :=
  rfl

/-- The 2-morphism of a central object `X` commutes with the right action through the
middle associator. -/
theorem δᵣ_actCenter (X : DrinfeldCenter A.carrier) (m : M.carrier) (d : B.carrier) :
    δᵣ (M.actCenter.obj X).toFunctor m d =
      (BimoduleCategory.middleAssocIso ((DrinfeldCenter.forget A.carrier).obj X) m d).inv :=
  rfl

/-- The 2-morphism `- ⊙ᵣ Z : M ⟶ M` of the 3-category of finite tensor categories given by a
central object `Z` of `B`, for a bimodule category `M` from `A` to `B`: it commutes with the
right action through the half-braiding of `Z` and with the left action through the middle
associator. -/
def actCenterRightObj (Z : Center B.carrier) : M ⟶ M where
  toFunctor := actionRight M.carrier Z.1
  leftLinear := BimoduleCategory.leftLinearActionRight Z.1
  rightLinear := centerRightLinear Z
  isRightExactLinear := M.rightAction_bilinear.1 Z.1
  middle c m d := centerActionRight_middle Z c m d

/-- The 3-morphism `- ⊙ᵣ Z ⟶ - ⊙ᵣ Z'` given by a morphism `f : Z ⟶ Z'` of central objects of
`B`, with components `m ⊴ᵣ f`. -/
def actCenterRightMap {Z Z' : Center B.carrier} (f : Z ⟶ Z') :
    M.actCenterRightObj Z ⟶ M.actCenterRightObj Z' :=
  ⟨(MonoidalRightAction.curriedAction B.carrier M.carrier).map f.f, fun c m =>
    (BimoduleCategory.actionHomRight_middleAssocIso_hom c m f.f).symm, fun m d => by
    change (centerActionRight Z m d).inv ≫ (m ⊴ᵣ f.f) ⊵ᵣ d =
      (m ⊙ᵣ d) ⊴ᵣ f.f ≫ (centerActionRight Z' m d).inv
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact centerActionRight_naturality_middle m f d⟩

/-- The functor from the Drinfeld centre of `B` to the category of 2-morphisms `M ⟶ M` of
the 3-category of finite tensor categories, for a bimodule category `M` from `A` to `B`: an
object `Y` of the centre goes to `- ⊙ᵣ Y` and a morphism `f` to the 3-morphism with
components `m ⊴ᵣ f`. -/
def actCenterRight : DrinfeldCenter B.carrier ⥤ (M ⟶ M) where
  obj Y := M.actCenterRightObj Y
  map f := M.actCenterRightMap f
  map_id Y := by
    apply BimoduleFunctor.hom_ext
    exact (MonoidalRightAction.curriedAction B.carrier M.carrier).map_id _
  map_comp f g := by
    apply BimoduleFunctor.hom_ext
    exact (MonoidalRightAction.curriedAction B.carrier M.carrier).map_comp _ _

/-- The 2-morphism of a central object `Y` of `B` commutes with the left action through the
middle associator. -/
theorem δₗ_actCenterRight (Y : DrinfeldCenter B.carrier) (c : A.carrier) (m : M.carrier) :
    δₗ (M.actCenterRight.obj Y).toFunctor c m =
      (BimoduleCategory.middleAssocIso c m ((DrinfeldCenter.forget B.carrier).obj Y)).hom :=
  rfl

/-- The 2-morphism of a central object `Y` of `B` commutes with the right action through
the inverse of the half-braiding of `Y`. -/
theorem δᵣ_actCenterRight (Y : DrinfeldCenter B.carrier) (m : M.carrier) (d : B.carrier) :
    δᵣ (M.actCenterRight.obj Y).toFunctor m d =
      (αᵣ m d ((DrinfeldCenter.forget B.carrier).obj Y)).inv ≫
        m ⊴ᵣ (DrinfeldCenter.halfBraiding Y d).inv ≫
          (αᵣ m ((DrinfeldCenter.forget B.carrier).obj Y) d).hom :=
  rfl

end FinBimodCat

end TensorCat
