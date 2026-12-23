/-
Monoidal functors to a dual category over a given functor of centres.
-/
import Canon.Lemmas.TensorCat.DoubleCentralizer.CenterFunctor
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Criterion
import Canon.Lemmas.TensorCat.MoritaCentre.ModFunctor.Endo

/-!
# Realisations of a functor of centres

Let `Ψ : Z(D) ⥤ Z(A)` be a braided functor and `M` a module category over `A`. A monoidal
functor `F : D ⥤ (ModuleEnd k A M)ᴹᵒᵖ` *realises* `Ψ` when, monoidally and compatibly with the
half-braidings, the value at a central object `Y` is the action of `Ψ Y`.

* `TensorCat.KongZheng.centreAct k A M`: the action of the centre, into the dual category;
* `TensorCat.KongZheng.Realization k Ψ F`: the isomorphism `Ψ Y ⊙ - ≅ F Y` with these
  properties, and its components `TensorCat.KongZheng.Realization.app` with the equations they
  satisfy.
-/

universe w v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear Functor.OplaxLeftLinear

noncomputable section

namespace TensorCat.KongZheng

open DrinfeldCenter (forget halfBraiding)
open ModFunctor (toCenter)

variable (k : Type w) [Field k] (A : Type u₁) [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] (M : Type u₃) [Category.{v₃} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [ActionLinear k A M]
  [∀ X : A, PreservesFiniteColimits (actionLeft M X)]

/-- The action of the objects of the Drinfeld centre, as a functor to the dual category with
the reversed tensor product. -/
def centreAct : DrinfeldCenter A ⥤ (ModuleEnd k A M)ᴹᵒᵖ :=
  DoubleCentralizer.toModuleEndMop k A M

instance : (centreAct k A M).Monoidal :=
  inferInstanceAs (DoubleCentralizer.toModuleEndMop k A M).Monoidal

variable {A M}

/-- The central object of the dual category given by a central object of `A`. -/
def centreObj (Z : DrinfeldCenter A) : DrinfeldCenter (ModuleEnd k A M)ᴹᵒᵖ :=
  (DoubleCentralizer.centerFunctor k A M).obj (toCenter Z)

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  (Ψ : DrinfeldCenter D ⥤ DrinfeldCenter A) [Ψ.Braided]
  (F : D ⥤ (ModuleEnd k A M)ᴹᵒᵖ) [F.Monoidal]

/-- The components of the monoidal structure of the action of the values of `Ψ`. -/
theorem natTrans_μ_act_app (Y Y' : DrinfeldCenter D) (n : M) :
    (ModuleEnd.natTrans (μ (Ψ ⋙ centreAct k A M) Y Y').unmop).app n =
      (αₗ ((forget A).obj (Ψ.obj Y')) ((forget A).obj (Ψ.obj Y)) n).inv ≫
        (halfBraiding (Ψ.obj Y') ((forget A).obj (Ψ.obj Y))).hom ⊵ₗ n ≫
          (forget A).map (μ Ψ Y Y') ⊵ₗ n := by
  change ((αₗ ((forget A).obj (Ψ.obj Y')) ((forget A).obj (Ψ.obj Y)) n).inv ≫
    (halfBraiding (Ψ.obj Y') ((forget A).obj (Ψ.obj Y))).hom ⊵ₗ n) ≫
      (forget A).map (μ Ψ Y Y') ⊵ₗ n = _
  exact Category.assoc _ _ _

/-- The components of the unit of the action of the values of `Ψ`. -/
theorem natTrans_ε_act_app (n : M) :
    (ModuleEnd.natTrans (ε (Ψ ⋙ centreAct k A M)).unmop).app n =
      (λₗ n).inv ≫ (forget A).map (ε Ψ) ⊵ₗ n := by
  change (ModuleEnd.natTrans (ε (DoubleCentralizer.toModuleEndMop k A M)).unmop).app n ≫ _ = _
  rw [DoubleCentralizer.natTrans_ε_toModuleEndMop_app]
  rfl

/-- A monoidal isomorphism between the action of the values of `Ψ` and the values of `F` at the
underlying objects, carrying the half-braiding of the action to the image under `F` of the
half-braiding. -/
structure Realization where
  /-- The isomorphism. -/
  iso : Ψ ⋙ centreAct k A M ≅ forget D ⋙ F
  isMonoidal : NatTrans.IsMonoidal iso.hom
  comp_halfBraiding : ∀ (Y : DrinfeldCenter D) (d : D),
    iso.hom.app Y ▷ F.obj d ≫ μ F ((forget D).obj Y) d ≫ F.map (halfBraiding Y d).hom =
      (halfBraiding (centreObj k (Ψ.obj Y)) (F.obj d)).hom ≫ F.obj d ◁ iso.hom.app Y ≫
        μ F d ((forget D).obj Y)

namespace Realization

variable {k Ψ F} (θ : Realization k Ψ F)

/-- The component at an object `n` of the isomorphism at a central object `Y`. -/
def app (Y : DrinfeldCenter D) (n : M) :
    (forget A).obj (Ψ.obj Y) ⊙ₗ n ≅ (F.obj ((forget D).obj Y)).unmop.toFunctor.obj n where
  hom := (ModuleEnd.natTrans (θ.iso.hom.app Y).unmop).app n
  inv := (ModuleEnd.natTrans (θ.iso.inv.app Y).unmop).app n
  hom_inv_id := congrArg (fun g => (ModuleEnd.natTrans (Quiver.Hom.unmop g)).app n)
    (θ.iso.hom_inv_id_app Y)
  inv_hom_id := congrArg (fun g => (ModuleEnd.natTrans (Quiver.Hom.unmop g)).app n)
    (θ.iso.inv_hom_id_app Y)

/-- The components are natural in the object. -/
@[reassoc]
theorem app_naturality (Y : DrinfeldCenter D) {n n' : M} (f : n ⟶ n') :
    (forget A).obj (Ψ.obj Y) ⊴ₗ f ≫ (θ.app Y n').hom =
      (θ.app Y n).hom ≫ (F.obj ((forget D).obj Y)).unmop.toFunctor.map f :=
  (ModuleEnd.natTrans (θ.iso.hom.app Y).unmop).naturality f

/-- The components are natural in the central object. -/
@[reassoc]
theorem app_naturality_centre {Y Y' : DrinfeldCenter D} (f : Y ⟶ Y') (n : M) :
    (forget A).map (Ψ.map f) ⊵ₗ n ≫ (θ.app Y' n).hom =
      (θ.app Y n).hom ≫ (ModuleEnd.natTrans (F.map ((forget D).map f)).unmop).app n :=
  congrArg (fun g => (ModuleEnd.natTrans (Quiver.Hom.unmop g)).app n) (θ.iso.hom.naturality f)

/-- The components at a product of central objects. -/
theorem app_tensor (Y Y' : DrinfeldCenter D) (n : M) :
    (αₗ ((forget A).obj (Ψ.obj Y')) ((forget A).obj (Ψ.obj Y)) n).inv ≫
        (halfBraiding (Ψ.obj Y') ((forget A).obj (Ψ.obj Y))).hom ⊵ₗ n ≫
          (forget A).map (μ Ψ Y Y') ⊵ₗ n ≫ (θ.app (Y ⊗ Y') n).hom =
      (θ.app Y' ((forget A).obj (Ψ.obj Y) ⊙ₗ n)).hom ≫
        (F.obj ((forget D).obj Y')).unmop.toFunctor.map (θ.app Y n).hom ≫
          (ModuleEnd.natTrans (μ F ((forget D).obj Y) ((forget D).obj Y')).unmop).app n := by
  have := θ.isMonoidal
  have h := congrArg (fun g => (ModuleEnd.natTrans (Quiver.Hom.unmop g)).app n)
    (NatTrans.IsMonoidal.tensor (τ := θ.iso.hom) Y Y')
  refine Eq.trans ?_ (h.trans ?_)
  · refine Eq.trans ?_ (congrArg (· ≫ _) (natTrans_μ_act_app k Ψ Y Y' n).symm)
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
  · change ((θ.app Y' _).hom ≫ (F.obj ((forget D).obj Y')).unmop.toFunctor.map (θ.app Y n).hom) ≫
      (ModuleEnd.natTrans (μ F ((forget D).obj Y) ((forget D).obj Y') ≫ F.map (𝟙 _)).unmop).app n =
        _
    rw [F.map_id, Category.comp_id]
    exact Category.assoc _ _ _

/-- The component at the unit. -/
theorem app_unit (n : M) :
    (λₗ[A] n).inv ≫ (forget A).map (ε Ψ) ⊵ₗ n ≫ (θ.app (𝟙_ (DrinfeldCenter D)) n).hom =
      (ModuleEnd.natTrans (ε F).unmop).app n := by
  have := θ.isMonoidal
  have h := congrArg (fun g => (ModuleEnd.natTrans (Quiver.Hom.unmop g)).app n)
    (NatTrans.IsMonoidal.unit (τ := θ.iso.hom))
  refine Eq.trans ?_ (h.trans ?_)
  · refine Eq.trans ?_ (congrArg (· ≫ _) (natTrans_ε_act_app k Ψ n).symm)
    exact (Category.assoc _ _ _).symm
  · change (ModuleEnd.natTrans (ε F ≫ F.map (𝟙 _)).unmop).app n = _
    rw [F.map_id, Category.comp_id]

include θ in
/-- A realisation of an essentially surjective functor is compatible with the centres, if every
central object of the dual category is the action of one of `A`. -/
theorem isCentreCompatible [Ψ.EssSurj] [(DoubleCentralizer.centerFunctor k A M).EssSurj] :
    IsCentreCompatible F where
  exists_lift Y := ⟨centreObj k (Ψ.obj Y), θ.iso.app Y, θ.comp_halfBraiding Y⟩
  exists_iso W := by
    let Φ := DoubleCentralizer.centerFunctor k A M
    let Z : DrinfeldCenter A := Φ.objPreimage (toCenter W)
    let e₁ : centreObj k Z ≅ W := Φ.objObjPreimageIso (toCenter W)
    let e₂ := (centreAct k A M).mapIso (Ψ.objObjPreimageIso Z)
    exact ⟨Ψ.objPreimage Z,
      ⟨(DrinfeldCenter.forget _).mapIso e₁.symm ≪≫ e₂.symm ≪≫ θ.iso.app (Ψ.objPreimage Z)⟩⟩

end Realization

end TensorCat.KongZheng
