import Canon.HigherFusion.FusionTwo.EndUnit
import Canon.Lemmas.TopologicalTheories.Fusion.OppositeEnd.Tensor

/-!
# The unit of the opposite tensor product on module endofunctors

The identity module 2-functor, with the unitors of composition in exchanged roles.

* `FarTopology.Fusion.OppEnd.tensorUnit`: the unit with its unitors.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion.OppEnd

open ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (unit)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- The unit constraint of tensoring with the unit on the left is that of the tensor product. -/
theorem mapId_sectR_tensor (X : LinearModuleEnd k A) :
    (((Bicategory.Prod.sectR (unit k A) (LinearModuleEnd k A)).toPseudofunctor.comp
        (tensor k A)).mapId X).hom =
      ((tensor k A).mapId (unit k A, X)).hom := by
  change (tensor k A).map₂ (𝟙 (𝟙 (unit k A, X))) ≫ _ = _
  rw [PrelaxFunctor.map₂_id]
  exact Category.id_comp _

/-- The unit constraint of tensoring with the unit on the right is that of the tensor product. -/
theorem mapId_sectL_tensor (X : LinearModuleEnd k A) :
    (((Bicategory.Prod.sectL (LinearModuleEnd k A) (unit k A)).toPseudofunctor.comp
        (tensor k A)).mapId X).hom =
      ((tensor k A).mapId (X, unit k A)).hom := by
  change (tensor k A).map₂ (𝟙 (𝟙 (X, unit k A))) ≫ _ = _
  rw [PrelaxFunctor.map₂_id]
  exact Category.id_comp _

/-- The left unitor transformation. -/
def leftUnitorHom :
    (Bicategory.Prod.sectR (unit k A) (LinearModuleEnd k A)).toPseudofunctor.comp
        (tensor k A) ⟶
      Pseudofunctor.id (LinearModuleEnd k A) where
  app X := InducedBicategory.mkHom (rightUnitTransformation X.1)
  naturality f := InducedBicategory.isoMk (rightUnitHcompIso f.hom)
  naturality_naturality η := InducedBicategory.hom₂_ext
    (ModuleTwoFunctor.modification_ext (fun m =>
      rightUnit_natural_component (η.hom.1.as.app m)))
  naturality_id X := by
    rw [mapId_sectR_tensor]
    exact InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
      fun m => rightUnit_id_component (X.1.obj m)))
  naturality_comp f g := InducedBicategory.hom₂_ext
    (ModuleTwoFunctor.modification_ext (fun m => by
      have h := rightUnit_comp_component (f.hom.trans.app m) (g.hom.trans.app m)
      simp only [unitors_inv_equal] at h
      exact h))

/-- The right unitor transformation. -/
def rightUnitorHom :
    (Bicategory.Prod.sectL (LinearModuleEnd k A) (unit k A)).toPseudofunctor.comp
        (tensor k A) ⟶
      Pseudofunctor.id (LinearModuleEnd k A) where
  app X := InducedBicategory.mkHom (leftUnitTransformation X.1)
  naturality f := InducedBicategory.isoMk (leftUnitHcompIso f.hom)
  naturality_naturality η := InducedBicategory.hom₂_ext
    (ModuleTwoFunctor.modification_ext (fun m =>
      leftUnit_natural_component _ (η.hom.1.as.app m)))
  naturality_id X := by
    rw [mapId_sectL_tensor]
    exact InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
      fun m => leftUnit_id_component (a := m) X.1.toPseudofunctor))
  naturality_comp {X Y Z} f g := InducedBicategory.hom₂_ext
    (ModuleTwoFunctor.modification_ext (fun m => by
      have h := leftUnit_comp_component (a := m) X.1.toPseudofunctor f.hom.trans g.hom.trans
      simp only [← unitors_inv_equal] at h
      exact h))

/-- The left unitor transformation is an equivalence. -/
theorem leftUnitorHom_isEquivalence : Bicategory.IsEquivalence (leftUnitorHom k A) :=
  Pseudofunctor.StrongTrans.isEquivalence_of_app _ fun X =>
    ⟨InducedBicategory.mkHom (rightUnitTransformationInv X.1),
      ⟨InducedBicategory.isoMk (rightUnitUnitIso X.1)⟩,
      ⟨InducedBicategory.isoMk (rightUnitCounitIso X.1).symm⟩⟩

/-- The right unitor transformation is an equivalence. -/
theorem rightUnitorHom_isEquivalence : Bicategory.IsEquivalence (rightUnitorHom k A) :=
  Pseudofunctor.StrongTrans.isEquivalence_of_app _ fun X =>
    ⟨InducedBicategory.mkHom (leftUnitTransformationInv X.1),
      ⟨InducedBicategory.isoMk (leftUnitUnitIso X.1)⟩,
      ⟨InducedBicategory.isoMk (leftUnitCounitIso X.1).symm⟩⟩

/-- The identity module 2-functor as the unit of the opposite tensor product. -/
def tensorUnit : TensorUnit (tensorAssociator k A) where
  unit := unit k A
  leftUnitor := Bicategory.Equivalence.mkOfAdjointifyCounit
    (leftUnitorHom_isEquivalence k A).choose_spec.1.some
    (leftUnitorHom_isEquivalence k A).choose_spec.2.some
  rightUnitor := Bicategory.Equivalence.mkOfAdjointifyCounit
    (rightUnitorHom_isEquivalence k A).choose_spec.1.some
    (rightUnitorHom_isEquivalence k A).choose_spec.2.some

end FarTopology.Fusion.OppEnd

end
