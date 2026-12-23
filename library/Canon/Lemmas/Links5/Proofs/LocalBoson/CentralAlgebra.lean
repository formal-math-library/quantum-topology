/-
The algebra of a local boson of the proofs as the sum of its unit and the boson.
-/
import Canon.Lemmas.TensorCat.Unitary.BosonAlgebra
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.LocalBoson
import Canon.TensorCat.DrinfeldCenter

/-!
# The central algebra of a local boson in the proofs

`Canon.BosonData.centralAlgebra` is a commutative algebra of the Drinfeld centre of the category of
idempotents of free modules.  It is the direct sum of its unit and of the boson, in the centre by
`Canon.LocalModules.centre`, and the square of the boson is the unit.

## Main definitions

* `Links5.centreSquare b`: the isomorphism of the square of the boson with the unit object.

## Main results

* `Links5.isBosonSum_centralAlgebra`: the algebra is such a sum.
-/

universe v u

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory MonObj Limits

namespace Links5

section Preadditive

variable (B : Type*) [Category B] [Preadditive B] [MonoidalCategory B] [MonoidalPreadditive B]

/-- Morphisms of the Drinfeld centre are added as morphisms of the category. -/
@[instance_reducible]
noncomputable def centrePreadditive : Preadditive (Center B) :=
  inferInstanceAs (Preadditive (TensorCat.DrinfeldCenter B))

attribute [local instance] centrePreadditive in
/-- The tensor product of the Drinfeld centre is additive in each variable. -/
theorem centreMonoidalPreadditive : MonoidalPreadditive (Center B) :=
  inferInstanceAs (MonoidalPreadditive (TensorCat.DrinfeldCenter B))

end Preadditive

open Canon Canon.CentralAlgebra TensorCat

attribute [local instance] centrePreadditive centreMonoidalPreadditive

/-- The square of a boson, in its algebra. -/
theorem inr_tensor_inr_mul {Z : Type*} [Category Z] [MonoidalCategory Z] [BraidedCategory Z]
    [Preadditive Z] [HasBinaryBiproducts Z] [MonoidalPreadditive Z] (b : BosonData Z) :
    (b.inr ⊗ₘ b.inr) ≫ b.mul = b.mulIso.hom ≫ b.inl := by
  refine b.hom_ext ?_ ?_ <;> simp [Preadditive.comp_add, tensorHom_comp_tensorHom_assoc]

variable {Q : Type u} [Category.{v} Q] [MonoidalCategory Q] [BraidedCategory Q] {A : Q}
  [MonObj A] [IsCommMonObj A]

/-- The unit object among the local modules is the unit object of the centre. -/
noncomputable def centreUnitIso :
    LocalModules.centre (𝟙_ (LocalModules A)) ≅ 𝟙_ (Center (ModuleCompletion (centralOf A))) :=
  @Center.isoMk _ _ _ _ _ ⟨𝟙 (𝟙_ (ModuleCompletion (centralOf A))), fun U =>
    (congrArg (· ≫ _) (id_whiskerRight _ _)).trans ((Category.id_comp _).trans
      ((LocalModules.centre_unit_β U).symm.trans
        ((congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _)).trans
          (Category.comp_id _)).symm))⟩ (IsIso.id _)

/-- The tensor product of local modules is their tensor product in the centre. -/
noncomputable def centreTensorIso (P R : LocalModules A) :
    LocalModules.centre P ⊗ LocalModules.centre R ≅ LocalModules.centre (P ⊗ R) :=
  @Center.isoMk _ _ _ _ _ ⟨𝟙 (P.obj ⊗ R.obj), fun U =>
    (congrArg (· ≫ _) (id_whiskerRight _ _)).trans ((Category.id_comp _).trans
      ((LocalModules.centre_tensor_β P R U).symm.trans
        ((congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _)).trans
          (Category.comp_id _)).symm))⟩ (IsIso.id _)

/-- A map of local modules, in the centre. -/
noncomputable def centreMap {P R : LocalModules A} (g : P ⟶ R) :
    LocalModules.centre P ⟶ LocalModules.centre R :=
  ⟨g.hom, LocalModules.hom_comm_centre g⟩

/-- The isomorphism of the square of a local boson with the unit object, in the centre. -/
noncomputable def centreSquare (b : BosonData (LocalModules A)) :
    LocalModules.centre b.obj ⊗ LocalModules.centre b.obj ≅
      𝟙_ (Center (ModuleCompletion (centralOf A))) :=
  centreTensorIso b.obj b.obj ≪≫
    { hom := centreMap b.mulIso.hom
      inv := centreMap b.mulIso.inv
      hom_inv_id := Center.ext _ _ (congrArg (fun f => f.hom) b.mulIso.hom_inv_id)
      inv_hom_id := Center.ext _ _ (congrArg (fun f => f.hom) b.mulIso.inv_hom_id) } ≪≫
    centreUnitIso

/-- The morphism underlying the isomorphism of the square of a local boson with the unit. -/
theorem centreSquare_hom_f (b : BosonData (LocalModules A)) :
    (centreSquare b).hom.f = b.mulIso.hom.hom :=
  (Category.id_comp _).trans (Category.comp_id b.mulIso.hom.hom)

variable [Preadditive Q] [MonoidalPreadditive Q] [HasFiniteBiproducts Q]

/-- The algebra of a local boson in the proofs is the sum of its unit and the boson. -/
theorem isBosonSum_centralAlgebra (b : BosonData (LocalModules A)) :
    IsBosonSum b.centralAlgebra (centreMap b.inr) (centreMap b.fst ≫ centreUnitIso.hom)
      (centreMap b.snd) (centreSquare b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Center.ext _ _ ((Category.assoc _ _ _).symm.trans ((Category.comp_id _).trans
      (congrArg (fun f => f.hom) b.inl_fst)))
  · exact Center.ext _ _ (congrArg (fun f => f.hom) b.inr_snd)
  · exact Center.ext _ _ (congrArg (fun f => f.hom) b.inl_snd)
  · exact Center.ext _ _ ((Category.assoc _ _ _).symm.trans ((Category.comp_id _).trans
      (congrArg (fun f => f.hom) b.inr_fst)))
  · refine Center.ext _ _ (Eq.trans ?_ (congrArg (fun f => f.hom) b.total))
    change (b.fst.hom ≫ 𝟙 _) ≫ b.inl.hom + b.snd.hom ≫ b.inr.hom =
      b.fst.hom ≫ b.inl.hom + b.snd.hom ≫ b.inr.hom
    rw [Category.comp_id]
  · exact Center.ext _ _ ((congrArg (fun f => f.hom) (inr_tensor_inr_mul b)).trans
      (congrArg (· ≫ b.inl.hom) (centreSquare_hom_f b).symm))

end Links5
