/-
Adjoint functors are dual objects of the dual category of a module category.
-/
import Canon.Lemmas.TensorCat.ModuleAdjoint.LeftAdjointLeft
import Canon.Lemmas.TensorCat.ModuleAdjoint.RightAdjointLeft
import Canon.TensorCat.ModuleEnd
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Adjoints of module endofunctors are their duals

In the dual category of a module category `M` over `C`, the tensor product is composition of
functors, so an exact pairing is an adjunction whose unit and counit are morphisms of module
endofunctors.

* `TensorCat.ModuleEnd.exactPairingOfAdjunction`: an adjunction `F ⊣ G` between the functors
  under two module endofunctors, whose unit `𝟙 ⟶ G ⊗ F` and counit `F ⊗ G ⟶ 𝟙` are morphisms
  of module endofunctors, is an exact pairing of `G` and `F`.
* `TensorCat.ModuleEnd.rightAdjoint`, `TensorCat.ModuleEnd.exactPairingRightAdjoint`: when the
  objects of `C` have right duals, a right exact right adjoint of the functor under a module
  endofunctor `F` is a module endofunctor, with the module structure that the adjunction
  gives it, and it is paired with `F` by the unit and the counit of the adjunction.
* `TensorCat.ModuleEnd.leftAdjoint`, `TensorCat.ModuleEnd.exactPairingLeftAdjoint`: the same
  for a left adjoint, when the objects of `C` have left duals.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

universe w v₁ u₁ v₂ u₂

section Functors

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M] {F G : M ⥤ M} (adj : F ⊣ G)

/-- The unit of an adjunction `F ⊣ G` commutes with the module structures of the identity
functor and of `F ⋙ G`, where `G` has the module structure of a right adjoint. -/
theorem actionHomRight_unit_rightAdjoint [F.LeftLinear C] [RightRigidCategory C] (c : C)
    (m : M) :
    letI := rightAdjointLeftLinear (C := C) adj
    c ⊴ₗ adj.unit.app m = adj.unit.app (c ⊙ₗ m) ≫ G.map (δₗ F c m) ≫ δₗ G c (F.obj m) := by
  let _ := rightAdjointLeftLinear (C := C) adj
  have h := unit_comp_map_δₗ adj c m
  have h2 : rightAdjointμₗ adj c (F.obj m) ≫ δₗ G c (F.obj m) = 𝟙 _ := μₗ_comp_δₗ G c (F.obj m)
  dsimp only [Functor.id_obj, Functor.comp_obj] at h ⊢
  rw [reassoc_of% h, h2, Category.comp_id]

/-- The counit of an adjunction `F ⊣ G` commutes with the module structures of `G ⋙ F` and of
the identity functor, where `G` has the module structure of a right adjoint. -/
theorem map_δₗ_rightAdjoint_comp_counit [F.LeftLinear C] [RightRigidCategory C] (c : C)
    (m : M) :
    letI := rightAdjointLeftLinear (C := C) adj
    F.map (δₗ G c m) ≫ δₗ F c (G.obj m) ≫ c ⊴ₗ adj.counit.app m = adj.counit.app (c ⊙ₗ m) := by
  let _ := rightAdjointLeftLinear (C := C) adj
  have h := map_rightAdjointμₗ_comp_counit adj c m
  have h2 : δₗ G c m ≫ rightAdjointμₗ adj c m = 𝟙 _ := δₗ_comp_μₗ G c m
  dsimp only [Functor.id_obj, Functor.comp_obj] at h ⊢
  rw [← h, ← F.map_comp_assoc, h2, F.map_id, Category.id_comp]

/-- The unit of an adjunction `F ⊣ G` commutes with the module structures of the identity
functor and of `F ⋙ G`, where `F` has the module structure of a left adjoint. -/
theorem actionHomRight_unit_leftAdjoint [G.LeftLinear C] [LeftRigidCategory C] (c : C)
    (m : M) :
    letI := leftAdjointLeftLinear (C := C) adj
    c ⊴ₗ adj.unit.app m = adj.unit.app (c ⊙ₗ m) ≫ G.map (δₗ F c m) ≫ δₗ G c (F.obj m) := by
  let _ := leftAdjointLeftLinear (C := C) adj
  have h := unit_comp_map_leftAdjointδₗ adj c m
  have h2 : δₗ F c m = leftAdjointδₗ adj c m := rfl
  dsimp only [Functor.id_obj, Functor.comp_obj] at h ⊢
  rw [h2, reassoc_of% h, μₗ_comp_δₗ, Category.comp_id]

/-- The counit of an adjunction `F ⊣ G` commutes with the module structures of `G ⋙ F` and of
the identity functor, where `F` has the module structure of a left adjoint. -/
theorem map_δₗ_leftAdjoint_comp_counit [G.LeftLinear C] [LeftRigidCategory C] (c : C)
    (m : M) :
    letI := leftAdjointLeftLinear (C := C) adj
    F.map (δₗ G c m) ≫ δₗ F c (G.obj m) ≫ c ⊴ₗ adj.counit.app m = adj.counit.app (c ⊙ₗ m) := by
  let _ := leftAdjointLeftLinear (C := C) adj
  have h := map_μₗ_comp_counit adj c m
  have h2 : δₗ F c (G.obj m) = leftAdjointδₗ adj c (G.obj m) := rfl
  dsimp only [Functor.id_obj, Functor.comp_obj] at h ⊢
  rw [h2, ← h, ← F.map_comp_assoc, δₗ_comp_μₗ, F.map_id, Category.id_comp]

end Functors

namespace ModuleEnd

variable {k : Type w} [Semiring k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]

/-- An adjunction `F ⊣ G` between the functors under two module endofunctors, whose unit and
counit are the natural transformations under morphisms `η : 𝟙 ⟶ G ⊗ F` and `ε : F ⊗ G ⟶ 𝟙` of
module endofunctors, is an exact pairing of `G` and `F` in the dual category, with
coevaluation `η` and evaluation `ε`. -/
@[instance_reducible]
def exactPairingOfAdjunction {F G : ModuleEnd k C M} (adj : F.toFunctor ⊣ G.toFunctor)
    (η : 𝟙_ (ModuleEnd k C M) ⟶ G ⊗ F) (ε : F ⊗ G ⟶ 𝟙_ (ModuleEnd k C M))
    (hη : natTrans η = adj.unit) (hε : natTrans ε = adj.counit) : ExactPairing G F where
  coevaluation' := η
  evaluation' := ε
  coevaluation_evaluation' := by
    ext m
    simp only [natTrans_comp, NatTrans.comp_app, natTrans_whiskerLeft, natTrans_whiskerRight,
      natTrans_associator_inv, natTrans_rightUnitor_hom, natTrans_leftUnitor_inv, hη, hε]
    exact ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
      (adj.left_triangle_components m)).trans (Category.id_comp _).symm
  evaluation_coevaluation' := by
    ext m
    simp only [natTrans_comp, NatTrans.comp_app, natTrans_whiskerLeft, natTrans_whiskerRight,
      natTrans_associator_hom, natTrans_leftUnitor_hom, natTrans_rightUnitor_inv, hη, hε]
    exact ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
      (adj.right_triangle_components m)).trans (Category.id_comp _).symm

section RightAdjoint

variable [RightRigidCategory C] (F : ModuleEnd k C M) {G : M ⥤ M} (adj : F.toFunctor ⊣ G)
  [PreservesFiniteColimits G]

/-- A right exact right adjoint `G` of the functor under a module endofunctor `F`, as a module
endofunctor, when the objects of `C` have right duals. Its module structure
`G (c ⊙ₗ m) ≅ c ⊙ₗ G m` is inverse to the morphism that corresponds under the adjunction to
`F (c ⊙ₗ G m) ≅ c ⊙ₗ F (G m) ⟶ c ⊙ₗ m`, the module structure of `F` followed by the counit. -/
noncomputable def rightAdjoint : ModuleEnd k C M where
  toFunctor := G
  additive := adj.right_adjoint_additive
  linear := ⟨fun f r => by
    apply (adj.homEquiv _ _).symm.injective
    rw [adj.homEquiv_counit, adj.homEquiv_counit, F.toFunctor.map_smul, Linear.smul_comp,
      adj.counit_naturality, adj.counit_naturality, Linear.comp_smul]⟩
  preservesFiniteColimits := inferInstance
  leftLinear := rightAdjointLeftLinear adj

/-- The functor under the module endofunctor `F.rightAdjoint adj` is the right adjoint `G`. -/
@[simp]
theorem rightAdjoint_toFunctor : (F.rightAdjoint adj).toFunctor = G := rfl

/-- The unit of the adjunction, as a morphism of module endofunctors from the identity functor
to the composite of `F` and its right adjoint. -/
noncomputable def rightAdjointUnit : 𝟙_ (ModuleEnd k C M) ⟶ F.rightAdjoint adj ⊗ F :=
  ⟨adj.unit, fun c m => (Category.id_comp _).trans (actionHomRight_unit_rightAdjoint adj c m)⟩

/-- The counit of the adjunction, as a morphism of module endofunctors from the composite of
the right adjoint of `F` and `F` to the identity functor. -/
noncomputable def rightAdjointCounit : F ⊗ F.rightAdjoint adj ⟶ 𝟙_ (ModuleEnd k C M) :=
  ⟨adj.counit, fun c m => ((Category.assoc _ _ _).trans
    (map_δₗ_rightAdjoint_comp_counit adj c m)).trans (Category.comp_id _).symm⟩

/-- The natural transformation under `F.rightAdjointUnit adj` is the unit of the adjunction. -/
@[simp]
theorem natTrans_rightAdjointUnit : natTrans (F.rightAdjointUnit adj) = adj.unit := rfl

/-- The natural transformation under `F.rightAdjointCounit adj` is the counit of the adjunction. -/
@[simp]
theorem natTrans_rightAdjointCounit : natTrans (F.rightAdjointCounit adj) = adj.counit := rfl

/-- A right exact right adjoint of the functor under a module endofunctor `F` is paired with
`F` in the dual category: the coevaluation is the unit of the adjunction and the evaluation is
its counit. -/
@[instance_reducible]
noncomputable def exactPairingRightAdjoint : ExactPairing (F.rightAdjoint adj) F :=
  exactPairingOfAdjunction (F := F) (G := F.rightAdjoint adj) adj (F.rightAdjointUnit adj)
    (F.rightAdjointCounit adj) rfl rfl

end RightAdjoint

section LeftAdjoint

variable [LeftRigidCategory C] (F : ModuleEnd k C M) {L : M ⥤ M} (adj : L ⊣ F.toFunctor)

/-- A left adjoint `L` of the functor under a module endofunctor `F`, as a module endofunctor,
when the objects of `C` have left duals. Its module structure `L (c ⊙ₗ m) ≅ c ⊙ₗ L m` is the
morphism that corresponds under the adjunction to `c ⊙ₗ m ⟶ c ⊙ₗ F (L m) ≅ F (c ⊙ₗ L m)`, the
unit followed by the inverse module structure of `F`. -/
noncomputable def leftAdjoint : ModuleEnd k C M where
  toFunctor := L
  additive := adj.left_adjoint_additive
  linear := ⟨fun f r => by
    apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_unit, adj.homEquiv_unit, F.toFunctor.map_smul, Linear.comp_smul,
      adj.unit_naturality, adj.unit_naturality, Linear.smul_comp]⟩
  preservesFiniteColimits := by
    have : PreservesColimitsOfSize.{0, 0} L := adj.leftAdjoint_preservesColimits
    exact PreservesFiniteColimits.mk fun J _ _ => inferInstance
  leftLinear := leftAdjointLeftLinear adj

/-- The functor under the module endofunctor `F.leftAdjoint adj` is the left adjoint `L`. -/
@[simp]
theorem leftAdjoint_toFunctor : (F.leftAdjoint adj).toFunctor = L := rfl

/-- The unit of the adjunction, as a morphism of module endofunctors from the identity functor
to the composite of the left adjoint of `F` and `F`. -/
noncomputable def leftAdjointUnit : 𝟙_ (ModuleEnd k C M) ⟶ F ⊗ F.leftAdjoint adj :=
  ⟨adj.unit, fun c m => (Category.id_comp _).trans (actionHomRight_unit_leftAdjoint adj c m)⟩

/-- The counit of the adjunction, as a morphism of module endofunctors from the composite of
`F` and its left adjoint to the identity functor. -/
noncomputable def leftAdjointCounit : F.leftAdjoint adj ⊗ F ⟶ 𝟙_ (ModuleEnd k C M) :=
  ⟨adj.counit, fun c m => ((Category.assoc _ _ _).trans
    (map_δₗ_leftAdjoint_comp_counit adj c m)).trans (Category.comp_id _).symm⟩

/-- The natural transformation under `F.leftAdjointUnit adj` is the unit of the adjunction. -/
@[simp]
theorem natTrans_leftAdjointUnit : natTrans (F.leftAdjointUnit adj) = adj.unit := rfl

/-- The natural transformation under `F.leftAdjointCounit adj` is the counit of the adjunction. -/
@[simp]
theorem natTrans_leftAdjointCounit : natTrans (F.leftAdjointCounit adj) = adj.counit := rfl

/-- A left adjoint of the functor under a module endofunctor `F` is paired with `F` in the
dual category: the coevaluation is the unit of the adjunction and the evaluation is its
counit. -/
@[instance_reducible]
noncomputable def exactPairingLeftAdjoint : ExactPairing F (F.leftAdjoint adj) :=
  exactPairingOfAdjunction (F := F.leftAdjoint adj) (G := F) adj (F.leftAdjointUnit adj)
    (F.leftAdjointCounit adj) rfl rfl

end LeftAdjoint

end ModuleEnd

end TensorCat
