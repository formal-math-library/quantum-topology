/-
The dual category of a C*-module category is a unitary fusion category.
-/
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.FullCentre.Existence
import Canon.Lemmas.TensorCat.GroupTheoretical.ModuleEndFusion
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.Lemmas.TensorCat.UnitarySubcategory
import Canon.Lemmas.TensorCat.Unitarise.CStarOfPositive
import Canon.Lemmas.TensorCat.Unitarise.ModuleFunctor
import Canon.TensorCat.OppositeDualCategory

/-!
# The unitary dual of a C*-module category

Let `C` be a C*-fusion category and `M` a C*-module category.  The module endofunctors that
commute with the daggers and have unitary lineators form a full monoidal subcategory of the dual
category, which carries the componentwise dagger.

* `TensorCat.essSurj_unitaryModuleEnd_ι`: every module endofunctor is isomorphic to a unitary one.
* `TensorCat.exists_isCStarFusion_oppositeUnitaryModuleEnd`: when `M` is indecomposable, the
  unitary module endofunctors with opposite composition form a C*-fusion category, tensor
  equivalent to the opposite dual category.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction
open scoped ComplexOrder

namespace TensorCat

open DaggerCategory Functor.LaxLeftLinear Functor.OplaxLeftLinear

variable (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]
  (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]
  [DaggerCategory M] [IsCStarModuleCategory C M]

/-- The module endofunctors that commute with the daggers and have unitary lineators. -/
def unitaryModuleEnd : ObjectProperty (ModuleEnd ℂ C M) := fun F =>
  IsDaggerFunctor F.toFunctor ∧
    ∀ (c : C) (m : M), dagger (μₗ F.toFunctor c m) = δₗ F.toFunctor c m

variable {C M}

/-- Unitary module endofunctors are closed under composition and contain the identity. -/
instance isMonoidal_unitaryModuleEnd : (unitaryModuleEnd C M).IsMonoidal where
  prop_unit := ⟨fun _ _ _ => rfl, fun c m => dagger_id _⟩
  prop_tensor {F G} hF hG := by
    refine ⟨fun X Y f => ?_, fun c m => ?_⟩
    · exact ((congrArg F.toFunctor.map (hG.1 f)).trans (hF.1 _))
    · change dagger (μₗ F.toFunctor c (G.toFunctor.obj m) ≫
          F.toFunctor.map (μₗ G.toFunctor c m)) =
        F.toFunctor.map (δₗ G.toFunctor c m) ≫ δₗ F.toFunctor c (G.toFunctor.obj m)
      rw [dagger_comp, ← hF.1, hF.2]
      exact congrArg (fun g => F.toFunctor.map g ≫ δₗ F.toFunctor c (G.toFunctor.obj m)) (hG.2 c m)

/-- The componentwise dagger of a morphism of unitary module endofunctors. -/
def unitaryModuleEndDaggerHom {F G : ModuleEnd ℂ C M} (hF : unitaryModuleEnd C M F)
    (hG : unitaryModuleEnd C M G) (f : F ⟶ G) : G ⟶ F :=
  ⟨{ app := fun m => dagger ((ModuleEnd.natTrans f).app m)
     naturality := fun m m' g => by
      have h := congrArg (fun x => dagger x) ((ModuleEnd.natTrans f).naturality (dagger g))
      simp only [dagger_comp] at h
      rw [← hF.1, ← hG.1, dagger_dagger] at h
      exact h.symm }, fun c m => by
    have h := congrArg (fun x => dagger x) (ModuleEnd.natTrans_μₗ f c m)
    simp only [dagger_comp] at h
    rw [IsUnitaryModuleCategory.dagger_actionHomRight, hF.2, hG.2] at h
    exact h⟩

variable (C M)

/-- Every module endofunctor of a C*-module category is isomorphic to a unitary one. -/
theorem essSurj_unitaryModuleEnd_ι : (unitaryModuleEnd C M).ι.EssSurj where
  mem_essImage F := by
    have : IsLocallyFinite ℂ M := IsModuleCategory.toIsLocallyFinite (C := C)
    have : IsSemisimple M := (IsUnitaryModuleCategory.finite_semisimple (C := C)).2
    obtain ⟨G, hGl, i, hGa, hGk, hG₁, hG₂, hi⟩ :=
      exists_iso_unitary_leftLinear_of_linear (C := C) F.toFunctor
    let G' : ModuleEnd ℂ C M :=
      { toFunctor := G
        additive := hGa
        linear := hGk
        preservesFiniteColimits :=
          preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite ℂ G
        leftLinear := hGl }
    refine ⟨⟨G', hG₁, hG₂⟩, ⟨(ModuleEnd.isoMk (F := F) (G := G') i fun c m => ?_).symm⟩⟩
    change δₗ F.toFunctor c m ≫ c ⊴ₗ i.hom.app m = i.hom.app (c ⊙ₗ m) ≫ δₗ G c m
    have h := congrArg (fun x => δₗ F.toFunctor c m ≫ x ≫ δₗ G c m) (hi c m)
    simp only [Category.assoc, Functor.LeftLinear.δₗ_comp_μₗ_assoc,
      Functor.LeftLinear.μₗ_comp_δₗ, Category.comp_id] at h
    exact h.symm

/-- The unitary module endofunctors as objects of the dual category with opposite composition. -/
def oppositeUnitaryModuleEnd : ObjectProperty (ModuleEnd ℂ C M)ᴹᵒᵖ := fun F =>
  unitaryModuleEnd C M F.unmop

/-- The unitary objects are closed under the opposite composition and contain the identity. -/
instance isMonoidal_oppositeUnitaryModuleEnd : (oppositeUnitaryModuleEnd C M).IsMonoidal where
  prop_unit := (unitaryModuleEnd C M).prop_unit
  prop_tensor {_ _} hF hG := (unitaryModuleEnd C M).prop_tensor hG hF

/-- The componentwise dagger of the unitary module endofunctors with opposite composition. -/
@[reducible]
def oppositeUnitaryModuleEndDagger :
    DaggerCategory (oppositeUnitaryModuleEnd C M).FullSubcategory where
  dagger {F G} :=
    { toFun := fun f => ObjectProperty.homMk
        (Quiver.Hom.mop (unitaryModuleEndDaggerHom F.property G.property f.hom.unmop))
      map_add' := fun _ _ => ObjectProperty.hom_ext _ <| Quiver.Hom.unmop_inj <|
        ModuleEnd.hom_ext fun _ => map_add (dagger (C := M)) _ _
      map_smul' := fun a _ => ObjectProperty.hom_ext _ <| Quiver.Hom.unmop_inj <|
        ModuleEnd.hom_ext fun _ => map_smulₛₗ (dagger (C := M)) a _ }
  dagger_comp _ _ := ObjectProperty.hom_ext _ <| Quiver.Hom.unmop_inj <|
    ModuleEnd.hom_ext fun _ => dagger_comp (C := M) _ _
  dagger_dagger _ := ObjectProperty.hom_ext _ <| Quiver.Hom.unmop_inj <|
    ModuleEnd.hom_ext fun _ => dagger_dagger (C := M) _

attribute [local instance] oppositeUnitaryModuleEndDagger

/-- The dual category of an indecomposable C*-module category with opposite composition has a
model by unitary module functors which is a fusion category and, for the componentwise dagger, a
C*-fusion category. -/
theorem exists_isCStarFusion_oppositeUnitaryModuleEnd (hM : IsIndecomposableModuleCategory C M) :
    ∃ _ : IsFusion ℂ (oppositeUnitaryModuleEnd C M).FullSubcategory,
      IsCStarFusion (oppositeUnitaryModuleEnd C M).FullSubcategory ∧
        IsTensorEquivalent ℂ (oppositeUnitaryModuleEnd C M).FullSubcategory
          (oppositeDualCat ℂ C M) := by
  have : IsLocallyFinite ℂ M := IsModuleCategory.toIsLocallyFinite (C := C)
  have : IsSemisimple M := (IsUnitaryModuleCategory.finite_semisimple (C := C)).2
  have : IsFiniteAbelian ℂ M := (IsUnitaryModuleCategory.finite_semisimple (C := C)).1
  have : IsCStarCat M :=
    ⟨IsUnitaryModuleCategory.eq_zero_of_dagger_comp_self (C := C),
      IsCStarModuleCategory.cstarPositive (C := C)⟩
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB (k := ℂ)
  have : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
  have hF : IsFusion ℂ (ModuleEnd ℂ C M)ᴹᵒᵖ := FullCentre.isFusion_moduleEnd_mop ℂ C M hM
  have hE := essSurj_unitaryModuleEnd_ι C M
  have : (oppositeUnitaryModuleEnd C M).ι.EssSurj := ⟨fun F => by
    obtain ⟨⟨G, hG⟩, ⟨e⟩⟩ := hE.mem_essImage F.unmop
    exact ⟨⟨MonoidalOpposite.mop G, hG⟩, ⟨e.mop⟩⟩⟩
  have : (oppositeUnitaryModuleEnd C M).ι.IsEquivalence := { }
  have he : IsTensorEquivalent ℂ (oppositeUnitaryModuleEnd C M).FullSubcategory
      (ModuleEnd ℂ C M)ᴹᵒᵖ :=
    ⟨_, inferInstance, IsTensorFunctor.of_instances (oppositeUnitaryModuleEnd C M).ι,
      inferInstance⟩
  have hD : IsFusion ℂ (oppositeUnitaryModuleEnd C M).FullSubcategory := he.symm.isFusion
  have hU : FurtherNotions.IsProperMonoidalDagger (oppositeUnitaryModuleEnd C M).FullSubcategory :=
    { eq_zero_of_dagger_comp_self := fun {X Y} f h => ObjectProperty.hom_ext _ <|
        Quiver.Hom.unmop_inj <| ModuleEnd.hom_ext fun m =>
          IsUnitaryModuleCategory.eq_zero_of_dagger_comp_self (C := C) _
            (congrArg (fun x : Y ⟶ Y => (ModuleEnd.natTrans x.hom.unmop).app m) h)
      dagger_tensorHom := fun {W X Y Z} f g => by
        refine ObjectProperty.hom_ext _ (Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun m => ?_))
        change dagger ((ModuleEnd.natTrans g.hom.unmop).app (W.obj.unmop.toFunctor.obj m) ≫
            Z.obj.unmop.toFunctor.map ((ModuleEnd.natTrans f.hom.unmop).app m)) =
          dagger ((ModuleEnd.natTrans g.hom.unmop).app (X.obj.unmop.toFunctor.obj m)) ≫
            Y.obj.unmop.toFunctor.map (dagger ((ModuleEnd.natTrans f.hom.unmop).app m))
        rw [Y.property.1, ← dagger_comp, ← (ModuleEnd.natTrans g.hom.unmop).naturality]
      dagger_associator := fun _ _ _ => ObjectProperty.hom_ext _ <| Quiver.Hom.unmop_inj <|
        ModuleEnd.hom_ext fun _ => dagger_id (C := M) _
      dagger_leftUnitor := fun _ => ObjectProperty.hom_ext _ <| Quiver.Hom.unmop_inj <|
        ModuleEnd.hom_ext fun _ => dagger_id (C := M) _
      dagger_rightUnitor := fun _ => ObjectProperty.hom_ext _ <| Quiver.Hom.unmop_inj <|
        ModuleEnd.hom_ext fun _ => dagger_id (C := M) _ }
  refine ⟨hD, isCStarFusion_of_isPositiveDagger fun X Y f c hf hc => ?_, he⟩
  obtain ⟨m, hm⟩ : ∃ m, (ModuleEnd.natTrans f.hom.unmop).app m ≠ 0 := by
    by_contra! h
    exact hf (ObjectProperty.hom_ext _ (Quiver.Hom.unmop_inj
      (ModuleEnd.hom_ext fun m => (h m).trans rfl)))
  exact isPositiveDagger_of_isCStarCat M _ c hm
    (congrArg (fun x : X ⟶ X => (ModuleEnd.natTrans x.hom.unmop).app m) hc)

end TensorCat
