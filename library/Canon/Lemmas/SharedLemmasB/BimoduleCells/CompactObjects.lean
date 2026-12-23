/-
The compact objects of tensor categories and of bimodule categories in the presentable setting.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Bicategory
import Canon.HigherFusion.GappedBoundary.InvertibleBraided
import Canon.PrTensor.Bimodule
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Presentable.Limits

/-!
# Compact objects of bimodule categories

The library has tensor categories, bimodule categories and bimodule functors in two settings: that
of locally presentable categories and cocontinuous functors, and that of essentially small
categories with finite colimits and right exact functors. The compact objects lead from the first to
the second.

* `SharedLemmasB.compactTensor`: the compact objects of a tensor category, when the unit object and
  tensor products of compact objects are compact.
* `SharedLemmasB.IsCompactBimod`: the bimodule categories that are compactly generated and whose
  actions preserve compact objects.
* `SharedLemmasB.compactBimod`: the compact objects of such a bimodule category.
* `SharedLemmasB.compactHom`: a bimodule functor that preserves compact objects, on compact objects.

The two settings order the acting categories differently: a bimodule category with `C` on the left
and `D` on the right runs from `C` to `D` in the first and from `D` to `C` in the second.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor HigherFusion
open HigherFusion.IsInvertibleBraidedCategory

open scoped MonoidalLeftAction MonoidalRightAction

attribute [local instance] Cardinal.fact_isRegular_aleph0

namespace SharedLemmasB

section Compact

variable (C : Type (u + 1)) [Category.{u} C]

/-- The category of compact objects. -/
abbrev Compact : Type (u + 1) :=
  (ObjectProperty.isFinitelyPresentable.{u} C).FullSubcategory

/-- The inclusion of the compact objects. -/
abbrev compactι : Compact C ⥤ C :=
  (ObjectProperty.isFinitelyPresentable.{u} C).ι

/-- Compact objects are closed under finite colimits. -/
instance isClosedUnderColimitsOfShape_isFinitelyPresentable (J : Type) [SmallCategory J]
    [FinCategory J] :
    (ObjectProperty.isFinitelyPresentable.{u} C).IsClosedUnderColimitsOfShape J :=
  isClosedUnderColimitsOfShape_isCardinalPresentable.{u} C (κ := Cardinal.aleph0.{u}) (J := J)
    ((hasCardinalLT_aleph0_iff _).2 inferInstance)

variable [IsLocallyFinitelyPresentable.{u} C]

/-- The compact objects of a locally finitely presentable category have finite colimits. -/
instance hasFiniteColimits_compact : HasFiniteColimits (Compact C) where
  out _ _ _ := inferInstance

/-- The inclusion of the compact objects preserves finite colimits. -/
instance preservesFiniteColimits_compactι : PreservesFiniteColimits (compactι C) where
  preservesFiniteColimits _ _ _ := inferInstance

variable {C} (k : Type u) [Field k] [Preadditive C] [Linear k C] {D : Type (u + 1)} [Category.{u} D]
  [Preadditive D] [Linear k D] [IsLocallyFinitelyPresentable.{u} D]

/-- The restriction of a cocontinuous linear functor to compact objects is right exact. -/
theorem isRightExactLinear_of_iso {F : C ⥤ D} (hF : IsCocontinuousLinear k F)
    {G : Compact C ⥤ Compact D} (e : G ⋙ compactι D ≅ compactι C ⋙ F) :
    TensorCat.IsRightExactLinear k G := by
  obtain ⟨_, _, h⟩ := hF
  have := h.preservesFiniteColimits
  have : PreservesFiniteColimits (G ⋙ compactι D) :=
    have := comp_preservesFiniteColimits (compactι C) F
    preservesFiniteColimits_of_natIso e.symm
  have : (G ⋙ compactι D).Additive := Functor.additive_of_iso e.symm
  have : (G ⋙ compactι D).Linear k := Functor.linear_of_iso k e.symm
  exact ⟨Functor.additive_of_comp_faithful G (compactι D),
    ⟨fun f r => (compactι D).map_injective ((G ⋙ compactι D).map_smul r f)⟩,
    ⟨fun J _ _ => preservesColimitsOfShape_of_reflects_of_preserves G (compactι D)⟩⟩

end Compact

variable {k : Type u} [Field k]

/-- The unit object and tensor products of compact objects are compact. -/
theorem isMonoidal_isFinitelyPresentable {C : TensCat k} (hC : IsTensor C) :
    (ObjectProperty.isFinitelyPresentable.{u} C.carrier).IsMonoidal where
  prop_unit := hC.2.1
  prop_tensor := hC.2.2

/-- The compact objects of a tensor category in the presentable setting form a tensor category with
finite colimits when the unit object and tensor products of compact objects are compact. -/
@[reducible]
def compactTensor (C : TensCat k) (hC : IsTensor C) : TensorCatC k :=
  haveI : IsLocallyFinitelyPresentable.{u} C.carrier := hC.1
  haveI := isMonoidal_isFinitelyPresentable hC
  { carrier := Compact C.carrier
    tensor_bilinear :=
      ⟨fun c => isRightExactLinear_of_iso k
          (C.isPrTensor.isCocontinuousBilinear_curriedTensor.1 c.obj)
          (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
            (Category.comp_id _).trans (Category.id_comp _).symm),
        fun c => isRightExactLinear_of_iso k
          (C.isPrTensor.isCocontinuousBilinear_curriedTensor.2 c.obj)
          (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
            (Category.comp_id _).trans (Category.id_comp _).symm)⟩ }

/-- The bimodule category `M` is compactly generated and both actions take compact objects to
compact objects. -/
structure IsCompactBimod {C D : TensCat k} (M : BimodCatB C D) : Prop where
  /-- The category is locally finitely presentable. -/
  isLocallyFinitelyPresentable : IsLocallyFinitelyPresentable.{u} M.carrier
  /-- The left action preserves compact objects. -/
  left (c : C.carrier) (m : M.carrier) : IsFinitelyPresentable.{u} c →
    IsFinitelyPresentable.{u} m → IsFinitelyPresentable.{u} (c ⊙ₗ m)
  /-- The right action preserves compact objects. -/
  right (m : M.carrier) (d : D.carrier) : IsFinitelyPresentable.{u} m →
    IsFinitelyPresentable.{u} d → IsFinitelyPresentable.{u} (m ⊙ᵣ d)

section Actions

variable {A B M : Type (u + 1)} [Category.{u} A] [Category.{u} B] [Category.{u} M]
  [MonoidalCategory A] [MonoidalCategory B]
  [(ObjectProperty.isFinitelyPresentable.{u} A).IsMonoidal]
  [(ObjectProperty.isFinitelyPresentable.{u} B).IsMonoidal] [MonoidalLeftAction A M]
  [MonoidalRightAction B M]
  (hl : ∀ (a : A) (m : M), IsFinitelyPresentable.{u} a → IsFinitelyPresentable.{u} m →
    IsFinitelyPresentable.{u} (a ⊙ₗ m))
  (hr : ∀ (m : M) (b : B), IsFinitelyPresentable.{u} m → IsFinitelyPresentable.{u} b →
    IsFinitelyPresentable.{u} (m ⊙ᵣ b))

/-- The left action of compact objects on compact objects. -/
@[reducible]
def compactLeftAction : MonoidalLeftAction (Compact A) (Compact M) where
  actionObj a m := ⟨a.obj ⊙ₗ m.obj, hl a.obj m.obj a.property m.property⟩
  actionHomLeft f m := ObjectProperty.homMk (f.hom ⊵ₗ m.obj)
  actionHomRight a _ _ f := ObjectProperty.homMk (a.obj ⊴ₗ f.hom)
  actionHom f g := ObjectProperty.homMk (f.hom ⊙ₗₘ g.hom)
  actionAssocIso a a' m := ObjectProperty.isoMk _ (αₗ a.obj a'.obj m.obj)
  actionUnitIso m := ObjectProperty.isoMk _ (λₗ m.obj)
  actionHom_def f g := by ext; exact MonoidalLeftAction.actionHom_def f.hom g.hom
  actionAssocIso_hom_naturality f g h := by
    ext; exact MonoidalLeftAction.actionAssocIso_hom_naturality f.hom g.hom h.hom

/-- The right action of compact objects on compact objects. -/
@[reducible]
def compactRightAction : MonoidalRightAction (Compact B) (Compact M) where
  actionObj m b := ⟨m.obj ⊙ᵣ b.obj, hr m.obj b.obj m.property b.property⟩
  actionHomLeft f b := ObjectProperty.homMk (f.hom ⊵ᵣ b.obj)
  actionHomRight m _ _ g := ObjectProperty.homMk (m.obj ⊴ᵣ g.hom)
  actionHom f g := ObjectProperty.homMk (f.hom ⊙ᵣₘ g.hom)
  actionAssocIso m b b' := ObjectProperty.isoMk _ (αᵣ m.obj b.obj b'.obj)
  actionUnitIso m := ObjectProperty.isoMk _ (ρᵣ m.obj)
  actionHom_def f g := by ext; exact MonoidalRightAction.actionHom_def f.hom g.hom
  actionAssocIso_hom_naturality f g h := by
    ext; exact MonoidalRightAction.actionAssocIso_hom_naturality f.hom g.hom h.hom

/-- The middle associator on compact objects. -/
@[reducible]
def compactBimoduleCategory [TensorCat.BimoduleCategory A B M] :
    letI := compactLeftAction hl
    letI := compactRightAction hr
    TensorCat.BimoduleCategory (Compact A) (Compact B) (Compact M) :=
  letI := compactLeftAction hl
  letI := compactRightAction hr
  { middleAssocIso := fun a m b =>
      ObjectProperty.isoMk _ (TensorCat.BimoduleCategory.middleAssocIso a.obj m.obj b.obj)
    middleAssocIso_hom_naturality := fun f g h => by
      ext; exact TensorCat.BimoduleCategory.middleAssocIso_hom_naturality f.hom g.hom h.hom
    pentagon_left := fun a a' m b => by
      ext; exact TensorCat.BimoduleCategory.pentagon_left a.obj a'.obj m.obj b.obj
    pentagon_right := fun a m b b' => by
      ext; exact TensorCat.BimoduleCategory.pentagon_right a.obj m.obj b.obj b'.obj
    triangle_left := fun m b => by
      ext; exact TensorCat.BimoduleCategory.triangle_left m.obj b.obj
    triangle_right := fun a m => by
      ext; exact TensorCat.BimoduleCategory.triangle_right a.obj m.obj }

end Actions

/-- The compact objects of a bimodule category in the presentable setting, as a bimodule category
between finitely cocomplete tensor categories. -/
@[reducible]
def compactBimod {C D : TensCat k} (hC : IsTensor C) (hD : IsTensor D) (M : BimodCatB C D)
    (hM : IsCompactBimod M) : BimodCatC k (compactTensor D hD) (compactTensor C hC) :=
  haveI := hC.1
  haveI := hD.1
  haveI := hM.isLocallyFinitelyPresentable
  haveI := isMonoidal_isFinitelyPresentable hC
  haveI := isMonoidal_isFinitelyPresentable hD
  letI := compactLeftAction hM.left
  letI := compactRightAction hM.right
  letI := compactBimoduleCategory hM.left hM.right
  { carrier := Compact M.carrier
    leftAction_bilinear :=
      ⟨fun c => isRightExactLinear_of_iso k (M.leftAction_bilinear.1 c.obj)
          (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
            (Category.comp_id _).trans (Category.id_comp _).symm),
        fun m => isRightExactLinear_of_iso k (M.leftAction_bilinear.2 m.obj)
          (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
            (Category.comp_id _).trans (Category.id_comp _).symm)⟩
    rightAction_bilinear :=
      ⟨fun d => isRightExactLinear_of_iso k (M.rightAction_bilinear.1 d.obj)
          (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
            (Category.comp_id _).trans (Category.id_comp _).symm),
        fun m => isRightExactLinear_of_iso k (M.rightAction_bilinear.2 m.obj)
          (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
            (Category.comp_id _).trans (Category.id_comp _).symm)⟩ }

section Functors

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear Functor.OplaxRightLinear

variable {C D : TensCat k} (hC : IsTensor C) (hD : IsTensor D) {M N : BimodCatB C D}
  (hM : IsCompactBimod M) (hN : IsCompactBimod N)

/-- A bimodule functor that preserves compact objects, on the compact objects. -/
@[reducible]
def compactHom (F : M ⟶ N) (hF : PreservesCompactObjects F.toBimoduleFunctor.toFunctor) :
    compactBimod hC hD M hM ⟶ compactBimod hC hD N hN :=
  haveI := hM.isLocallyFinitelyPresentable
  haveI := hN.isLocallyFinitelyPresentable
  haveI := isMonoidal_isFinitelyPresentable hC
  haveI := isMonoidal_isFinitelyPresentable hD
  letI := compactLeftAction hM.left
  letI := compactRightAction hM.right
  letI := compactLeftAction hN.left
  letI := compactRightAction hN.right
  letI := compactBimoduleCategory hM.left hM.right
  letI := compactBimoduleCategory hN.left hN.right
  let G := F.toBimoduleFunctor.toFunctor
  { toFunctor := ObjectProperty.lift _ (compactι M.carrier ⋙ G) fun m => hF m.obj m.property
    leftLinear :=
      { μₗ := fun c m => ObjectProperty.homMk (μₗ G c.obj m.obj)
        δₗ := fun c m => ObjectProperty.homMk (δₗ G c.obj m.obj)
        μₗ_naturality_left := fun f m => by ext; exact μₗ_naturality_left G f.hom m.obj
        μₗ_naturality_right := fun c _ _ f => by ext; exact μₗ_naturality_right G c.obj f.hom
        μₗ_associativity := fun c c' m => by ext; exact μₗ_associativity G c.obj c'.obj m.obj
        μₗ_unitality := fun m => by ext; exact μₗ_unitality G m.obj
        δₗ_naturality_left := fun f m => by ext; exact δₗ_naturality_left G f.hom m.obj
        δₗ_naturality_right := fun c _ _ f => by ext; exact δₗ_naturality_right G c.obj f.hom
        δₗ_associativity := fun c c' m => by ext; exact δₗ_associativity G c.obj c'.obj m.obj
        δₗ_unitality_inv := fun m => by ext; exact δₗ_unitality_inv G m.obj
        μₗ_comp_δₗ := fun c m => by ext; exact Functor.LeftLinear.μₗ_comp_δₗ G c.obj m.obj
        δₗ_comp_μₗ := fun c m => by ext; exact Functor.LeftLinear.δₗ_comp_μₗ G c.obj m.obj }
    rightLinear :=
      { μᵣ := fun m d => ObjectProperty.homMk (μᵣ G m.obj d.obj)
        δᵣ := fun m d => ObjectProperty.homMk (δᵣ G m.obj d.obj)
        μᵣ_naturality_left := fun f d => by ext; exact μᵣ_naturality_left G f.hom d.obj
        μᵣ_naturality_right := fun m _ _ f => by ext; exact μᵣ_naturality_right G m.obj f.hom
        μᵣ_associativity := fun m d d' => by ext; exact μᵣ_associativity G m.obj d.obj d'.obj
        μᵣ_unitality := fun m => by ext; exact μᵣ_unitality G m.obj
        δᵣ_naturality_left := fun f d => by ext; exact δᵣ_naturality_left G f.hom d.obj
        δᵣ_naturality_right := fun m _ _ f => by ext; exact δᵣ_naturality_right G m.obj f.hom
        δᵣ_associativity := fun m d d' => by ext; exact δᵣ_associativity G m.obj d.obj d'.obj
        δᵣ_unitality_inv := fun m => by ext; exact δᵣ_unitality_inv G m.obj
        μᵣ_comp_δᵣ := fun m d => by ext; exact Functor.RightLinear.μᵣ_comp_δᵣ G m.obj d.obj
        δᵣ_comp_μᵣ := fun m d => by ext; exact Functor.RightLinear.δᵣ_comp_μᵣ G m.obj d.obj }
    isRightExactLinear := isRightExactLinear_of_iso k
      ⟨F.toBimoduleFunctor.isRightExactLinear.1, F.toBimoduleFunctor.isRightExactLinear.2.1,
        F.preservesColimits⟩ (Iso.refl _)
    middle := fun c m d => by ext; exact F.toBimoduleFunctor.middle c.obj m.obj d.obj }

end Functors

end SharedLemmasB
