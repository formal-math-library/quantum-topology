/-
Bimodule categories cut out of a tensor category by tensor ideals, and the example of the
modules over a polynomial ring on which the variable acts locally nilpotently.
-/
import Canon.Lemmas.PrTensor.ModuleCells
import Canon.Lemmas.PrTensor.TorsionModule
import Canon.PrTensor.Bimodule
import Canon.PrTensor.CompactProjective
import Mathlib.Algebra.Polynomial.Basic

/-!
# Bimodule categories from tensor ideals

* `PrTensorLemmas.idealBimod`: a colimit-closed class of objects of a tensor category that
  absorbs tensor products on both sides, as a bimodule category over that tensor category.
* `PrTensorLemmas.torsionBimod k`: the modules over `k[X]` on which `X` acts locally
  nilpotently, as a bimodule category over all modules over `k[X]`.
* `PrTensorLemmas.not_hasEnoughCompactProjectives_torsionBimod`: it does not have enough
  compact projectives, although it is a bimodule category over a cp-rigid tensor category.
-/

universe u

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor Polynomial

open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type u} [Field k] (C : TensCat k) (P : ObjectProperty C.carrier)
  (hl : ∀ c m, P m → P (c ⊗ m)) (hr : ∀ m d, P m → P (m ⊗ d))

/-- The left action of a tensor category on a class of its objects that absorbs tensoring on
the left. -/
@[reducible]
def idealLeftAction : MonoidalLeftAction C.carrier P.FullSubcategory where
  actionObj c m := ⟨c ⊗ m.obj, hl c m.obj m.property⟩
  actionHomLeft f m := ObjectProperty.homMk (f ▷ m.obj)
  actionHomRight c _ _ f := ObjectProperty.homMk (c ◁ f.hom)
  actionHom f g := ObjectProperty.homMk (f ⊗ₘ g.hom)
  actionAssocIso c c' m := P.isoMk (α_ c c' m.obj)
  actionUnitIso m := P.isoMk (λ_ m.obj)
  actionHom_def f g := by ext; exact tensorHom_def f g.hom

/-- The right action of a tensor category on a class of its objects that absorbs tensoring on
the right. -/
@[reducible]
def idealRightAction : MonoidalRightAction C.carrier P.FullSubcategory where
  actionObj m d := ⟨m.obj ⊗ d, hr m.obj d m.property⟩
  actionHomLeft f d := ObjectProperty.homMk (f.hom ▷ d)
  actionHomRight m _ _ g := ObjectProperty.homMk (m.obj ◁ g)
  actionHom f g := ObjectProperty.homMk (f.hom ⊗ₘ g)
  actionAssocIso m d d' := P.isoMk (α_ m.obj d d').symm
  actionUnitIso m := P.isoMk (ρ_ m.obj)
  actionHom_def f g := by ext; exact tensorHom_def f.hom g

variable [PreservesColimitsOfSize.{u, u} P.ι]

/-- A class of objects of a tensor category that absorbs tensor products on both sides, with
cocontinuous inclusion, as a bimodule category over that tensor category. -/
def idealBimod (hlp : IsLocallyPresentable.{u} P.FullSubcategory) : BimodCatB C C :=
  letI := idealLeftAction C P hl
  letI := idealRightAction C P hr
  letI : TensorCat.BimoduleCategory C.carrier C.carrier P.FullSubcategory :=
    { middleAssocIso := fun c m d => P.isoMk (α_ c m.obj d)
      middleAssocIso_hom_naturality := fun f g h => by
        ext; exact associator_naturality f g.hom h
      pentagon_left := fun c c' m d => by ext; exact pentagon c c' m.obj d
      pentagon_right := fun c m d d' => by ext; exact TensorCat.BimoduleCategory.pentagon_right c m.obj d d'
      triangle_left := fun m d => by ext; exact leftUnitor_whiskerRight m.obj d |>.symm
      triangle_right := fun c m => by ext; exact rightUnitor_tensor_hom c m.obj |>.symm }
  { carrier := P.FullSubcategory
    isLocallyPresentable := hlp
    leftAction_bilinear :=
      ⟨fun c => by
        obtain ⟨ha, hlin, hc⟩ := C.isPrTensor.isCocontinuousBilinear_curriedTensor.1 c
        refine ⟨⟨fun {x y f g} => ?_⟩, ⟨fun {x y} f r => ?_⟩, ?_⟩
        · ext; exact ha.map_add
        · ext; exact hlin.map_smul f.hom r
        · have : PreservesColimitsOfSize.{u, u}
              ((MonoidalLeftAction.curriedAction C.carrier P.FullSubcategory).obj c ⋙ P.ι) :=
            (inferInstance : PreservesColimitsOfSize.{u, u} (P.ι ⋙ (curriedTensor C.carrier).obj c))
          exact preservesColimits_of_reflects_of_preserves _ P.ι,
      fun m => by
        obtain ⟨ha, hlin, hc⟩ := C.isPrTensor.isCocontinuousBilinear_curriedTensor.2 m.obj
        refine ⟨⟨fun {x y f g} => ?_⟩, ⟨fun {x y} f r => ?_⟩, ?_⟩
        · ext; exact ha.map_add
        · ext; exact hlin.map_smul f r
        · have : PreservesColimitsOfSize.{u, u}
              ((MonoidalLeftAction.curriedAction C.carrier P.FullSubcategory).flip.obj m ⋙ P.ι) :=
            hc
          exact preservesColimits_of_reflects_of_preserves _ P.ι⟩
    rightAction_bilinear :=
      ⟨fun d => by
        obtain ⟨ha, hlin, hc⟩ := C.isPrTensor.isCocontinuousBilinear_curriedTensor.2 d
        refine ⟨⟨fun {x y f g} => ?_⟩, ⟨fun {x y} f r => ?_⟩, ?_⟩
        · ext; exact ha.map_add
        · ext; exact hlin.map_smul f.hom r
        · have : PreservesColimitsOfSize.{u, u}
              ((MonoidalRightAction.curriedAction C.carrier P.FullSubcategory).obj d ⋙ P.ι) :=
            (inferInstance :
              PreservesColimitsOfSize.{u, u} (P.ι ⋙ (curriedTensor C.carrier).flip.obj d))
          exact preservesColimits_of_reflects_of_preserves _ P.ι,
      fun m => by
        obtain ⟨ha, hlin, hc⟩ := C.isPrTensor.isCocontinuousBilinear_curriedTensor.1 m.obj
        refine ⟨⟨fun {x y f g} => ?_⟩, ⟨fun {x y} f r => ?_⟩, ?_⟩
        · ext; exact ha.map_add
        · ext; exact hlin.map_smul f r
        · have : PreservesColimitsOfSize.{u, u}
              ((MonoidalRightAction.curriedAction C.carrier P.FullSubcategory).flip.obj m ⋙ P.ι) :=
            hc
          exact preservesColimits_of_reflects_of_preserves _ P.ι⟩ }

section Torsion

variable {R : Type u} [CommRing R] (a : R)

/-- A module on which `a` acts locally nilpotently stays so after tensoring on the left with
any module. -/
theorem powerTorsion_tensor_left (c m : ModuleCat.{u} R) (hm : powerTorsion a m) :
    powerTorsion a (c ⊗ m) := by
  rw [powerTorsion_iff, eq_top_iff]
  rintro x -
  change TensorProduct R c m at x
  induction x using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul y z =>
    obtain ⟨n, hn⟩ := hm z
    refine ⟨n, ?_⟩
    rw [← TensorProduct.tmul_smul, hn, TensorProduct.tmul_zero]
  | add y z hy hz => exact Submodule.add_mem _ hy hz

/-- A module on which `a` acts locally nilpotently stays so after tensoring on the right with
any module. -/
theorem powerTorsion_tensor_right (m d : ModuleCat.{u} R) (hm : powerTorsion a m) :
    powerTorsion a (m ⊗ d) :=
  ObjectProperty.prop_of_iso _ (β_ d m) (powerTorsion_tensor_left a d m hm)

/-- The modules on which `a` acts locally nilpotently form a locally presentable category. -/
theorem isLocallyPresentable_powerTorsion :
    IsLocallyPresentable.{u} (powerTorsion a).FullSubcategory := by
  obtain ⟨ι, G, hG, hgen⟩ := exists_isFinitelyPresentable_colimitsClosure_eq_top_powerTorsion a
  exact ⟨Cardinal.aleph0, Cardinal.fact_isRegular_aleph0,
    isLocallyFinitelyPresentable_of_isFinitelyPresentable_of_colimitsClosure_eq_top G hG hgen⟩

end Torsion

variable (k) in
/-- The modules over `k[X]` on which `X` acts locally nilpotently, as a bimodule category over
the tensor category of all modules over `k[X]`. -/
noncomputable def torsionBimod : BimodCatB (moduleBrTensCat k k[X]).toTensCat
    (moduleBrTensCat k k[X]).toTensCat :=
  @idealBimod k _ (moduleBrTensCat k k[X]).toTensCat (powerTorsion (X : k[X]))
    (powerTorsion_tensor_left X) (powerTorsion_tensor_right X)
    (inferInstance : PreservesColimitsOfSize.{u, u} (powerTorsion (X : k[X])).ι)
    (isLocallyPresentable_powerTorsion X)

variable (k) in
/-- The modules over `k[X]` on which `X` acts locally nilpotently, a bimodule category over
all modules over `k[X]`, do not have enough compact projectives. -/
theorem not_hasEnoughCompactProjectives_torsionBimod :
    ¬ HasEnoughCompactProjectives k (torsionBimod k).carrier := by
  rintro ⟨-, ι, G, hG, hgen⟩
  exact colimitsClosure_ne_top_powerTorsion (R := k[X]) (a := X) k
    (mem_nonZeroDivisors_of_ne_zero X_ne_zero) not_isUnit_X
    (G : ι → (powerTorsion (X : k[X])).FullSubcategory) hG hgen

end PrTensorLemmas
