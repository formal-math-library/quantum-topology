/-
Ostrik's theorem for right module categories over multifusion categories.
-/
import Canon.CategoryTheory.Monoidal.Module.Opposite
import Canon.CategoryTheory.Monoidal.Module.Twisted
import Canon.Lemmas.Ostrik.Multifusion
import Canon.Lemmas.TensorCat.Dual.SeparableMop
import Canon.Lemmas.TensorCat.GroupTheoretical.RightGenerator
import Canon.Lemmas.TensorCat.RightModuleMop

/-!
# Semisimple right module categories over multifusion categories

A finite semisimple right module category over a multifusion category `A` over an algebraically
closed field of characteristic `0` is a left one over `Aᴹᵒᵖ`, hence the category of right modules
of a separable algebra of `Aᴹᵒᵖ`, that is, of left modules of a separable algebra of `A`.

* `TensorCat.Ostrik.rightModMopToLeftMod R`: right modules in `Aᴹᵒᵖ` as left modules in `A`.
* `TensorCat.Ostrik.exists_isSeparableAlgebra_leftMod_equivalence`: the theorem.
-/

universe w v u v₂ u₂

open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped MonObj

namespace TensorCat.Ostrik

section Translation

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]

/-- An algebra of the monoidal opposite as an algebra: the opposite order of the factors. -/
def unmopAlgebra (R : Mon Aᴹᵒᵖ) : Mon A where
  X := unmop R.X
  mon :=
    { one := η[R.X].unmop
      mul := μ[R.X].unmop
      one_mul := congrArg Quiver.Hom.unmop (MonObj.mul_one R.X)
      mul_one := congrArg Quiver.Hom.unmop (MonObj.one_mul R.X)
      mul_assoc := (Iso.inv_comp_eq _).1 (congrArg Quiver.Hom.unmop (MonObj.mul_assoc R.X)).symm }

/-- The algebra is separable when the one in the monoidal opposite is. -/
theorem isSeparableAlgebra_unmopAlgebra {R : Mon Aᴹᵒᵖ} (h : IsSeparableAlgebra R.X) :
    IsSeparableAlgebra (unmopAlgebra R).X := by
  obtain ⟨s, hs, hl, hr⟩ := h
  exact ⟨s.unmop, congrArg Quiver.Hom.unmop hs, congrArg Quiver.Hom.unmop hr,
    congrArg Quiver.Hom.unmop hl⟩

/-- A right module in the monoidal opposite as a left module. -/
@[reducible]
def leftModOfRightModMop (R : Mon Aᴹᵒᵖ) (N : RightMod R.X) : Mod A (unmopAlgebra R).X :=
  letI : ModObj (unmopAlgebra R).X (unmop N.X) :=
    { smul := N.act.unmop
      one_smul := congrArg Quiver.Hom.unmop N.act_one
      mul_smul := congrArg Quiver.Hom.unmop N.act_mul }
  ⟨unmop N.X⟩

/-- Right modules in the monoidal opposite as left modules. -/
def rightModMopToLeftMod (R : Mon Aᴹᵒᵖ) : RightMod R.X ⥤ Mod A (unmopAlgebra R).X where
  obj N := leftModOfRightModMop R N
  map f := Mod.Hom.mk' f.1.unmop (congrArg Quiver.Hom.unmop f.2)
  map_id _ := Mod.hom_ext _ _ rfl
  map_comp _ _ := Mod.hom_ext _ _ rfl

/-- Right modules in the monoidal opposite are the left modules. -/
theorem rightModMopToLeftMod_isEquivalence (R : Mon Aᴹᵒᵖ) :
    (rightModMopToLeftMod R).IsEquivalence where
  faithful := ⟨fun h => RightMod.hom_ext (Quiver.Hom.unmop_inj (congrArg Mod.Hom.hom h))⟩
  full := ⟨fun g => ⟨⟨g.hom.mop, Quiver.Hom.unmop_inj g.isModHom.smul_hom⟩,
    Mod.hom_ext _ _ rfl⟩⟩
  essSurj := ⟨fun Y =>
    ⟨{ X := mop Y.X
       act := (ModObj.smul (M := (unmopAlgebra R).X) (X := Y.X)).mop
       act_one := Quiver.Hom.unmop_inj (ModObj.one_smul_self (unmopAlgebra R).X Y.X)
       act_mul := Quiver.Hom.unmop_inj (ModObj.mul_smul_self (unmopAlgebra R).X Y.X) },
      ⟨Iso.refl _⟩⟩⟩

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

/-- Right modules in the monoidal opposite as left modules, commuting with the actions. -/
@[instance_reducible]
def rightModMopToLeftModLeftLinear (R : Mon Aᴹᵒᵖ) :
    (rightModMopToLeftMod R).LeftLinear Aᴹᵒᵖ where
  μₗ c N := Mod.Hom.mk' (𝟙 (unmop N.X ⊗ unmop c)) (by
    change _ ≫ 𝟙 _ = _ ◁ 𝟙 _ ≫ _
    erw [Category.comp_id, whiskerLeft_id, Category.id_comp]
    rfl)
  δₗ c N := Mod.Hom.mk' (𝟙 (unmop N.X ⊗ unmop c)) (by
    change _ ≫ 𝟙 _ = _ ◁ 𝟙 _ ≫ _
    erw [Category.comp_id, whiskerLeft_id, Category.id_comp]
    rfl)
  μₗ_naturality_left {c c'} f N := Mod.hom_ext _ _
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  μₗ_naturality_right c _ _ f := Mod.hom_ext _ _
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  μₗ_associativity c c' N := Mod.hom_ext _ _ (by
    change 𝟙 _ ≫ (α_ (unmop N.X) (unmop c') (unmop c)).inv =
      (α_ (unmop N.X) (unmop c') (unmop c)).inv ≫ 𝟙 (unmop N.X ⊗ unmop c') ▷ unmop c ≫ 𝟙 _
    rw [id_whiskerRight, Category.id_comp, Category.comp_id, Category.comp_id])
  μₗ_unitality N := Mod.hom_ext _ _ (by
    change (ρ_ (unmop N.X)).hom = 𝟙 _ ≫ (ρ_ (unmop N.X)).hom
    rw [Category.id_comp])
  δₗ_naturality_left {c c'} f N := Mod.hom_ext _ _
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  δₗ_naturality_right c _ _ f := Mod.hom_ext _ _
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  δₗ_associativity c c' N := Mod.hom_ext _ _ (by
    change 𝟙 _ ≫ (α_ (unmop N.X) (unmop c') (unmop c)).inv =
      (α_ (unmop N.X) (unmop c') (unmop c)).inv ≫ 𝟙 _ ≫ 𝟙 (unmop N.X ⊗ unmop c') ▷ unmop c
    rw [id_whiskerRight, Category.id_comp, Category.comp_id, Category.comp_id])
  δₗ_unitality_inv N := Mod.hom_ext _ _ (by
    change (ρ_ (unmop N.X)).inv = (ρ_ (unmop N.X)).inv ≫ 𝟙 _
    rw [Category.comp_id])
  μₗ_comp_δₗ c N := Mod.hom_ext _ _ (Category.comp_id _)
  δₗ_comp_μₗ c N := Mod.hom_ext _ _ (Category.comp_id _)

end Translation

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {A : Type u} [Category.{v} A]
  [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  [IsMultifusion k A]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  [IsLinearRightAction k A M]

attribute [local instance] mopPreadditiveStructure mopLinearStructure
  MonoidalLeftAction.monoidalOppositeLeftAction

/-- **Ostrik's theorem for right module categories over a multifusion category**: a finite
semisimple one in characteristic `0` is, as a linear module category, the category of left
modules of a separable algebra. -/
theorem exists_isSeparableAlgebra_leftMod_equivalence [IsFiniteAbelian k M] [IsSemisimple M] :
    ∃ R : Mon A, IsSeparableAlgebra R.X ∧
      ∃ (F : M ⥤ Mod A R.X) (_ : F.RightLinear A), F.Additive ∧
        (∀ {X Y : M} (f : X ⟶ Y) (r : k), F.map (r • f) = r • F.map f) ∧ F.IsEquivalence := by
  have := unmopFunctor_additive A
  have := unmopFunctor_linear A k
  have : IsMultifusion k Aᴹᵒᵖ := IsMultifusion.mop k
  have : MonoidalPreadditive Aᴹᵒᵖ := monoidalPreadditive_mop
  have : MonoidalLinear k Aᴹᵒᵖ := monoidalLinear_mop k
  have : ActionLinear k Aᴹᵒᵖ M := RightAction.actionLinear_mop k
  obtain ⟨R, hR, F, hF, hadd, hlin, heq⟩ :=
    exists_isSeparableAlgebra_rightMod_equivalence_of_isMultifusion k (C := Aᴹᵒᵖ) (M := M)
  let _ := rightModMopToLeftModLeftLinear R
  let _ : (F ⋙ rightModMopToLeftMod R).LeftLinear Aᴹᵒᵖ := inferInstance
  have := rightModMopToLeftMod_isEquivalence R
  refine ⟨unmopAlgebra R, isSeparableAlgebra_unmopAlgebra hR, F ⋙ rightModMopToLeftMod R,
    rightLinearOfMop _, ⟨fun {X Y f g} => ?_⟩, fun {X Y} f r => ?_, inferInstance⟩
  · refine Mod.hom_ext _ _ ?_
    change (F.map (f + g)).1.unmop = (F.map f).1.unmop + (F.map g).1.unmop
    rw [hadd.map_add]
    exact (unmopFunctor A).map_add
  · refine Mod.hom_ext _ _ ?_
    change (F.map (r • f)).1.unmop = r • (F.map f).1.unmop
    rw [hlin.map_smul]
    exact (unmopFunctor A).map_smul (R := k) _ _

end TensorCat.Ostrik
