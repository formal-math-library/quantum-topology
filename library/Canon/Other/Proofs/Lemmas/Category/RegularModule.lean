import Canon.Other.Proofs.Category.Fusion.DualCategory
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The regular module category and its dual

A rigid linear monoidal category is a module category over itself by the tensor product, exact
when it is locally finite. Its dual category is the category itself with the tensor product
reversed: the functor `X ↦ - ⊗ X` is a monoidal equivalence.

## Main definitions

* `Canon.regularDual`: the monoidal functor `Cᴹᵒᵖ ⥤ ModuleFunctor k C C C`.

## Main results

* `Canon.isExactModuleCategory_self`
* `Canon.regularDual_isEquivalence`
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Functor.LaxLeftLinear
  Functor.OplaxLeftLinear

namespace Canon

universe w v u

section

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

theorem isBilinearAction_self : IsBilinearAction k C C where
  add_actionHomLeft f g _ := MonoidalPreadditive.add_whiskerRight f g
  smul_actionHomLeft r _ _ f m := MonoidalLinear.smul_whiskerRight r f m
  actionHomRight_add _ _ _ f g := MonoidalPreadditive.whiskerLeft_add f g
  actionHomRight_smul r c _ _ f := MonoidalLinear.whiskerLeft_smul c r f

variable [RigidCategory C]

/-- The module structure of tensoring on the right by a fixed object. -/
@[instance_reducible]
def tensorRightLeftLinear (X : C) : (tensorRight X).LeftLinear C where
  μₗ c m := (α_ c m X).inv
  δₗ c m := (α_ c m X).hom
  μₗ_comp_δₗ c m := (α_ c m X).inv_hom_id
  δₗ_comp_μₗ c m := (α_ c m X).hom_inv_id

/-- Tensoring on the right by a fixed object, as a module functor of the regular module
category. -/
def regularModuleFunctor (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C] (X : C) :
    ModuleFunctor k C C C where
  functor := tensorRight X
  leftLinear := tensorRightLeftLinear X
  rightExact := by
    have : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
      (tensorRightAdjunction X Xᘁ).leftAdjoint_preservesColimits
    infer_instance

@[simp]
theorem regularModuleFunctor_δₗ (X c m : C) :
    δₗ (regularModuleFunctor k X).functor c m = (α_ c m X).hom :=
  rfl

variable (k C) in
/-- The functor `X ↦ - ⊗ X` from the monoidal opposite to the dual category of the regular module
category. -/
def regularDual : Cᴹᵒᵖ ⥤ ModuleFunctor k C C C where
  obj X := regularModuleFunctor k X.unmop
  map f :=
    { natTrans := (tensoringRight C).map f.unmop
      comm := fun c m => by
        change _ ◁ f.unmop ≫ (α_ c m _).hom = (α_ c m _).hom ≫ c ◁ (m ◁ f.unmop)
        simp }
  map_id X := by ext m; simp [regularModuleFunctor]
  map_comp f g := by ext m; simp [regularModuleFunctor]

variable (k C) in
/-- The monoidal structure of `regularDual`. -/
def regularDualCore : (regularDual k C).CoreMonoidal where
  εIso := ModuleFunctor.isoMk (rightUnitorNatIso C).symm fun c m => by
    change (ρ_ (c ⊗ m)).inv ≫ (α_ c m (𝟙_ C)).hom = 𝟙 _ ≫ c ◁ (ρ_ m).inv
    simp
  μIso X Y :=
    ModuleFunctor.isoMk (NatIso.ofComponents (fun m => α_ m Y.unmop X.unmop) fun f => by
      change f ▷ Y.unmop ▷ X.unmop ≫ (α_ _ _ _).hom = (α_ _ _ _).hom ≫ f ▷ (Y.unmop ⊗ X.unmop)
      simp) fun c m => by
      change (α_ (c ⊗ m) Y.unmop X.unmop).hom ≫ (α_ c m (Y.unmop ⊗ X.unmop)).hom =
        ((α_ c m Y.unmop).hom ▷ X.unmop ≫ (α_ c (m ⊗ Y.unmop) X.unmop).hom) ≫
          c ◁ (α_ m Y.unmop X.unmop).hom
      simp
  μIso_hom_natural_left f Z := by
    ext m
    change (m ⊗ _) ◁ f.unmop ≫ (α_ _ _ _).hom = (α_ _ _ _).hom ≫ m ◁ (_ ◁ f.unmop)
    simp
  μIso_hom_natural_right Z f := by
    ext m
    change (m ◁ f.unmop) ▷ _ ≫ (α_ _ _ _).hom = (α_ _ _ _).hom ≫ m ◁ (f.unmop ▷ _)
    simp
  associativity X Y Z := by
    ext m
    change (α_ (m ⊗ Z.unmop) Y.unmop X.unmop).hom ≫ (α_ m Z.unmop (Y.unmop ⊗ X.unmop)).hom ≫
        m ◁ (α_ Z.unmop Y.unmop X.unmop).inv =
      𝟙 _ ≫ (α_ m Z.unmop Y.unmop).hom ▷ X.unmop ≫ (α_ m (Z.unmop ⊗ Y.unmop) X.unmop).hom
    simp
  left_unitality X := by
    ext m
    change 𝟙 _ = (ρ_ (m ⊗ X.unmop)).inv ≫ (α_ m X.unmop (𝟙_ C)).hom ≫ m ◁ (ρ_ X.unmop).hom
    simp
  right_unitality X := by
    ext m
    change 𝟙 _ = (ρ_ m).inv ▷ X.unmop ≫ (α_ m (𝟙_ C) X.unmop).hom ≫ m ◁ (λ_ X.unmop).hom
    simp

instance : (regularDual k C).Monoidal :=
  (regularDualCore k C).toMonoidal

/-- A module endofunctor of the regular module category is tensoring on the right by its value at
the unit object. -/
def evalUnitIso (F : ModuleFunctor k C C C) :
    (regularDual k C).obj (.mop (F.functor.obj (𝟙_ C))) ≅ F :=
  ModuleFunctor.isoMk
    (NatIso.ofComponents
      (fun m => (Functor.LeftLinear.μₗIso F.functor m (𝟙_ C) : _) ≪≫ F.functor.mapIso (ρ_ m))
      fun {m m'} f => by
        change f ▷ _ ≫ μₗ F.functor m' (𝟙_ C) ≫ F.functor.map (ρ_ m').hom =
          (μₗ F.functor m (𝟙_ C) ≫ F.functor.map (ρ_ m).hom) ≫ F.functor.map f
        have h : f ▷ F.functor.obj (𝟙_ C) ≫ μₗ F.functor m' (𝟙_ C) =
            μₗ F.functor m (𝟙_ C) ≫ F.functor.map (f ▷ 𝟙_ C) :=
          μₗ_naturality_left F.functor f (𝟙_ C)
        rw [reassoc_of% h]
        simp [← Functor.map_comp])
    fun c m => by
      change (μₗ F.functor (c ⊗ m) (𝟙_ C) ≫ F.functor.map (ρ_ (c ⊗ m)).hom) ≫
          δₗ F.functor c m =
        (α_ c m (F.functor.obj (𝟙_ C))).hom ≫
          c ◁ (μₗ F.functor m (𝟙_ C) ≫ F.functor.map (ρ_ m).hom)
      have h₁ : μₗ F.functor (c ⊗ m) (𝟙_ C) ≫ F.functor.map (α_ c m (𝟙_ C)).hom =
          (α_ c m (F.functor.obj (𝟙_ C))).hom ≫ c ◁ μₗ F.functor m (𝟙_ C) ≫
            μₗ F.functor c (m ⊗ 𝟙_ C) :=
        μₗ_associativity F.functor c m (𝟙_ C)
      have h₂ : F.functor.map (c ◁ (ρ_ m).hom) ≫ δₗ F.functor c m =
          δₗ F.functor c (m ⊗ 𝟙_ C) ≫ c ◁ F.functor.map (ρ_ m).hom :=
        δₗ_naturality_right F.functor c (ρ_ m).hom
      have h₃ : μₗ F.functor c (m ⊗ 𝟙_ C) ≫ δₗ F.functor c (m ⊗ 𝟙_ C) = 𝟙 _ :=
        Functor.LeftLinear.μₗ_comp_δₗ F.functor c (m ⊗ 𝟙_ C)
      rw [rightUnitor_tensor_hom, Functor.map_comp, Category.assoc, Category.assoc, h₂,
        reassoc_of% h₁, reassoc_of% h₃, MonoidalCategory.whiskerLeft_comp]

theorem regularDual_isEquivalence : (regularDual k C).IsEquivalence where
  faithful := ⟨fun {X Y f g} h => by
    have h' := congrArg (fun t => t.natTrans.app (𝟙_ C)) h
    exact Quiver.Hom.unmop_inj ((MonoidalCategory.whiskerLeft_iff f.unmop g.unmop).mp h')⟩
  full := ⟨fun {X Y} ν => by
    let ν' : ∀ m : C, m ⊗ X.unmop ⟶ m ⊗ Y.unmop := fun m => ν.natTrans.app m
    let g : X.unmop ⟶ Y.unmop := (λ_ X.unmop).inv ≫ ν' (𝟙_ C) ≫ (λ_ Y.unmop).hom
    refine ⟨g.mop, ModuleFunctor.hom_ext fun m => ?_⟩
    change m ◁ g = ν' m
    have hc : ν' (m ⊗ 𝟙_ C) ≫ (α_ m (𝟙_ C) Y.unmop).hom =
        (α_ m (𝟙_ C) X.unmop).hom ≫ m ◁ ν' (𝟙_ C) := ν.comm m (𝟙_ C)
    have hn : (ρ_ m).hom ▷ X.unmop ≫ ν' m = ν' (m ⊗ 𝟙_ C) ≫ (ρ_ m).hom ▷ Y.unmop :=
      ν.natTrans.naturality (ρ_ m).hom
    rw [← cancel_epi ((ρ_ m).hom ▷ X.unmop), hn, ← MonoidalCategory.triangle m Y.unmop,
      reassoc_of% hc, ← MonoidalCategory.triangle m X.unmop, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
    simp [g]⟩
  essSurj := ⟨fun F => ⟨_, ⟨evalUnitIso F⟩⟩⟩

end

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

theorem isModuleCategory_self [IsLocallyFinite k C] : IsModuleCategory k C C :=
  { isBilinearAction_self (k := k) (C := C), (inferInstance : IsLocallyFinite k C) with
    preservesFiniteLimits := fun m => by
      have : PreservesLimitsOfSize.{0, 0} (tensorRight m) :=
        (tensorRightAdjunction (ᘁm) m).rightAdjoint_preservesLimits
      exact inferInstanceAs (PreservesFiniteLimits (tensorRight m))
    preservesFiniteColimits := fun m => by
      have : PreservesColimitsOfSize.{0, 0} (tensorRight m) :=
        (tensorRightAdjunction m mᘁ).leftAdjoint_preservesColimits
      exact inferInstanceAs (PreservesFiniteColimits (tensorRight m)) }

theorem isExactModuleCategory_self [IsLocallyFinite k C] : IsExactModuleCategory k C C :=
  { isModuleCategory_self (k := k) (C := C) with
    projective_actionObj := fun P _ m =>
      have : (tensorRight mᘁ).IsLeftAdjoint := (tensorRightAdjunction mᘁ mᘁᘁ).isLeftAdjoint
      (tensorRightAdjunction m mᘁ).map_projective P inferInstance }

end Canon
