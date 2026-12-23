import Canon.TensorCat.ModuleEnd
import Canon.Lemmas.TensorCat.Functor
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# The dual category of the regular module category

A monoidal category `C` acts on itself by the tensor product. For a `k`-linear monoidal category
`C` in which tensoring on the right with an object preserves finite colimits, right
multiplication `X ↦ (- ⊗ X)` is a tensor equivalence from `C` to the monoidal opposite of the
dual category `TensorCat.ModuleEnd k C C` of this regular module category.

* `TensorCat.rightMul k C X`: the module endofunctor `- ⊗ X`.
* `TensorCat.rightMulFunctor k C`: the functor `C ⥤ (ModuleEnd k C C)ᴹᵒᵖ`, with its monoidal
  structure `TensorCat.rightMulMonoidal`.
* `TensorCat.isTensorEquivalent_mop_moduleEnd_self`: it is a tensor equivalence.
* `TensorCat.isExactModuleCategory_self`: the regular module category of a multitensor
  category is an exact module category, since a rigid monoidal category acting on itself is
  exact in the first variable and sends projective objects to projective objects.
* `TensorCat.id_unit_ne_zero_of_faithful_mop_moduleEnd`: if the unit object of `C` is zero,
  every module category over `C` with a bilinear action consists of zero objects and its dual
  category has a zero unit object; so the unit object of `C` is not zero when the dual of some
  module category receives a faithful monoidal functor from a category with non-zero unit.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

universe w v u v₁ u₁ v₂ u₂ v₃ u₃

section Structure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Tensoring on the right with an object commutes with the regular action through the
associativity constraint: `c ⊗ (m ⊗ X) ≅ (c ⊗ m) ⊗ X`. -/
@[instance_reducible]
def tensorRightLeftLinear (X : C) : (tensorRight X).LeftLinear C where
  μₗ c m := (α_ c m X).inv
  δₗ c m := (α_ c m X).hom
  μₗ_naturality_left := by intros; simp
  μₗ_naturality_right := by intros; simp
  μₗ_associativity := by intros; simp
  μₗ_unitality := by intros; simp
  δₗ_naturality_left := by intros; simp
  δₗ_naturality_right := by intros; simp
  δₗ_associativity := by intros; simp
  δₗ_unitality_inv := by intros; simp
  μₗ_comp_δₗ := by intros; simp
  δₗ_comp_μₗ := by intros; simp

/-- The oplax lineator `(c ⊗ m) ⊗ X ⟶ c ⊗ (m ⊗ X)` of `- ⊗ X` for the regular action is the
associator. -/
@[simp]
theorem δₗ_tensorRight (X c m : C) :
    letI := tensorRightLeftLinear X
    δₗ (tensorRight X) c m = (α_ c m X).hom := rfl

/-- The lax lineator `c ⊗ (m ⊗ X) ⟶ (c ⊗ m) ⊗ X` of `- ⊗ X` for the regular action is the inverse
associator. -/
@[simp]
theorem μₗ_tensorRight (X c m : C) :
    letI := tensorRightLeftLinear X
    μₗ (tensorRight X) c m = (α_ c m X).inv := rfl

/-- A family of morphisms `n m : m ⊗ X ⟶ m ⊗ Y` that is natural in `m` and compatible with the
associativity constraint is left whiskering by a single morphism `X ⟶ Y`, read off from the
component at the unit object. -/
theorem eq_whiskerLeft_of_module {X Y : C} (n : ∀ m : C, m ⊗ X ⟶ m ⊗ Y)
    (hnat : ∀ {m m' : C} (f : m ⟶ m'), f ▷ X ≫ n m' = n m ≫ f ▷ Y)
    (hmod : ∀ c m : C, (α_ c m X).hom ≫ c ◁ n m = n (c ⊗ m) ≫ (α_ c m Y).hom) (m : C) :
    n m = m ◁ ((λ_ X).inv ≫ n (𝟙_ C) ≫ (λ_ Y).hom) := by
  have h3 : n (m ⊗ 𝟙_ C) = (α_ m (𝟙_ C) X).hom ≫ m ◁ n (𝟙_ C) ≫ (α_ m (𝟙_ C) Y).inv := by
    rw [← Category.assoc, hmod m (𝟙_ C)]
    simp
  have h4 : n m = (ρ_ m).inv ▷ X ≫ n (m ⊗ 𝟙_ C) ≫ (ρ_ m).hom ▷ Y := by
    rw [← hnat (ρ_ m).hom]
    simp
  rw [h4, h3]
  simp

end Structure

section Regular

variable (k : Type w) [Ring k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

variable [∀ X : C, PreservesFiniteColimits (tensorRight X)]

/-- Right multiplication by an object `X`, as a module endofunctor of the regular module
category: the functor `- ⊗ X` with the associativity constraint as module structure. -/
def rightMul (X : C) : ModuleEnd k C C where
  toFunctor := tensorRight X
  additive := inferInstance
  linear := inferInstance
  preservesFiniteColimits := inferInstance
  leftLinear := tensorRightLeftLinear X

/-- Right multiplication by `X` sends an object `m` to `m ⊗ X`. -/
@[simp]
theorem rightMul_toFunctor_obj (X m : C) : (rightMul k C X).toFunctor.obj m = m ⊗ X := rfl

/-- Right multiplication by `X` sends a morphism `f` to the right whiskering `f ▷ X`. -/
@[simp]
theorem rightMul_toFunctor_map (X : C) {m m' : C} (f : m ⟶ m') :
    (rightMul k C X).toFunctor.map f = f ▷ X := rfl

/-- The oplax lineator `(c ⊗ m) ⊗ X ⟶ c ⊗ (m ⊗ X)` of right multiplication by `X` is the
associator. -/
@[simp]
theorem δₗ_rightMul (X c m : C) : δₗ (rightMul k C X).toFunctor c m = (α_ c m X).hom := rfl

/-- The lax lineator `c ⊗ (m ⊗ X) ⟶ (c ⊗ m) ⊗ X` of right multiplication by `X` is the inverse
associator. -/
@[simp]
theorem μₗ_rightMul (X c m : C) : μₗ (rightMul k C X).toFunctor c m = (α_ c m X).inv := rfl

/-- A morphism `f : X ⟶ Y` gives the morphism `- ⊗ X ⟶ - ⊗ Y` of module endofunctors with
components `m ◁ f`. -/
def rightMulMap {X Y : C} (f : X ⟶ Y) : rightMul k C X ⟶ rightMul k C Y :=
  ⟨{ app := fun m => m ◁ f
     naturality := fun m m' g => by
      change g ▷ X ≫ m' ◁ f = m ◁ f ≫ g ▷ Y
      exact (whisker_exchange g f).symm },
    fun c m => by
      change (α_ c m X).hom ≫ c ◁ m ◁ f = (c ⊗ m) ◁ f ≫ (α_ c m Y).hom
      simp⟩

/-- The component at `m` of the morphism of module endofunctors induced by `f : X ⟶ Y` is the left
whiskering `m ◁ f`. -/
@[simp]
theorem natTrans_rightMulMap_app {X Y : C} (f : X ⟶ Y) (m : C) :
    (ModuleEnd.natTrans (rightMulMap k C f)).app m = m ◁ f := rfl

/-- Right multiplication, as a functor from `C` to the monoidal opposite of the dual category
of the regular module category. -/
def rightMulFunctor : C ⥤ (ModuleEnd k C C)ᴹᵒᵖ where
  obj X := mop (rightMul k C X)
  map f := (rightMulMap k C f).mop
  map_id X := by
    apply Quiver.Hom.unmop_inj
    ext m
    simp
  map_comp f g := by
    apply Quiver.Hom.unmop_inj
    ext m
    simp

/-- The right multiplication functor sends `X` to right multiplication by `X`, read in the
monoidal opposite. -/
@[simp]
theorem rightMulFunctor_obj (X : C) : (rightMulFunctor k C).obj X = mop (rightMul k C X) := rfl

/-- The right multiplication functor sends `f` to the morphism of module endofunctors induced by
`f`, read in the monoidal opposite. -/
@[simp]
theorem rightMulFunctor_map {X Y : C} (f : X ⟶ Y) :
    (rightMulFunctor k C).map f = (rightMulMap k C f).mop := rfl

/-- The identity functor is right multiplication by the unit object. -/
def rightMulUnitIso : 𝟙_ (ModuleEnd k C C) ≅ rightMul k C (𝟙_ C) :=
  ModuleEnd.isoMk (NatIso.ofComponents (fun m => (ρ_ m).symm) (by
    intro m m' f
    change f ≫ (ρ_ m').inv = (ρ_ m).inv ≫ f ▷ 𝟙_ C
    simp)) (fun c m => by
      change 𝟙 _ ≫ c ◁ (ρ_ m).inv = (ρ_ (c ⊗ m)).inv ≫ (α_ c m (𝟙_ C)).hom
      simp)

/-- The component at `m` of the isomorphism from the identity functor to right multiplication by
the unit object is the inverse right unitor of `m`. -/
@[simp]
theorem natTrans_rightMulUnitIso_hom_app (m : C) :
    (ModuleEnd.natTrans (rightMulUnitIso k C).hom).app m = (ρ_ m).inv := rfl

/-- The component at `m` of the isomorphism from right multiplication by the unit object to the
identity functor is the right unitor of `m`. -/
@[simp]
theorem natTrans_rightMulUnitIso_inv_app (m : C) :
    (ModuleEnd.natTrans (rightMulUnitIso k C).inv).app m = (ρ_ m).hom := rfl

/-- Right multiplication by `X` followed by right multiplication by `Y` is right
multiplication by `X ⊗ Y`. -/
def rightMulTensorIso (X Y : C) : rightMul k C Y ⊗ rightMul k C X ≅ rightMul k C (X ⊗ Y) :=
  ModuleEnd.isoMk (NatIso.ofComponents (fun m => α_ m X Y) (by
    intro m m' f
    change (f ▷ X) ▷ Y ≫ (α_ m' X Y).hom = (α_ m X Y).hom ≫ f ▷ (X ⊗ Y)
    simp)) (fun c m => by
      change ((α_ c m X).hom ▷ Y ≫ (α_ c (m ⊗ X) Y).hom) ≫ c ◁ (α_ m X Y).hom =
        (α_ (c ⊗ m) X Y).hom ≫ (α_ c m (X ⊗ Y)).hom
      simp)

/-- The component at `m` of the isomorphism from the composite of the right multiplications by `X`
and `Y` to right multiplication by `X ⊗ Y` is the associator `(m ⊗ X) ⊗ Y ⟶ m ⊗ (X ⊗ Y)`. -/
@[simp]
theorem natTrans_rightMulTensorIso_hom_app (X Y m : C) :
    (ModuleEnd.natTrans (rightMulTensorIso k C X Y).hom).app m = (α_ m X Y).hom := rfl

/-- The component at `m` of the isomorphism from right multiplication by `X ⊗ Y` to the composite
of the right multiplications by `X` and `Y` is the inverse associator `m ⊗ (X ⊗ Y) ⟶ (m ⊗ X) ⊗ Y`.
-/
@[simp]
theorem natTrans_rightMulTensorIso_inv_app (X Y m : C) :
    (ModuleEnd.natTrans (rightMulTensorIso k C X Y).inv).app m = (α_ m X Y).inv := rfl

/-- The monoidal structure of right multiplication: `(- ⊗ X) ⊗ Y ≅ - ⊗ (X ⊗ Y)` and
`- ≅ - ⊗ 𝟙`. -/
def rightMulCoreMonoidal : (rightMulFunctor k C).CoreMonoidal where
  εIso := (rightMulUnitIso k C).mop
  μIso X Y := (rightMulTensorIso k C X Y).mop
  μIso_hom_natural_left := by
    intro X Y f X'
    apply Quiver.Hom.unmop_inj
    ext m
    simp
  μIso_hom_natural_right := by
    intro X Y X' f
    apply Quiver.Hom.unmop_inj
    ext m
    simp
  associativity := by
    intro X Y Z
    apply Quiver.Hom.unmop_inj
    ext m
    simp
  left_unitality := by
    intro X
    apply Quiver.Hom.unmop_inj
    ext m
    simp
  right_unitality := by
    intro X
    apply Quiver.Hom.unmop_inj
    ext m
    simp

instance rightMulMonoidal : (rightMulFunctor k C).Monoidal :=
  (rightMulCoreMonoidal k C).toMonoidal

instance rightMulFunctor_additive : (rightMulFunctor k C).Additive where
  map_add := by
    intro X Y f g
    apply Quiver.Hom.unmop_inj
    ext m
    change m ◁ (f + g) = m ◁ f + m ◁ g
    exact MonoidalPreadditive.whiskerLeft_add f g

instance rightMulFunctor_linear : (rightMulFunctor k C).Linear k where
  map_smul := by
    intro X Y f r
    apply Quiver.Hom.unmop_inj
    ext m
    change m ◁ (r • f) = r • m ◁ f
    exact MonoidalLinear.whiskerLeft_smul m r f

instance rightMulFunctor_faithful : (rightMulFunctor k C).Faithful where
  map_injective := by
    intro X Y f g h
    have h1 := congrArg (fun φ => (ModuleEnd.natTrans φ.unmop).app (𝟙_ C)) h
    have h2 : 𝟙_ C ◁ f = 𝟙_ C ◁ g := h1
    rw [id_whiskerLeft, id_whiskerLeft] at h2
    simpa using h2

/-- A morphism of module endofunctors between right multiplications is determined by its
component at the unit object. -/
theorem natTrans_app_eq_whiskerLeft {X Y : C} (ν : rightMul k C X ⟶ rightMul k C Y) (m : C) :
    (ModuleEnd.natTrans ν).app m =
      m ◁ ((λ_ X).inv ≫ (ModuleEnd.natTrans ν).app (𝟙_ C) ≫ (λ_ Y).hom) :=
  eq_whiskerLeft_of_module (fun m => (ModuleEnd.natTrans ν).app m)
    (fun f => (ModuleEnd.natTrans ν).naturality f) (fun c m => ModuleEnd.δₗ_natTrans ν c m) m

instance rightMulFunctor_full : (rightMulFunctor k C).Full where
  map_surjective := by
    intro X Y φ
    refine ⟨(λ_ X).inv ≫ (ModuleEnd.natTrans φ.unmop).app (𝟙_ C) ≫ (λ_ Y).hom, ?_⟩
    apply Quiver.Hom.unmop_inj
    ext m
    exact (natTrans_app_eq_whiskerLeft k C φ.unmop m).symm

/-- Every module endofunctor `F` of the regular module category is isomorphic to right
multiplication by its value `F 𝟙` on the unit object, through
`m ⊗ F 𝟙 ≅ F (m ⊗ 𝟙) ≅ F m`. -/
def rightMulObjIso (F : ModuleEnd k C C) :
    rightMul k C (F.toFunctor.obj (𝟙_ C)) ≅ F :=
  ModuleEnd.isoMk (NatIso.ofComponents
    (fun m => μₗIso F.toFunctor m (𝟙_ C) ≪≫ F.toFunctor.mapIso (ρ_ m)) (by
      intro m m' f
      change f ▷ F.toFunctor.obj (𝟙_ C) ≫ μₗ F.toFunctor m' (𝟙_ C) ≫
          F.toFunctor.map (ρ_ m').hom =
        (μₗ F.toFunctor m (𝟙_ C) ≫ F.toFunctor.map (ρ_ m).hom) ≫ F.toFunctor.map f
      have h := μₗ_naturality_left F.toFunctor f (𝟙_ C)
      change f ▷ F.toFunctor.obj (𝟙_ C) ≫ μₗ F.toFunctor m' (𝟙_ C) =
        μₗ F.toFunctor m (𝟙_ C) ≫ F.toFunctor.map (f ▷ 𝟙_ C) at h
      rw [reassoc_of% h, Category.assoc, ← F.toFunctor.map_comp, ← F.toFunctor.map_comp,
        rightUnitor_naturality]))
    (fun c m => by
      change (α_ c m (F.toFunctor.obj (𝟙_ C))).hom ≫
          c ◁ (μₗ F.toFunctor m (𝟙_ C) ≫ F.toFunctor.map (ρ_ m).hom) =
        (μₗ F.toFunctor (c ⊗ m) (𝟙_ C) ≫ F.toFunctor.map (ρ_ (c ⊗ m)).hom) ≫
          δₗ F.toFunctor c m
      have h1 := μₗ_associativity F.toFunctor c m (𝟙_ C)
      change μₗ F.toFunctor (c ⊗ m) (𝟙_ C) ≫ F.toFunctor.map (α_ c m (𝟙_ C)).hom =
        (α_ c m (F.toFunctor.obj (𝟙_ C))).hom ≫ c ◁ μₗ F.toFunctor m (𝟙_ C) ≫
          μₗ F.toFunctor c (m ⊗ 𝟙_ C) at h1
      have h2 := μₗ_naturality_right F.toFunctor c (ρ_ m).hom
      change c ◁ F.toFunctor.map (ρ_ m).hom ≫ μₗ F.toFunctor c m =
        μₗ F.toFunctor c (m ⊗ 𝟙_ C) ≫ F.toFunctor.map (c ◁ (ρ_ m).hom) at h2
      have h3 : (ρ_ (c ⊗ m)).hom = (α_ c m (𝟙_ C)).hom ≫ c ◁ (ρ_ m).hom := by simp
      rw [h3, F.toFunctor.map_comp]
      simp only [Category.assoc]
      rw [reassoc_of% h1, ← reassoc_of% h2, μₗ_comp_δₗ]
      simp)

instance rightMulFunctor_essSurj : (rightMulFunctor k C).EssSurj where
  mem_essImage F := ⟨F.unmop.toFunctor.obj (𝟙_ C), ⟨(rightMulObjIso k C F.unmop).mop⟩⟩

instance rightMulFunctor_isEquivalence : (rightMulFunctor k C).IsEquivalence where

/-- **The dual of the regular module category.** A linear monoidal category in which
tensoring on the right preserves finite colimits is tensor equivalent to the monoidal opposite
of the dual category of its regular module category, by right multiplication. -/
theorem isTensorEquivalent_mop_moduleEnd_self {k : Type w} [Field k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [∀ X : C, PreservesFiniteColimits (tensorRight X)] :
    IsTensorEquivalent k C (ModuleEnd k C C)ᴹᵒᵖ :=
  ⟨rightMulFunctor k C, inferInstance, IsTensorFunctor.of_isEquivalence (rightMulFunctor k C),
    inferInstance⟩

end Regular

section Rigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- In a rigid monoidal category tensoring on the right with an object preserves finite
colimits: it is a left adjoint. -/
theorem preservesFiniteColimits_tensorRight (X : C) :
    PreservesFiniteColimits (tensorRight X) := by
  have : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    (tensorRightAdjunction X (Xᘁ)).leftAdjoint_preservesColimits
  exact PreservesFiniteColimits.mk fun J _ _ => inferInstance

/-- In a rigid monoidal category tensoring on the right with an object preserves finite
limits: it is a right adjoint. -/
theorem preservesFiniteLimits_tensorRight (X : C) :
    PreservesFiniteLimits (tensorRight X) := by
  have : PreservesLimitsOfSize.{0, 0} (tensorRight X) :=
    (tensorRightAdjunction (ᘁX) X).rightAdjoint_preservesLimits
  exact PreservesFiniteLimits.mk fun J _ _ => inferInstance

/-- In a rigid monoidal category the tensor product of a projective object with any object is
projective: tensoring on the right is left adjoint to a functor that preserves
epimorphisms. -/
theorem projective_tensorObj_of_projective (P m : C) (hP : Projective P) :
    Projective (P ⊗ m) := by
  have : (tensorRight (mᘁ)).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction (tensorRightAdjunction (mᘁ) ((mᘁ)ᘁ))
  exact (tensorRightAdjunction m (mᘁ)).map_projective P hP

end Rigid

section RegularExact

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- The regular module category of a multitensor category, the category acting on itself by
the tensor product, is an exact module category: the tensor product is exact in each variable,
and the product of a projective object with any object is projective, by rigidity. -/
theorem isExactModuleCategory_self [IsMultitensor k C] : IsExactModuleCategory k C C := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := C)
  exact
    { toIsLocallyFinite := inferInstance
      toActionLinear := actionLinear_self k C
      preservesFiniteLimits_actionRight := fun m => preservesFiniteLimits_tensorRight m
      preservesFiniteColimits_actionRight := fun m => preservesFiniteColimits_tensorRight m
      projective_actionObj := fun P m hP => projective_tensorObj_of_projective P m hP }

end RegularExact

section UnitZero

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [ActionLinear k C M]

include k in
/-- If the identity of the unit object of `C` is zero, so is the identity of every object of a
category on which `C` acts bilinearly. -/
theorem id_eq_zero_of_id_unit_eq_zero (h : 𝟙 (𝟙_ C) = 0) (m : M) : 𝟙 m = 0 := by
  have h1 : 𝟙 (𝟙_ C ⊙ₗ m) = 0 := by
    rw [← id_actionHomLeft, h, ActionLinear.zero_actionHomLeft k]
  calc 𝟙 m = (λₗ[C] m).inv ≫ 𝟙 (𝟙_ C ⊙ₗ m) ≫ (λₗ[C] m).hom := by simp
    _ = 0 := by rw [h1, zero_comp, comp_zero]

/-- If the identity of the unit object of `C` is zero, so is the identity of the unit object
of the dual category of a module category over `C`. -/
theorem id_unit_moduleEnd_eq_zero (M : Type u₂) [Category.{v₂} M] [Preadditive M]
    [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M] (h : 𝟙 (𝟙_ C) = 0) :
    𝟙 (𝟙_ (ModuleEnd k C M)) = 0 := by
  ext m
  exact id_eq_zero_of_id_unit_eq_zero k h m

/-- If the monoidal opposite of the dual category of a module category over `C` receives a
faithful additive monoidal functor from a category `D` whose unit object is not zero, then the
unit object of `C` is not zero. -/
theorem id_unit_ne_zero_of_faithful_mop_moduleEnd
    {D : Type u₃} [Category.{v₃} D] [Preadditive D] [MonoidalCategory D]
    (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
    [ActionLinear k C M] (F : D ⥤ (ModuleEnd k C M)ᴹᵒᵖ) [F.Monoidal] [F.Additive] [F.Faithful]
    (hD : 𝟙 (𝟙_ D) ≠ 0) : 𝟙 (𝟙_ C) ≠ 0 := by
  intro h0
  apply hD
  have hE : 𝟙 (𝟙_ (ModuleEnd k C M)ᴹᵒᵖ) = 0 := by
    apply Quiver.Hom.unmop_inj
    exact id_unit_moduleEnd_eq_zero k M h0
  have h1 : 𝟙 (F.obj (𝟙_ D)) = 0 := by
    calc 𝟙 (F.obj (𝟙_ D)) = (Functor.Monoidal.εIso F).inv ≫ 𝟙 (𝟙_ (ModuleEnd k C M)ᴹᵒᵖ) ≫
          (Functor.Monoidal.εIso F).hom := by simp
      _ = 0 := by rw [hE, zero_comp, comp_zero]
  apply F.map_injective
  rw [F.map_id, h1, F.map_zero]

end UnitZero

end TensorCat
