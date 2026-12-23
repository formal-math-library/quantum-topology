import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.Lemmas.TensorCat.AlphaInduction
import Canon.Lemmas.TensorCat.Column.Action

/-!
# The dual category of a column

Let `U` be a direct summand of the unit object of a linear monoidal category `C`, with
idempotent `p`. The objects of the diagonal component `C_pp` act on the column `C_{*p}` by right
multiplication, and this is a tensor equivalence from `C_pp` to the monoidal opposite of the
dual category of the column: a module endofunctor `F` is right multiplication by `F U`, as every
object `X` of the column is `X ⊗ U`.

* `TensorCat.Column.rightMul`: right multiplication by an object of the component.
* `TensorCat.Column.rightMulFunctor`: the tensor equivalence.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

noncomputable section

namespace TensorCat.Column

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {U : C} (R : Retract U (𝟙_ C))

/-- The column of a direct summand of the unit object. -/
abbrev Col : Type u := (componentSubcategory (𝟙 _) (R.r ≫ R.i)).FullSubcategory

/-- The diagonal component of a direct summand of the unit object. -/
abbrev Diag : Type u := (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory

/-- The summand as an object of its column. -/
abbrev base : Col R := ⟨U, (componentSubcategory_retract R).toColumn⟩

/-- An object of the column is its product with the summand. -/
@[simps]
def unitIso (X : Col R) : X.obj ≅ X.obj ⊗ U where
  hom := (ρ_ X.obj).inv ≫ X.obj ◁ R.r
  inv := X.obj ◁ R.i ≫ (ρ_ X.obj).hom
  hom_inv_id := by
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, X.property.2]
    simp
  inv_hom_id := componentSubcategory_rightUnitor_hom_inv R X.obj

/-- The product of objects of the component and the column. -/
abbrev mulObj (X : Col R) (W : Diag R) : Col R :=
  ⟨X.obj ⊗ W.obj, componentSubcategory_tensor X.property W.property⟩

/-- Right multiplication by an object of the component, as a functor on the column. -/
@[simps]
def mulFunctor (W : Diag R) : Col R ⥤ Col R where
  obj X := mulObj R X W
  map f := ObjectProperty.homMk (f.hom ▷ W.obj)
  map_id X := ObjectProperty.hom_ext _ (id_whiskerRight X.obj W.obj)
  map_comp f g := ObjectProperty.hom_ext _ (comp_whiskerRight f.hom g.hom W.obj)

/-- Right multiplication commutes with the action through the associator. -/
@[instance_reducible]
def mulLeftLinear (W : Diag R) : (mulFunctor R W).LeftLinear C :=
  leftLinearOfIso _
    (fun c X => ObjectProperty.isoMk _ (α_ c X.obj W.obj).symm)
    (fun f X => ObjectProperty.hom_ext _ (associator_inv_naturality_left f X.obj W.obj))
    (fun c _ _ f => ObjectProperty.hom_ext _ (associator_inv_naturality_middle c f.hom W.obj))
    (fun c c' X => ObjectProperty.hom_ext _ (by
      change (α_ (c ⊗ c') X.obj W.obj).inv ≫ (α_ c c' X.obj).hom ▷ W.obj =
        (α_ c c' (X.obj ⊗ W.obj)).hom ≫ c ◁ (α_ c' X.obj W.obj).inv ≫
          (α_ c (c' ⊗ X.obj) W.obj).inv
      simp))
    (fun X => ObjectProperty.hom_ext _ (by
      change (λ_ (X.obj ⊗ W.obj)).hom = (α_ _ _ _).inv ≫ (λ_ X.obj).hom ▷ W.obj
      simp))

section Linear

variable [Preadditive C] [MonoidalPreadditive C]
  (k : Type w) [Ring k] [Linear k C]

instance (W : Diag R) : (mulFunctor R W).Additive where
  map_add {_ _ f g} :=
    ObjectProperty.hom_ext _ (MonoidalPreadditive.add_whiskerRight f.hom g.hom)

instance [MonoidalLinear k C] (W : Diag R) : (mulFunctor R W).Linear k where
  map_smul {_ _} f r :=
    ObjectProperty.hom_ext _ (MonoidalLinear.smul_whiskerRight r f.hom W.obj)

variable [MonoidalLinear k C] [∀ W : Diag R, PreservesFiniteColimits (mulFunctor R W)]

/-- Right multiplication by an object of the component, as a module endofunctor of the
column. -/
def rightMul (W : Diag R) : ModuleEnd k C (Col R) where
  toFunctor := mulFunctor R W
  additive := inferInstance
  linear := inferInstance
  preservesFiniteColimits := inferInstance
  leftLinear := mulLeftLinear R W

/-- A morphism of the component gives a morphism of right multiplications. -/
def rightMulMap {W W' : Diag R} (f : W ⟶ W') : rightMul R k W ⟶ rightMul R k W' :=
  ⟨{ app := fun X => ObjectProperty.homMk (X.obj ◁ f.hom)
     naturality := fun _ _ g => ObjectProperty.hom_ext _ (whisker_exchange g.hom f.hom).symm },
    fun c X => ObjectProperty.hom_ext _ (by
      change (α_ c X.obj W.obj).hom ≫ c ◁ X.obj ◁ f.hom =
        (c ⊗ X.obj) ◁ f.hom ≫ (α_ c X.obj W'.obj).hom
      simp)⟩

/-- Right multiplication, as a functor from the component to the monoidal opposite of the dual
category of its column. -/
def rightMulFunctor : Diag R ⥤ (ModuleEnd k C (Col R))ᴹᵒᵖ where
  obj W := mop (rightMul R k W)
  map f := (rightMulMap R k f).mop
  map_id W := Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun X =>
    ObjectProperty.hom_ext _ (MonoidalCategory.whiskerLeft_id X.obj W.obj))
  map_comp f g := Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun X =>
    ObjectProperty.hom_ext _ (MonoidalCategory.whiskerLeft_comp X.obj f.hom g.hom))

/-- The identity functor is right multiplication by the summand. -/
def rightMulUnitIso : 𝟙_ (ModuleEnd k C (Col R)) ≅ rightMul R k (𝟙_ (Diag R)) :=
  ModuleEnd.isoMk (NatIso.ofComponents (fun X => ObjectProperty.isoMk _ (unitIso R X))
    (fun {X Y} f => ObjectProperty.hom_ext _ (by
      change f.hom ≫ (ρ_ Y.obj).inv ≫ Y.obj ◁ R.r = ((ρ_ X.obj).inv ≫ X.obj ◁ R.r) ≫ f.hom ▷ U
      rw [Category.assoc, whisker_exchange, rightUnitor_inv_naturality_assoc])))
    (fun c X => ObjectProperty.hom_ext _ (by
      change 𝟙 _ ≫ c ◁ ((ρ_ X.obj).inv ≫ X.obj ◁ R.r) =
        ((ρ_ (c ⊗ X.obj)).inv ≫ (c ⊗ X.obj) ◁ R.r) ≫ (α_ c X.obj U).hom
      simp))

/-- Right multiplication by `W` followed by that by `W'` is right multiplication by `W ⊗ W'`. -/
def rightMulTensorIso (W W' : Diag R) :
    rightMul R k W' ⊗ rightMul R k W ≅ rightMul R k (W ⊗ W') :=
  ModuleEnd.isoMk (NatIso.ofComponents
    (fun X => ObjectProperty.isoMk _ (α_ X.obj W.obj W'.obj))
    (fun {X Y} f => ObjectProperty.hom_ext _ (associator_naturality_left f.hom W.obj W'.obj)))
    (fun c X => ObjectProperty.hom_ext _ (by
      change ((α_ c X.obj W.obj).hom ▷ W'.obj ≫ (α_ c (X.obj ⊗ W.obj) W'.obj).hom) ≫
          c ◁ (α_ X.obj W.obj W'.obj).hom =
        (α_ (c ⊗ X.obj) W.obj W'.obj).hom ≫ (α_ c X.obj (W.obj ⊗ W'.obj)).hom
      simp))

/-- Right multiplication is a monoidal functor. -/
instance rightMulMonoidal : (rightMulFunctor R k).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (rightMulUnitIso R k).mop
      μIso := fun W W' => (rightMulTensorIso R k W W').mop
      μIso_hom_natural_left := fun {W W'} f V => Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun X =>
        ObjectProperty.hom_ext _ (by
          change (X.obj ◁ f.hom) ▷ V.obj ≫ (α_ X.obj W'.obj V.obj).hom =
            (α_ X.obj W.obj V.obj).hom ≫ X.obj ◁ f.hom ▷ V.obj
          simp))
      μIso_hom_natural_right := fun {W W'} V f => Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun X =>
        ObjectProperty.hom_ext _ (by
          change (X.obj ⊗ V.obj) ◁ f.hom ≫ (α_ X.obj V.obj W'.obj).hom =
            (α_ X.obj V.obj W.obj).hom ≫ X.obj ◁ V.obj ◁ f.hom
          simp))
      associativity := fun W V Z => Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun X =>
        ObjectProperty.hom_ext _ (by
          change (α_ X.obj W.obj V.obj).hom ▷ Z.obj ≫ (α_ X.obj (W.obj ⊗ V.obj) Z.obj).hom ≫
              X.obj ◁ (α_ W.obj V.obj Z.obj).hom =
            𝟙 _ ≫ (α_ (X.obj ⊗ W.obj) V.obj Z.obj).hom ≫ (α_ X.obj W.obj (V.obj ⊗ Z.obj)).hom
          simp))
      left_unitality := fun W => Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun X =>
        ObjectProperty.hom_ext _ (by
          change 𝟙 (X.obj ⊗ W.obj) = ((ρ_ X.obj).inv ≫ X.obj ◁ R.r) ▷ W.obj ≫
            (α_ X.obj U W.obj).hom ≫ X.obj ◁ (R.i ▷ W.obj ≫ (λ_ W.obj).hom)
          simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
          rw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc (X.obj ◁ R.r),
            ← MonoidalCategory.whiskerLeft_comp, X.property.2]
          simp))
      right_unitality := fun W => Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun X =>
        ObjectProperty.hom_ext _ (by
          change 𝟙 (X.obj ⊗ W.obj) = ((ρ_ (X.obj ⊗ W.obj)).inv ≫ (X.obj ⊗ W.obj) ◁ R.r) ≫
            (α_ X.obj W.obj U).hom ≫ X.obj ◁ (W.obj ◁ R.i ≫ (ρ_ W.obj).hom)
          rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_naturality_right_assoc,
            ← MonoidalCategory.whiskerLeft_comp X.obj,
            ← MonoidalCategory.whiskerLeft_comp X.obj (W.obj ◁ R.r),
            ← MonoidalCategory.whiskerLeft_comp_assoc W.obj,
            W.property.2]
          simp)) }

/-- Right multiplication is additive. -/
instance rightMulFunctor_additive : (rightMulFunctor R k).Additive where
  map_add {_ _ f g} := Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun X =>
    ObjectProperty.hom_ext _ (MonoidalPreadditive.whiskerLeft_add f.hom g.hom))

/-- Right multiplication is linear. -/
instance rightMulFunctor_linear : (rightMulFunctor R k).Linear k where
  map_smul {_ _} f r := Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun X =>
    ObjectProperty.hom_ext _ (MonoidalLinear.whiskerLeft_smul X.obj r f.hom))

/-- Right multiplication is faithful. -/
instance rightMulFunctor_faithful : (rightMulFunctor R k).Faithful where
  map_injective {W W'} f g h := by
    have h1 : U ◁ f.hom = U ◁ g.hom := congrArg
      (fun φ : (rightMulFunctor R k).obj W ⟶ (rightMulFunctor R k).obj W' =>
        ((ModuleEnd.natTrans φ.unmop).app (base R)).hom) h
    apply ObjectProperty.hom_ext
    have key : ∀ e : W.obj ⟶ W'.obj, e = (λ_ W.obj).inv ≫ R.r ▷ W.obj ≫ U ◁ e ≫
        R.i ▷ W'.obj ≫ (λ_ W'.obj).hom := fun e => by
      rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, W.property.1]
      simp
    rw [key f.hom, key g.hom, h1]

/-- Right multiplication is full. -/
instance rightMulFunctor_full : (rightMulFunctor R k).Full where
  map_surjective {W W'} φ := by
    let n : ∀ X : Col R, X.obj ⊗ W.obj ⟶ X.obj ⊗ W'.obj :=
      fun X => ((ModuleEnd.natTrans φ.unmop).app X).hom
    have hnat : ∀ {X Y : Col R} (g : X ⟶ Y), g.hom ▷ W.obj ≫ n Y = n X ≫ g.hom ▷ W'.obj :=
      fun g => congrArg InducedCategory.Hom.hom ((ModuleEnd.natTrans φ.unmop).naturality g)
    have hmod : ∀ (c : C) (X : Col R), (α_ c X.obj W.obj).hom ≫ c ◁ n X =
        n (c ⊙ₗ X) ≫ (α_ c X.obj W'.obj).hom :=
      fun c X => congrArg InducedCategory.Hom.hom (ModuleEnd.δₗ_natTrans φ.unmop c X)
    let f : W.obj ⟶ W'.obj := (λ_ W.obj).inv ≫ R.r ▷ W.obj ≫ n (base R) ≫
      R.i ▷ W'.obj ≫ (λ_ W'.obj).hom
    refine ⟨ObjectProperty.homMk f, Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun X =>
      ObjectProperty.hom_ext _ ?_)⟩
    change X.obj ◁ f = n X
    let e : X ≅ X.obj ⊙ₗ base R := ObjectProperty.isoMk _ (unitIso R X)
    have h1 := hnat e.hom
    have h2 := hmod X.obj (base R)
    change ((ρ_ X.obj).inv ≫ X.obj ◁ R.r) ▷ W.obj ≫ n (X.obj ⊙ₗ base R) =
      n X ≫ ((ρ_ X.obj).inv ≫ X.obj ◁ R.r) ▷ W'.obj at h1
    rw [← Iso.comp_inv_eq] at h2
    have h3 : n X = ((ρ_ X.obj).inv ≫ X.obj ◁ R.r) ▷ W.obj ≫ n (X.obj ⊙ₗ base R) ≫
        (X.obj ◁ R.i ≫ (ρ_ X.obj).hom) ▷ W'.obj := by
      rw [reassoc_of% h1, ← comp_whiskerRight]
      simp only [← unitIso_hom, ← unitIso_inv, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]
    rw [h3, ← h2]
    simp only [f, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    simp

omit [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ W : Diag R, PreservesFiniteColimits (mulFunctor R W)] in
/-- The value of a module endofunctor of the column on the summand lies in the component. -/
theorem mem_diag (F : ModuleEnd k C (Col R)) :
    componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) (F.toFunctor.obj (base R)).obj := by
  refine ⟨?_, (F.toFunctor.obj (base R)).property.2⟩
  have h : (R.r ≫ R.i) ⊵ₗ F.toFunctor.obj (base R) = 𝟙 _ := by
    have h' : (R.r ≫ R.i) ⊵ₗ base R = 𝟙 _ :=
      ObjectProperty.hom_ext _ (componentSubcategory_retract R).1
    rw [← cancel_epi (δₗ F.toFunctor (𝟙_ C) (base R)), ← δₗ_naturality_left, h']
    simp
  exact congrArg (fun g => g.hom) h

/-- A module endofunctor of the column is right multiplication by its value on the summand. -/
def rightMulObjIso (F : ModuleEnd k C (Col R)) :
    rightMul R k ⟨(F.toFunctor.obj (base R)).obj, mem_diag R k F⟩ ≅ F :=
  ModuleEnd.isoMk (NatIso.ofComponents
    (fun X => μₗIso F.toFunctor X.obj (base R) ≪≫
      F.toFunctor.mapIso (ObjectProperty.isoMk _ (unitIso R X)).symm)
    (fun {X Y} f => by
      change f.hom ⊵ₗ F.toFunctor.obj (base R) ≫ μₗ F.toFunctor Y.obj (base R) ≫ _ = _
      rw [μₗ_naturality_left_assoc]
      change _ = (μₗ F.toFunctor X.obj (base R) ≫
        F.toFunctor.map (ObjectProperty.isoMk _ (unitIso R X)).symm.hom) ≫ F.toFunctor.map f
      rw [Category.assoc]
      congr 1
      rw [Functor.mapIso_hom, ← F.toFunctor.map_comp, ← F.toFunctor.map_comp]
      congr 1
      refine ObjectProperty.hom_ext _ ?_
      change f.hom ▷ U ≫ Y.obj ◁ R.i ≫ (ρ_ Y.obj).hom = (X.obj ◁ R.i ≫ (ρ_ X.obj).hom) ≫ f.hom
      rw [← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc]))
    (fun c X => by
      let e : ∀ Y : Col R, Y.obj ⊙ₗ base R ⟶ Y :=
        fun Y => (ObjectProperty.isoMk _ (unitIso R Y)).inv
      change (αₗ c X.obj (F.toFunctor.obj (base R))).hom ≫
          c ⊴ₗ (μₗ F.toFunctor X.obj (base R) ≫ F.toFunctor.map (e X)) =
        (μₗ F.toFunctor (c ⊙ₗ X).obj (base R) ≫ F.toFunctor.map (e (c ⊙ₗ X))) ≫
          δₗ F.toFunctor c X
      have h3 : e (c ⊙ₗ X) = (αₗ c X.obj (base R)).hom ≫ c ⊴ₗ e X :=
        ObjectProperty.hom_ext _ (by
          change (c ⊗ X.obj) ◁ R.i ≫ (ρ_ (c ⊗ X.obj)).hom =
            (α_ c X.obj U).hom ≫ c ◁ (X.obj ◁ R.i ≫ (ρ_ X.obj).hom)
          simp)
      rw [actionHomRight_comp, h3, Functor.map_comp, Category.assoc, Category.assoc,
        δₗ_naturality_right]
      change _ = μₗ F.toFunctor (c ⊗ X.obj) (base R) ≫ _
      rw [reassoc_of% μₗ_associativity F.toFunctor c X.obj (base R)]
      simp)

/-- Right multiplication is essentially surjective. -/
instance rightMulFunctor_essSurj : (rightMulFunctor R k).EssSurj where
  mem_essImage F := ⟨_, ⟨(rightMulObjIso R k F.unmop).mop⟩⟩

/-- Right multiplication is an equivalence. -/
instance rightMulFunctor_isEquivalence : (rightMulFunctor R k).IsEquivalence where

end Linear

section Field

variable [Preadditive C] [MonoidalPreadditive C] (k : Type w) [Field k] [Linear k C]
  [MonoidalLinear k C] [IsMultifusion k C]

include k in
omit [MonoidalLinear k C] in
/-- Right multiplication is exact on the column of a multifusion category, since the column is
semisimple. -/
theorem preservesFiniteColimits_mulFunctor (W : Diag R) :
    PreservesFiniteColimits (mulFunctor R W) := by
  have := isFiniteAbelian (R.r ≫ R.i) k
  have := isSemisimple (R.r ≫ R.i) k
  exact preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k (mulFunctor R W)

/-- **The dual category of a column.** For a direct summand `U` of the unit object of a
multifusion category, the diagonal component of `U` is tensor equivalent to the dual category
of its column with the reversed tensor product. -/
theorem isTensorEquivalent_diag :
    IsTensorEquivalent k (Diag R) (ModuleEnd k C (Col R))ᴹᵒᵖ := by
  have := preservesFiniteColimits_mulFunctor R k
  exact ⟨rightMulFunctor R k, inferInstance,
    IsTensorFunctor.of_isEquivalence (rightMulFunctor R k), inferInstance⟩

end Field

end TensorCat.Column
