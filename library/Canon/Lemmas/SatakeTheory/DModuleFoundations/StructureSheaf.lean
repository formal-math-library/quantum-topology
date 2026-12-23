import Canon.DerivedGeometry.DModules

/-!
# Maps out of the structure sheaf as a D-module

A map of `D_X`-modules from `O_X` to `M` is a global section `m` on which every operator `P` acts
as the function `P(1)`. So `O_X` with the usual action is the only `D_X`-module which is free over
the functions on such a section.

## Main results

* `DerivedGeometry.structureModuleHomEquiv`: the maps `O_X → M` are the constant sections of `M`.
* `DerivedGeometry.nonempty_iso_structureModule_iff`: `M ≅ O_X` exactly when `M` has a constant
  section which is a basis of `M` over the functions.
-/

universe u

noncomputable section

namespace DerivedGeometry

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- Multiplication by a function, in the sheaf of operators. -/
abbrev functionOperator (U : X.left.Opens) :
    Γ(X.left, U) →+* (differentialOperatorSheaf X).obj.obj (op U) :=
  mulOn X U

/-- The value of an operator at a function. -/
abbrev operatorValue {U : X.left.Opens} (P : (differentialOperatorSheaf X).obj.obj (op U))
    (a : Γ(X.left, U)) : Γ(X.left, U) :=
  (show differentialOperatorsOn X U from P).1 ⟨U, le_rfl⟩ a

/-- A global section is constant if every operator `P` acts on it as the function `P(1)`. -/
def IsConstantSection (m : M.val.sections) : Prop :=
  ∀ (U : X.left.Opens) (P : (differentialOperatorSheaf X).obj.obj (op U)),
    P • m.eval (op U) = functionOperator U (operatorValue P 1) • m.eval (op U)

theorem IsConstantSection.smul_smul {m : M.val.sections} (hm : IsConstantSection m)
    {U : X.left.Opens} (P : (differentialOperatorSheaf X).obj.obj (op U)) (a : Γ(X.left, U)) :
    P • functionOperator U a • m.eval (op U) =
      functionOperator U (operatorValue P a) • m.eval (op U) := by
  rw [← mul_smul, hm U (P * functionOperator U a)]
  congr 2
  change operatorValue P (restrictSections X le_rfl a * 1) = _
  rw [restrictSections_self, mul_one]

theorem map_functionOperator {U V : X.left.Opens} (h : V ≤ U) (a : Γ(X.left, U)) :
    (differentialOperatorSheaf X).obj.map (homOfLE h).op (functionOperator U a) =
      functionOperator V (restrictSections X h a) :=
  (ConcreteCategory.congr_hom
    ((structureToDifferentialOperatorSheaf X).hom.naturality (homOfLE h).op) a).symm

/-- The multiples `a m` of a section `m` by functions. -/
def functionMultiples (m : M.val.sections) (U : X.left.Opens) :
    Γ(X.left, U) →+ M.val.obj (op U) where
  toFun a := functionOperator U a • m.eval (op U)
  map_zero' := by rw [map_zero, zero_smul]
  map_add' a b := by rw [map_add, add_smul]

/-- The map `a ↦ a m` of a constant section `m`. -/
def constantHom {m : M.val.sections} (hm : IsConstantSection m) : structureModule X ⟶ M :=
  ⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (functionMultiples m U.unop)
      naturality := fun U V i => by
        refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (a : Γ(X.left, U.unop)) => ?_)
        change functionOperator V.unop (restrictSections X i.unop.le a) • m.eval V =
          M.val.map i (functionOperator U.unop a • m.eval U)
        rw [← map_functionOperator, PresheafOfModules.map_smul, PresheafOfModules.sections_property]
        rfl }
    fun U P (a : Γ(X.left, U.unop)) => (hm.smul_smul P a).symm⟩

/-- The function `1`, as a global section of `O_X`. -/
def oneSection (X : Over (Spec (CommRingCat.of k))) : (structureModule X).val.sections :=
  PresheafOfModules.sectionsMk (fun U => (1 : Γ(X.left, U.unop)))
    fun _ _ i => map_one (restrictSections X i.unop.le)

/-- A map out of `O_X` is determined by the image of `1`. -/
theorem app_structureModule (f : structureModule X ⟶ M) (U : X.left.Opens) (a : Γ(X.left, U)) :
    f.val.app (op U) a = functionOperator U a • f.val.app (op U) (1 : Γ(X.left, U)) := by
  refine Eq.trans (congrArg (f.val.app (op U)) ?_)
    ((f.val.app (op U)).hom.map_smul (functionOperator U a) (1 : Γ(X.left, U)))
  change a = restrictSections X le_rfl a * 1
  rw [restrictSections_self, mul_one]

theorem isConstantSection_map (f : structureModule X ⟶ M) :
    IsConstantSection (PresheafOfModules.sectionsMap f.val (oneSection X)) := fun U P =>
  ((f.val.app (op U)).hom.map_smul P (1 : Γ(X.left, U))).symm.trans
    (app_structureModule f U (operatorValue P 1))

/-- Maps `O_X → M` of `D_X`-modules are the constant sections of `M`. -/
def structureModuleHomEquiv :
    (structureModule X ⟶ M) ≃ {m : M.val.sections // IsConstantSection m} where
  toFun f := ⟨_, isConstantSection_map f⟩
  invFun m := constantHom m.2
  left_inv f := by
    refine SheafOfModules.Hom.ext (PresheafOfModules.hom_ext fun U => ?_)
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    exact (app_structureModule f U.unop a).symm
  right_inv m := Subtype.ext (PresheafOfModules.sections_ext _ _ fun U => by
    change functionOperator U.unop 1 • m.1.eval U = m.1.eval U
    rw [map_one, one_smul])

/-- `O_X` is the only `D_X`-module which is free over the functions on a constant section. -/
theorem nonempty_iso_structureModule_iff :
    Nonempty (structureModule X ≅ M) ↔
      ∃ m : M.val.sections, IsConstantSection m ∧
        ∀ U : X.left.Opens, Function.Bijective (functionMultiples m U) := by
  refine ⟨fun ⟨e⟩ => ⟨_, isConstantSection_map e.hom, fun U => ?_⟩, fun ⟨m, hm, h⟩ => ⟨?_⟩⟩
  · have he : ⇑(functionMultiples (PresheafOfModules.sectionsMap e.hom.val (oneSection X)) U) =
        e.hom.val.app (op U) := funext fun a => (app_structureModule e.hom U a).symm
    rw [he]
    exact ((PresheafOfModules.evaluation _ (op U)).mapIso
      ((SheafOfModules.forget _).mapIso e)).toLinearEquiv.bijective
  · exact (SheafOfModules.fullyFaithfulForget _).preimageIso (PresheafOfModules.isoMk
      (fun U => (LinearEquiv.ofBijective ((constantHom hm).val.app U).hom (h U.unop)).toModuleIso)
      fun _ _ i => (constantHom hm).val.naturality i)

end DerivedGeometry
