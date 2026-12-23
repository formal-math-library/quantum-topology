import Canon.Lemmas.DerivedGeometry.DGModule.UnitShiftScalars
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.UniversalClasses
import Canon.Lemmas.RingTheory.Filtered.ExtTop

/-!
# Functions on the class of the operators at the universal point

The class of a unit cycle at the universal point goes to its multiple by a function under the right
multiplication of the operators by it.

## Main results

* `ModuleCat.single_map_rightScalar_one`: right multiplication, at one.
* `DerivedGeometry.SmoothCrystals.PointModels.moduleClass_unitShiftScalar_comp`: multiples of unit
  cycles.
-/

noncomputable section

universe u

open CategoryTheory

/-- Right multiplication takes one to the factor. -/
theorem ModuleCat.single_map_rightScalar_one {D : Type u} [Ring D] (j : ℤ) (a : D) :
    (((HomologicalComplex.single (ModuleCat.{u} D) (ComplexShape.up ℤ) j).map
      (FilteredAlgebra.rightScalar (MulOpposite.op a))).f j).hom (ModuleCat.singleRingOne D j) =
        a • ModuleCat.singleRingOne D j := by
  rw [HomologicalComplex.single_map_f_self]
  let i := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) j (ModuleCat.of D D)
  have h : i.hom.hom (i.inv.hom (1 : D)) = (1 : D) :=
    ConcreteCategory.congr_hom i.inv_hom_id (1 : D)
  refine (congrArg (fun x => i.inv.hom
    ((FilteredAlgebra.rightScalar (MulOpposite.op a)).hom x)) h).trans ?_
  refine Eq.trans (congrArg i.inv.hom ?_) (i.inv.hom.map_smul a (1 : D))
  exact (one_mul a).trans (mul_one a).symm

namespace DerivedGeometry.SmoothCrystals.PointModels

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] {Q : PointModels k R}

attribute [local instance] functionsModule

/-- A multiple of a unit cycle by a function, followed by a map whose value at one is a multiple. -/
theorem moduleClass_unitShiftScalar_comp [Algebra ℚ k] {n : ℤ}
    {f : ((SemifreeModule.unit Q.universalAlg.1.obj).shift n).toDGModule ⟶
      (Q.universalModule (operatorsComplex n)).toDGModule} (hf : Q.IsUnitCycle n f)
    {L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ}
    (a : CommDGAlgCat.zeroCycles Q.universalAlg.1) {φ ψ : operatorsComplex n ⟶ L}
    (h : (ψ.f (-n)).hom (ModuleCat.singleRingOne (differentialOperators k R) (-n)) =
      functionsHom k R (Q.zeroCyclesAug a) •
        (φ.f (-n)).hom (ModuleCat.singleRingOne (differentialOperators k R) (-n))) :
    moduleClass (R := Q.universalAlg) (SemifreeModule.unitShiftScalar n a) ≫
        moduleClass (R := Q.universalAlg) (f ≫ (Q.universalModules.map φ).hom) =
      moduleClass (R := Q.universalAlg) (f ≫ (Q.universalModules.map ψ).hom) := by
  rw [moduleClass_comp]
  refine homMk_chainMapEdge_eq_iff.2
    ((SemifreeModule.homClass_eq_iff_unitShift _ _ PUnit.unit).2 ?_)
  let Φ := Q.toRestrictedSum L
  let M := Q.restrictedComplex.obj L
  have hz : ∀ g : ((SemifreeModule.unit Q.universalAlg.1.obj).shift n).toDGModule ⟶
      (Q.universalModule L).toDGModule, g.toLinearMap
        (((SemifreeModule.unit Q.universalAlg.1.obj).shift n).gen PUnit.unit).val ∈
          (Q.universalModule L).toDGModule.cycles n :=
    fun g => DGModule.map_mem_cycles g (SemifreeModule.gen_mem_cycles_unitShift PUnit.unit)
  refine ((quasiIsomorphisms_toRestrictedSum (Q := Q) L) n).2 _ (sub_mem (hz _) (hz _)) ?_
  refine (congrArg (· ∈ (Q.restrictedSum.obj L).boundaries n) ((map_sub _ _ _).trans
    (sub_eq_zero.2 ?_))).mpr (zero_mem _)
  refine (congrArg Φ.toLinearMap (SemifreeModule.unitShiftScalar_comp_apply n a
    (f ≫ (Q.universalModules.map φ).hom) PUnit.unit)).trans ?_
  let x : (Q.restrictedComplex.obj L).X n :=
    (φ.f (-n)).hom (ModuleCat.singleRingOne (differentialOperators k R) (-n))
  have h₁ : Q.zeroScalars ((toZeroHomologyHom deg_universalAlg_eq_bot).toAlgHom a.1) =
      functionsHom k R (Q.zeroCyclesAug a) :=
    congrArg (functionsHom k R) (zeroHomologyAug_toZeroHomologyHom a.1)
  have h₂ := toRestrictedSum_isUnitCycle hf φ PUnit.unit
  refine (Φ.toLinearMap.map_smul a.1 _).trans ((congrArg (a.1 • ·) h₂).trans ?_)
  refine Eq.trans ?_ (toRestrictedSum_isUnitCycle hf ψ PUnit.unit).symm
  refine ((inSum M n).map_smul ((toZeroHomologyHom deg_universalAlg_eq_bot).toAlgHom a.1)
    x).symm.trans (congrArg (inSum M n) (Eq.trans ?_ h.symm))
  exact congrArg (fun r : differentialOperators k R => r • (show L.X (-n) from x)) h₁

end DerivedGeometry.SmoothCrystals.PointModels

end
