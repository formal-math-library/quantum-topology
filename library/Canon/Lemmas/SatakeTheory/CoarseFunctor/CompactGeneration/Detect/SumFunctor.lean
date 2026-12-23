import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detect.SumComplex
import Mathlib.Algebra.Homology.Additive

/-!
# Functors and the direct sum of a complex

For an additive functor on modules, the direct sum of its values on a complex maps injectively to
its value on the direct sum.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Detect.sumMap`: the map.
* `SatakeTheory.CoarseFunctor.Detect.sumDiff_sumMap`: it commutes with the differentials.
-/

universe u

noncomputable section

open CategoryTheory Limits
open scoped DirectSum

namespace SatakeTheory.CoarseFunctor.Detect

variable {D D' : Type u} [Ring D] [Ring D'] (F : ModuleCat.{u} D ⥤ ModuleCat.{u} D') [F.Additive]
  (K : CochainComplex (ModuleCat.{u} D) ℤ)

/-- The direct sum of the values of a functor on a complex maps to its value on the sum. -/
def sumMap : sumObj ((F.mapHomologicalComplex _).obj K) ⟶ F.obj (sumObj K) :=
  ModuleCat.ofHom (DirectSum.toModule D' ℤ _ fun i => (F.map (sumι K i)).hom)

@[reassoc]
theorem sumι_sumMap (i : ℤ) :
    sumι ((F.mapHomologicalComplex _).obj K) i ≫ sumMap F K = F.map (sumι K i) :=
  ModuleCat.hom_ext (LinearMap.ext fun x => DirectSum.toModule_lof D' (N := F.obj (sumObj K))
    (φ := fun i => (F.map (sumι K i)).hom) i x)

/-- Under the map the projection to a term is the value of the projection. -/
theorem sumMap_map_sumπ (i : ℤ) :
    sumMap F K ≫ F.map (sumπ K i) = sumπ ((F.mapHomologicalComplex _).obj K) i := by
  refine sumObj_hom_ext _ fun j => (sumι_sumMap_assoc F K j _).trans
    ((F.map_comp (sumι K j) (sumπ K i)).symm.trans ?_)
  by_cases h : j = i
  · subst h
    exact (congrArg F.map (sumι_sumπ K j)).trans
      ((F.map_id _).trans (sumι_sumπ ((F.mapHomologicalComplex _).obj K) j).symm)
  · exact (congrArg F.map (sumι_sumπ_of_ne K h)).trans
      ((F.map_zero _ _).trans (sumι_sumπ_of_ne ((F.mapHomologicalComplex _).obj K) h).symm)

/-- The map commutes with the differentials. -/
theorem sumDiff_sumMap :
    sumDiff ((F.mapHomologicalComplex _).obj K) ≫ sumMap F K = sumMap F K ≫ F.map (sumDiff K) := by
  refine sumObj_hom_ext _ fun i => ?_
  have h : F.map (sumι K i ≫ sumDiff K) =
      (i + 1).negOnePow • F.map (K.d i (i + 1)) ≫ F.map (sumι K (i + 1)) := by
    rw [sumι_sumDiff K rfl, Units.smul_def, Units.smul_def, F.map_zsmul, F.map_comp]
  rw [sumι_sumDiff_assoc _ rfl, sumι_sumMap_assoc, Linear.units_smul_comp, Category.assoc,
    sumι_sumMap]
  exact h.symm.trans (F.map_comp _ _)

theorem injective_sumMap : Function.Injective (sumMap F K).hom := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => DFinsupp.ext fun i => ?_
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (sumMap_map_sumπ F K i)) x
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, hx, map_zero] at h
  exact h.symm

end SatakeTheory.CoarseFunctor.Detect

end
