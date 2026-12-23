/-
Rational homology spheres recognised by their first rational cohomology.
-/
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Canon.Bordism.Basic
import Canon.Manifold3.RationalHomologySphere
import Canon.Lemmas.CassonGordon.SliceCover.CompactRetract
import Canon.Lemmas.Duality.KroneckerBridge
import Canon.Lemmas.SingularHomology.IntToRat

/-!
# A criterion for rational homology spheres

A closed connected three-manifold without rational cohomology in degree one is a rational
homology sphere: its first integral homology is finitely generated and each class is torsion.

## Main results

* `Manifold3.isRationalHomologySphere_of_subsingleton_singularCohomologyB_one`
-/

open scoped Manifold ContDiff
open CategoryTheory AlgebraicTopology

noncomputable section

namespace Manifold3

/-- A closed connected three-manifold without first rational cohomology is a rational homology
sphere. -/
theorem isRationalHomologySphere_of_subsingleton_singularCohomologyB_one {M : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [Subsingleton (singularCohomologyB ℚ M ℚ 1)] :
    IsRationalHomologySphere (𝓡 3) M := by
  refine ⟨finrank_euclideanSpace_fin, inferInstance, inferInstance, inferInstance,
    inferInstance, ?_⟩
  have := CassonGordon.finite_homology_of_deformation (n := 3) (Set.univ : Set M) isCompact_univ
    ⟨fun p : unitInterval × M => p.2, continuous_snd⟩ (fun _ => rfl) (fun _ => trivial) 1
  have := subsingleton_singularHomology_rat (X := M) 1
  let i : ModuleCat.of.{0} ℤ (ULift.{0} ℤ) ≅ ModuleCat.of.{0} ℤ ℤ :=
    LinearEquiv.toModuleIso
      { toFun := fun a => a.down
        invFun := fun a => ULift.up a
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  let e : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) ≃ₗ[ℤ]
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) :=
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).mapIso i).app (TopCat.of M)).toLinearEquiv
  refine Module.finite_of_fg_torsion _ fun x => ?_
  obtain ⟨n, hn, hnz⟩ := exists_int_smul_eq_zero_of_singularHomologyIntToRat_eq_zero (k := 1)
    (z := e x) (Subsingleton.elim _ _)
  refine ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn⟩, e.injective ?_⟩
  rw [map_zero]
  refine (congrArg e ?_).trans ((map_zsmul e n x).trans hnz)
  exact int_smul_eq_zsmul
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)).isModule n x

end Manifold3

end
