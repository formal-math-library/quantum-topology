/-
The second integral homology of an oriented integral homology sphere is torsion.
-/
import Canon.Manifold3.HomologySphere
import Canon.Lemmas.Duality.EndVanishing
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.Duality.Oriented.PoincareDualityOpen

/-!
# The second homology of an integral homology sphere

An oriented closed 3-manifold with trivial first homology has no rational cohomology in degree
one, hence by Poincaré duality none in degree two, hence a torsion second homology group.

## Main results

* `AlgebraicTopology.singularCocyclesB_le_singularCoboundariesB_one_of_subsingleton`: a space
  without first homology has no first rational cohomology.
* `Manifold3.exists_int_smul_eq_zero_homology_two`: every class of the second integral homology
  of an oriented integral homology sphere is killed by a nonzero integer.
-/

open CategoryTheory Set
open scoped Manifold ContDiff

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X]

/-- A space whose first integral homology vanishes has no rational cohomology in degree one:
every rational `1`-cocycle is a coboundary. -/
theorem singularCocyclesB_le_singularCoboundariesB_one_of_subsingleton
    (h : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X))) :
    singularCocyclesB ℚ X ℚ 1 ≤ singularCoboundariesB ℚ X ℚ 1 := by
  intro φ hφ
  let f : C(Empty, X) := ⟨Empty.elim, continuous_of_discreteTopology⟩
  refine mem_singularCoboundariesB_of_surjective 1 f (fun c => ⟨0, Subsingleton.elim _ _⟩) hφ ?_
  have hc : ∀ σ : (TopCat.toSSet.obj (TopCat.of Empty)).obj
      (Opposite.op (SimplexCategory.mk 1)), False := fun σ =>
    (SingularSimplex.toMap σ (stdSimplex.vertex 0)).elim
  have h0 : singularCochainMap ℚ ℚ 1 f φ = 0 := funext fun σ => (hc σ).elim
  rw [h0]
  exact Submodule.zero_mem _

end AlgebraicTopology

namespace Manifold3

open AlgebraicTopology

/-- In an oriented integral homology sphere every class of the second integral homology is
killed by a nonzero integer: Poincaré duality turns the vanishing of `H¹(M; ℚ)` into that of
`H²(M; ℚ)`. -/
theorem exists_int_smul_eq_zero_homology_two {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hM : IsIntegralHomologySphere (𝓡 3) M) (o : Manifold.Orientation (𝓡 3) M)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M)) :
    ∃ m : ℤ, m ≠ 0 ∧ m • z = 0 := by
  obtain ⟨-, hT2, hcpt, -, hconn, hH⟩ := hM
  have := hT2
  have := hcpt
  have hH1 : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) :=
    (singularHomologyLinearEquivOfCoefficients
      (A := ModuleCat.of ℤ ℤ) (B := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv.symm
      1 M).toEquiv.subsingleton
  have hO := Manifold.isOrientation_isLocalCycleAt o (n := 3) (by simp) (by norm_num)
    fun x => BoundarylessManifold.isInteriorPoint
  have hD := Oriented.isPoincareDualityOn_univ hO (by norm_num : (3 : ℕ) ≠ 0)
  have : Subsingleton (singularCohomologyB ℚ M ℚ 2) :=
    hD.subsingleton_singularCohomologyB hO fun q hq φ hφ => by
      obtain rfl : q = 1 := by omega
      obtain ⟨γ, hγ⟩ := singularCocyclesB_le_singularCoboundariesB_one_of_subsingleton hH1
        (mem_compactSupportCocycles.1 hφ).2
      exact mem_compactSupportCoboundaries_succ.2
        ⟨γ, ⟨univ, isCompact_univ, subset_rfl,
          fun σ hσ => (hσ (stdSimplex.vertex 0) (mem_univ _)).elim⟩, hγ⟩
  have := AlgebraicTopology.subsingleton_singularHomology_rat (X := M) 2
  exact exists_int_smul_eq_zero_of_singularHomologyIntToRat_eq_zero (Subsingleton.elim _ _)

end Manifold3
