import Canon.Lemmas.Analysis.CubeTriangulation
import Canon.Published3.Topology.KuhnChain

/-!
# The triangulation of the cube by permutations

Proofs in the library cut the unit cube into the simplices of the permutations of the coordinates,
and push the signed sum of these simplices along a map of the whole space `ℝⁿ`. These are the
simplices of the official Kuhn triangulation, and the sum is the official singular chain of the
restriction of the map to the cube.

## Main results

* `Published3.Links.Kuhn.vertex_eq`: the vertices.
* `Published3.Links.Kuhn.chamber_eq`: the simplices.
* `Published3.Links.Kuhn.simplexMap_eq`: the affine maps onto the simplices.
* `Published3.Links.Kuhn.chainEquiv`: the singular chains of the proofs are the official ones.
* `Published3.Links.Kuhn.cubeChain_agreement`: the chain of the cube.
-/

open CategoryTheory Opposite Simplicial

noncomputable section

namespace Published3.Links.Kuhn

variable {n : ℕ} (π : Equiv.Perm (Fin n)) {X : Type*} [TopologicalSpace X]

/-- **The vertices** of the simplex of a permutation are those of the Kuhn triangulation. -/
theorem vertex_eq (j : Fin (n + 1)) :
    CubeTriangulation.vertex π j = fun i => (kuhnVertex π j i : ℝ) := by
  funext i
  simp only [CubeTriangulation.vertex, kuhnVertex, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp

/-- **The simplices** of the permutations are those of the Kuhn triangulation. -/
theorem chamber_eq : CubeTriangulation.chamber π = kuhnSimplex π :=
  rfl

/-- **The affine maps**: the map of the proofs from the standard simplex to the simplex of a
permutation is the official one. -/
theorem simplexMap_eq (t : stdSimplex ℝ (Fin (n + 1))) (i : Fin n) :
    CubeTriangulation.simplexMap π t i = kuhnMap π t i := by
  rw [CubeTriangulation.simplexMap_apply]
  exact Finset.sum_congr rfl fun j _ => congrArg (t j * ·) (congrFun (vertex_eq π j) i)

/-- The unit cube in `ℝⁿ`. -/
def cubeInclusion (n : ℕ) : C(Fin n → unitInterval, Fin n → ℝ) where
  toFun x i := x i

/-- The singular chains of the proofs, sums of continuous maps of the standard simplex, are the
official singular chains. -/
def chainEquiv (X : Type*) [TopologicalSpace X] (n : ℕ) :
    SingularSubdivision.SChain X n ≃ₗ[ℤ]
      ((TopCat.singularChainComplexOver ℤ).obj (TopCat.of X)).X n :=
  Finsupp.domLCongr (R := ℤ) (M := ℤ) ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm

/-- **The chain of the cube.** For a map `F` of `ℝⁿ` the chain of the proofs is the official chain
of the restriction of `F` to the unit cube. -/
theorem cubeChain_agreement (F : C(Fin n → ℝ, X)) :
    chainEquiv X n (CubeTriangulation.cubeChain F) = kuhnChain ℤ (F.comp (cubeInclusion n)) := by
  rw [CubeTriangulation.cubeChain, map_sum, kuhnChain]
  refine Finset.sum_congr rfl fun π _ => ?_
  have h : F.comp (CubeTriangulation.simplexMap π) = (F.comp (cubeInclusion n)).comp (kuhnMap π) :=
    ContinuousMap.ext fun t => congrArg F (funext (simplexMap_eq π t))
  rw [map_smul, h]
  refine (congrArg _ (Finsupp.domLCongr_single _ _ _)).trans ?_
  exact (Finsupp.smul_single _ _ _).trans (congrArg _ (by simp))

end Published3.Links.Kuhn
