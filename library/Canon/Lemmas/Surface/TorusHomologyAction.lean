/-
The first homology of the flat torus and the maps of integer matrices on it.
-/
import Canon.Lemmas.Bordism.TorusHomologyPairing
import Canon.Lemmas.Manifold.TorusMatrixCohomology
import Canon.Lemmas.Surface.FlatTorusExample
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Integer matrices on the first homology of the torus

The classes of the two coordinate circles form a basis of the first integral homology of the
torus `ℝ² / ℤ²`.  In this basis the map given by an integer matrix `M` has the matrix `M`.

## Main definitions and results

* `Manifold.FlatTorus.circleBasis`: the basis by the two circles, indexed by `Fin 1 ⊕ Fin 1`.
* `Manifold.FlatTorus.toMatrix_circleBasis_matrixContinuousMap`: the matrix of an induced map.
* `Surface.FlatTorusExample.shearMember`: the Dehn twist as a member of the group of
  orientation-preserving homeomorphisms.
-/

open scoped Manifold
open AlgebraicTopology CategoryTheory

noncomputable section

namespace Manifold.FlatTorus

/-- The first winding values of the circle in the first direction are `1` and `0`. -/
theorem windingValues_circleOne : windingValues circleOne = (1, 0) := by
  rw [← dualMap_windingClassTwo]
  simpa using windingValues_dualMap 1 0

/-- The winding values of the circle in the second direction are `0` and `1`. -/
theorem windingValues_circleTwo : windingValues circleTwo = (0, 1) := by
  have h := windingValues_dualMap 0 1
  rwa [zero_smul, one_smul, zero_sub, map_neg, dualMap_windingClassOne, neg_neg] at h

/-- The winding values are a bijection. -/
theorem windingValues_bijective : Function.Bijective windingValues :=
  ⟨windingValues_injective, fun c => ⟨_, windingValues_dualMap c.1 c.2⟩⟩

/-- A pair of integers as a function on the index type `Fin 1 ⊕ Fin 1`. -/
def prodEquivFun : (ℤ × ℤ) ≃ₗ[ℤ] (Fin 1 ⊕ Fin 1 → ℤ) where
  toFun c := Sum.elim (fun _ => c.1) fun _ => c.2
  invFun v := (v (.inl 0), v (.inr 0))
  map_add' c d := by ext (i | i) <;> rfl
  map_smul' r c := by ext (i | i) <;> rfl
  left_inv c := rfl
  right_inv v := by ext (i | i) <;> fin_cases i <;> rfl

/-- The two values of a pair as a function on `Fin 1 ⊕ Fin 1`. -/
theorem prodEquivFun_apply (c : ℤ × ℤ) (a : Fin 1 ⊕ Fin 1) :
    prodEquivFun c a = Sum.elim (fun _ => c.1) (fun _ => c.2) a :=
  rfl

/-- The basis of the first homology of the torus by the two coordinate circles. -/
def circleBasis : Module.Basis (Fin 1 ⊕ Fin 1) ℤ
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))) :=
  Module.Basis.ofEquivFun ((LinearEquiv.ofBijective windingValues windingValues_bijective).trans
    prodEquivFun)

/-- The coordinates in the basis of the circles are the winding values. -/
theorem circleBasis_equivFun (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))) :
    circleBasis.equivFun y = prodEquivFun (windingValues y) := by
  rw [circleBasis, Module.Basis.equivFun_ofEquivFun]
  rfl

/-- The basis of the circles consists of the two circles. -/
theorem circleBasis_apply :
    circleBasis (.inl 0) = circleOne ∧ circleBasis (.inr 0) = circleTwo := by
  refine ⟨circleBasis.equivFun.injective ?_, circleBasis.equivFun.injective ?_⟩
  · rw [circleBasis_equivFun circleOne, windingValues_circleOne]
    ext (i | i) <;> simp [prodEquivFun_apply, Fin.eq_zero i]
  · rw [circleBasis_equivFun circleTwo, windingValues_circleTwo]
    ext (i | i) <;> simp [prodEquivFun_apply, Fin.eq_zero i]

/-- The winding values of the image of the Poincaré dual of `v` under the map of `M`. -/
theorem windingValues_map_dualMap (M : Matrix (Fin 2) (Fin 2) ℤ)
    (v : singularCohomologyB ℤ (FlatTorus 2) ℤ 1) :
    windingValues ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (matrixContinuousMap M))).hom
        (dualMap v)) =
      (M 0 0 * periodTwo ℤ v - M 0 1 * periodOne ℤ v,
        M 1 0 * periodTwo ℤ v - M 1 1 * periodOne ℤ v) := by
  refine Prod.ext ?_ ?_
  · change singularCohomologyB.kronecker ℤ (FlatTorus 2) ℤ 1 (windingClassOne ℤ) _ = _
    rw [← singularCohomologyB.kronecker_map, kronecker_dualMap, periodForm_apply,
      periodOne_map_matrixContinuousMap, periodTwo_map_matrixContinuousMap,
      periodOne_windingClassOne, periodTwo_windingClassOne]
    simp
  · change singularCohomologyB.kronecker ℤ (FlatTorus 2) ℤ 1 (windingClassTwo ℤ) _ = _
    rw [← singularCohomologyB.kronecker_map, kronecker_dualMap, periodForm_apply,
      periodOne_map_matrixContinuousMap, periodTwo_map_matrixContinuousMap,
      periodOne_windingClassTwo, periodTwo_windingClassTwo]
    simp

/-- An integer matrix of size two indexed by `Fin 1 ⊕ Fin 1`. -/
def sumMatrix (M : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ :=
  Matrix.fromBlocks (M 0 0 • 1) (M 0 1 • 1) (M 1 0 • 1) (M 1 1 • 1)

/-- **The matrix of an induced map**: in the basis of the circles the map given by `M` has the
matrix `M`. -/
theorem toMatrix_circleBasis_matrixContinuousMap (M : Matrix (Fin 2) (Fin 2) ℤ) :
    LinearMap.toMatrix circleBasis circleBasis
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (matrixContinuousMap M))).hom =
      sumMatrix M := by
  ext a b
  rw [LinearMap.toMatrix_apply, ← Module.Basis.equivFun_apply, circleBasis_equivFun]
  rcases b with b | b <;> obtain rfl : b = 0 := Fin.eq_zero b
  · rw [circleBasis_apply.1, ← dualMap_windingClassTwo, windingValues_map_dualMap,
      periodOne_windingClassTwo, periodTwo_windingClassTwo]
    rcases a with a | a <;> simp [sumMatrix, prodEquivFun_apply, Matrix.intCast_apply, Fin.eq_zero a]
  · rw [circleBasis_apply.2, show circleTwo = dualMap (-windingClassOne ℤ) by
      rw [map_neg, dualMap_windingClassOne, neg_neg], windingValues_map_dualMap,
      map_neg, map_neg, periodOne_windingClassOne, periodTwo_windingClassOne]
    rcases a with a | a <;> simp [sumMatrix, prodEquivFun_apply, Matrix.intCast_apply, Fin.eq_zero a]

/-- The form of the torus on the basis of the circles is the standard symplectic matrix. -/
theorem homologyForm_circleBasis (i j : Fin 1 ⊕ Fin 1) :
    homologyForm (circleBasis i) (circleBasis j) = -Matrix.J (Fin 1) ℤ i j := by
  rcases i with i | i <;> rcases j with j | j <;> rw [Fin.eq_zero i, Fin.eq_zero j] <;>
    simp [circleBasis_apply.1, circleBasis_apply.2, Matrix.J, homologyForm_self,
      homologyForm_circleOne_circleTwo, homologyForm_circleTwo_circleOne]

end Manifold.FlatTorus

namespace Surface.FlatTorusExample

open Manifold

/-- The Dehn twist `(x, y) ↦ (x + y, y)` of the torus. -/
def shearMember : homeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2)) :=
  member FlatTorus.dehnTwist FlatTorus.preserves_dehnTwist

end Surface.FlatTorusExample
