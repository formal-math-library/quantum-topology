/-
Orientations of space and determinants.
-/
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Orientations of space and determinants

* `Manifold.Orientation.euclidean_preservesAt_iff_det_pos`: a map of `ℝⁿ` preserves the standard
  orientation at a point exactly when its derivative there has positive determinant.
-/

open scoped Manifold Real ContDiff
open Module

namespace Manifold

/-- A map of Euclidean space preserves the standard orientation at a point exactly when the
images of the standard basis vectors under its derivative there have positive determinant. -/
theorem Orientation.euclidean_preservesAt_iff_det_pos {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} :
    (Orientation.euclidean n).PreservesAt (Orientation.euclidean n) f x ↔
      0 < (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det
        fun j => fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)) := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have ho : ∀ y : EuclideanSpace ℝ (Fin n), (Orientation.euclidean n).toFun y =
      (((EuclideanSpace.basisFun (Fin n) ℝ).toBasis).reindex (finCongr hn.symm)).orientation :=
    fun y => (Basis.orientation_reindex _ _).symm
  have hb : ∀ j, (EuclideanSpace.basisFun (Fin n) ℝ).toBasis j = EuclideanSpace.single j (1 : ℝ) :=
    fun j => by simp
  constructor
  · rintro ⟨A, hA, hor⟩
    rw [ho, ho] at hor
    have h := (reindex_map_orientation_eq_iff hn hn A.finrank_eq
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      A).1 hor
    have h2 : (fun i => A ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis i) :
        Fin n → EuclideanSpace ℝ (Fin n)) =
        fun j => fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)) := by
      funext j
      have h3 := hA ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis j)
      rw [mfderiv_eq_fderiv] at h3
      exact h3.trans (congrArg (fderiv ℝ f x) (hb j))
    exact (congrArg (fun v : Fin n → EuclideanSpace ℝ (Fin n) =>
      0 < (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det v) h2).mp h
  · intro h
    refine Orientation.preservesAt_of_basis_det_pos hn hn
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (ho x) (ho (f x)) ?_
    have h2 : (fun i => mfderiv (𝓡 n) (𝓡 n) f x ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis i) :
        Fin n → EuclideanSpace ℝ (Fin n)) =
        fun j => fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)) := by
      funext j
      rw [mfderiv_eq_fderiv]
      exact congrArg (fderiv ℝ f x) (hb j)
    exact (congrArg (fun v : Fin n → EuclideanSpace ℝ (Fin n) =>
      0 < (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det v) h2).mpr h

end Manifold
