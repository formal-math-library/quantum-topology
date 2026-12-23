import Canon.Lemmas.Port.Notions.Manifold.StandardOrientation
import Canon.Lemmas.Port.Notions.Skein.FramedLink
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Frames, windows and vertically framed links in space

Facts about the witness links that do not mention the skein module: which affine maps carry the
standard frame to a positive one, the window around a round circle, and a sixth root of unity.
-/

noncomputable section

open Module
open scoped Manifold ContDiff

namespace Port.Skein.Closure

lemma differential_eq_fderiv (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3)) : differential (𝓡 3) (𝓡 3) φ p = fderiv ℝ φ p := by
  rw [differential, mfderiv_eq_fderiv]

/-- The standard orientation is the one in which the standard frame has positive determinant. -/
lemma isPositiveFrame_std (x : EuclideanSpace ℝ (Fin 3)) (v : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (h : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) :
    IsPositiveFrame ((standardOrientation 3).orient x) (fun i => v (Fin.cast h i)) ↔
      0 < Matrix.det (Matrix.of fun i j => v j i) := by
  rw [show (standardOrientation 3).orient x = euclideanOrientation 3 from rfl, euclideanOrientation,
    Basis.isPositiveFrame_orientation, Basis.det_reindex, Basis.det_apply]
  refine Iff.of_eq (congrArg (fun M => 0 < Matrix.det M) ?_)
  ext i j
  simp [Basis.toMatrix_apply]

/-- An affine map carries the standard frame to a positive frame if its determinant is positive. -/
lemma isPositiveFrame_affine (c : EuclideanSpace ℝ (Fin 3))
    (L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hdet : 0 < Matrix.det (Matrix.of fun i j => L (EuclideanSpace.single j 1) i))
    (h : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) (p : EuclideanSpace ℝ (Fin 3)) :
    IsPositiveFrame ((standardOrientation 3).orient (c + L p)) fun i =>
      differential (𝓡 3) (𝓡 3) (fun q => c + L q) p
        (EuclideanSpace.single (Fin.cast h i) (1 : ℝ)) := by
  have hd : ∀ v, differential (𝓡 3) (𝓡 3) (fun q => c + L q) p v = L v := fun v => by
    rw [differential_eq_fderiv, (L.hasFDerivAt.const_add c).fderiv]
    rfl
  exact (isPositiveFrame_std _ (fun j => differential (𝓡 3) (𝓡 3) (fun q => c + L q) p
    (EuclideanSpace.single j (1 : ℝ))) h).2 (by simpa only [hd] using hdet)

/-- The identity carries the standard frame to a positive frame. -/
lemma isPositiveFrame_id (h : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3)
    (p : EuclideanSpace ℝ (Fin 3)) :
    IsPositiveFrame ((standardOrientation 3).orient (id p)) fun i =>
      differential (𝓡 3) (𝓡 3) id p (EuclideanSpace.single (Fin.cast h i) (1 : ℝ)) := by
  have h' := isPositiveFrame_affine 0 (.refl ℝ _) (by simp [Matrix.det_fin_three]) h p
  rw [show (fun q : EuclideanSpace ℝ (Fin 3) => 0 + ContinuousLinearEquiv.refl ℝ _ q) = id by
    funext q; simp] at h'
  simpa using h'

end Port.Skein.Closure
