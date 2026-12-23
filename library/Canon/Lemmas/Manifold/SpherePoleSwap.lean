/-
The half turn of the unit sphere of three-space which exchanges its two poles, as a
diffeomorphism.
-/
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.QuantumRep.InfiniteImage.AxisTwist

/-!
# The half turn of the sphere which exchanges the poles

The half turn `(p₀, p₁, p₂) ↦ (-p₀, p₁, -p₂)` of three-space about the second coordinate axis is
a linear isometry with positive determinant.  Its restriction to the unit sphere is a
diffeomorphism which preserves the standard orientation and exchanges the two poles
`(1, 0, 0)` and `(-1, 0, 0)`.

## Main definitions and results

* `Surface.poleSwap`: the half turn of three-space about the second axis, as a linear isometry;
  `Surface.poleSwap_apply`, `Surface.det_poleSwap_pos`.
* `Manifold.spherePoleSwap`: its restriction to the unit sphere, as a diffeomorphism;
  `Manifold.preserves_spherePoleSwap`: it preserves the standard orientation.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Surface

/-- The half turn of three-space about the second coordinate axis, `(p₀, p₁, p₂) ↦
(-p₀, p₁, -p₂)`, as a linear isometry: the half turn about the first axis carried over by the
cyclic permutation of the coordinates. -/
def poleSwap : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (coordCycle.trans (rotAxis Real.pi)).trans coordCycle.symm

/-- The half turn about the second axis in coordinates. -/
theorem poleSwap_apply (p : EuclideanSpace ℝ (Fin 3)) : poleSwap p = !₂[-p 0, p 1, -p 2] := by
  ext i
  fin_cases i <;> simp [poleSwap, rotAxis_apply]

/-- The half turn about the second axis is its own inverse. -/
theorem poleSwap_poleSwap (p : EuclideanSpace ℝ (Fin 3)) : poleSwap (poleSwap p) = p := by
  rw [poleSwap_apply, poleSwap_apply]
  ext i
  fin_cases i <;> simp

/-- The half turn about the second axis has positive determinant. -/
theorem det_poleSwap_pos :
    0 < LinearMap.det (poleSwap.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3)) := by
  have h : (poleSwap.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      (coordCycle.symm.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ₗ
        ((rotAxis Real.pi).toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin 3)) ∘ₗ
        (coordCycle.symm.toLinearEquiv.symm : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin 3)) := by
    ext p : 1
    rfl
  rw [h, LinearMap.det_conj]
  exact det_rotAxis_pos Real.pi

end Surface

namespace Manifold

attribute [local instance] fact_finrank_euclideanSpace_succ

/-- The **half turn of the sphere** which exchanges its two poles: the restriction to the unit
sphere of the half turn `(p₀, p₁, p₂) ↦ (-p₀, p₁, -p₂)` of three-space, as a diffeomorphism. -/
def spherePoleSwap :
    sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 where
  toEquiv := sphereEquiv Surface.poleSwap
  contMDiff_toFun := (contMDiff_sphereEquiv (n := 2) Surface.poleSwap).of_le le_top
  contMDiff_invFun := (contMDiff_sphereEquiv (n := 2) Surface.poleSwap.symm).of_le le_top

/-- The half turn of the sphere acts on a point as the half turn of three-space does. -/
theorem spherePoleSwap_val (x : sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) :
    (spherePoleSwap x).1 = Surface.poleSwap x.1 :=
  rfl

/-- The half turn of the sphere preserves the standard orientation. -/
theorem preserves_spherePoleSwap :
    (sphereOrientation 2).Preserves (sphereOrientation 2) spherePoleSwap :=
  (preserves_sphereEquiv_iff 2 Surface.poleSwap).2 Surface.det_poleSwap_pos

end Manifold
