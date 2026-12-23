/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BallCompress

/-!
# The compression of the plane onto a square

The compression of the line onto an interval, applied to both coordinates, carries the plane into
an open square by a smooth map with diagonal derivative.

## Main definitions

* `Skein.squareCompress ε`: the compression of the plane into the open square of half-side `3 + ε`,
  the identity on the square of half-side `3`.
-/

open Set
open scoped Manifold ContDiff

namespace Skein

/-- The compression of the plane into the open square of half-side `3 + ε`, coordinate by
coordinate; it is the identity on the square of half-side `3`. -/
noncomputable def squareCompress (ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun k => compressLine ε (z k)

/-- The coordinates of the compression of the plane. -/
theorem squareCompress_apply (ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    squareCompress ε z k = compressLine ε (z k) :=
  rfl

/-- The compression of the plane is smooth. -/
theorem contDiff_squareCompress (ε : ℝ) : ContDiff ℝ ∞ (squareCompress ε) := by
  rw [contDiff_euclidean]
  intro k
  exact (contDiff_compressLine ε).comp (contDiff_euclidean.1 contDiff_id k)

/-- The derivative of the compression of the plane is diagonal. -/
theorem fderiv_squareCompress_apply (ε : ℝ) (z v : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    fderiv ℝ (squareCompress ε) z v k = deriv (compressLine ε) (z k) * v k := by
  have hd : DifferentiableAt ℝ (squareCompress ε) z :=
    (contDiff_squareCompress ε).differentiable (by simp) z
  have h1 := ((hasFDerivWithinAt_euclidean (t := univ)).1
    hd.hasFDerivAt.hasFDerivWithinAt k).hasFDerivAt Filter.univ_mem
  have hl : HasDerivAt (compressLine ε) (deriv (compressLine ε) (z k)) (z k) :=
    ((contDiff_compressLine ε).differentiable (by simp) (z k)).hasDerivAt
  have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => y k)
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have h2 := hl.comp_hasFDerivAt z hp
  have h3 := h1.unique h2
  have h4 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L v) h3
  simpa [mul_comm] using h4

end Skein
