/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Manifold.TangentFraming
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A framed manifold is oriented

A framing carries the coordinate vectors to a continuous frame, and the orientations in which a
continuous frame is positive are locally constant.

## Main results

* `Manifold.IsTangentFraming.nonempty_orientation`: a framed manifold has an orientation.
-/

open Module
open scoped Manifold

namespace Manifold

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p}

/-- A framed manifold has an orientation, the one in which the frames are positive. -/
theorem IsTangentFraming.nonempty_orientation (hF : IsTangentFraming F) :
    Nonempty (Orientation I M) :=
  ⟨{ toFun := fun x => (((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map (F x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation
     locally_const := Orientation.eventually_map_frame_orientation finrank_euclideanSpace_fin
      (fun x => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map (F x))
      fun i => (hF.1.comp (continuous_id.prodMk
        (continuous_const (y := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis i)))).congr
        fun x => by simp [Basis.map_apply] }⟩

end Manifold
