import Canon.Lemmas.Port.Manifold.Unknot.Tube
import Canon.Lemmas.Port.Notions.Manifold.Casson.ReciprocalSurgery
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The Seifert-framed tube about the unit circle

The standard tube about the unit circle in `ℝ³` is oriented, and its longitude bounds above the
plane of the circle.
-/

noncomputable section

open Topology Module Set
open scoped _root_.Manifold ContDiff

namespace Port.UnknotTube

theorem isPositiveFrame_standard_single (p : V) :
    IsPositiveFrame ((standardOrientation 3).orient p)
      fun i => EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) := by
  have h := isPositiveFrame_orientation_self ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm))
  convert h using 1
  · rfl
  · funext i
    simp

end Port.UnknotTube

end
