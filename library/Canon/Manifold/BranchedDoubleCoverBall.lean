/-
Double covers of the 4-ball branched along properly embedded surfaces.
-/
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Topology.Covering.Basic

/-!
# Branched double covers of the 4-ball

A double cover of the 4-ball branched along a properly embedded surface `F` is a smooth map from a
compact 4-manifold with boundary onto the ball which is a two-sheeted covering away from `F` and
is, near `F`, the squaring map of the normal plane.  The covering manifold carries the lift of
the orientation of the ball.

## Main definition

* `Manifold.IsBranchedDoubleCoverOfBall o π F`: `π : M → B⁴` is a double cover branched along
  `F` and `o` is the lifted orientation of `M`.
-/

open scoped Manifold ContDiff Topology
open Metric

noncomputable section

namespace Manifold

/-- The model of a branched double cover: the map
`(y₀, y₁, y₂, y₃) ↦ (y₀, y₁, y₂² - y₃², 2 y₂ y₃)` of `ℝ⁴`, the square of the complex coordinate
`y₂ + i y₃` transverse to the plane `y₂ = y₃ = 0`. -/
def IsBranchedDoubleCoverOfBall.normalSquare (y : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  !₂[y 0, y 1, y 2 ^ 2 - y 3 ^ 2, 2 * y 2 * y 3]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) 1 M]

/-- The map `π` from the 4-manifold `M` with boundary to `ℝ⁴` is the **double cover of the unit
ball `B⁴` branched along the properly embedded surface `F`**, and `o` is the orientation of `M`
lifted from that of the ball.  In detail:

* `M` is compact and Hausdorff, and `π` is smooth, maps `M` onto the closed unit ball and carries
  the boundary of `M`, and no other point, to the boundary sphere;
* over the ball minus `F` it is a two-sheeted covering, and `o` is carried by its differential,
  a linear isomorphism at these points, to the standard orientation of `ℝ⁴`;
* every point of `F` has a chart `φ` of `ℝ⁴` in which the ball is the half-space `y₀ ≥ 0` and
  `F` its intersection with the plane `y₂ = y₃ = 0`, and a chart `e` of `M` on the whole
  preimage of the domain of `φ` in which `π` is the squaring map
  `(y₀, y₁, z) ↦ (y₀, y₁, z²)`, `z = y₂ + i y₃`, on the preimage of the range of `φ`.

See more: kindred-geometric-flyping p.8
Convention: the ball is the closed unit ball of `ℝ⁴` with the standard orientation; the smooth structure of the cover along the branch set is the one in which the map is the complex square in the normal plane. -/
def IsBranchedDoubleCoverOfBall (o : Orientation (𝓡∂ 4) M) (π : M → EuclideanSpace ℝ (Fin 4))
    (F : Set (EuclideanSpace ℝ (Fin 4))) : Prop :=
  T2Space M ∧ CompactSpace M ∧ ContMDiff (𝓡∂ 4) (𝓡 4) ∞ π ∧
    Set.range π = closedBall 0 1 ∧
    π ⁻¹' sphere 0 1 = (𝓡∂ 4).boundary M ∧
    (∀ x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (x : EuclideanSpace ℝ (Fin 4)) ∉ F →
      IsEvenlyCovered ((closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1).restrictPreimage π) x
        (Fin 2)) ∧
    (∀ q, π q ∉ F → o.PreservesAt (Orientation.euclidean 4) π q) ∧
    ∀ x ∈ F, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4)), x ∈ φ.source ∧
      φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ F) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} ∧
      ∃ e ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ M,
        e.source = π ⁻¹' φ.source ∧
        (e.extend (𝓡∂ 4)).target =
          IsBranchedDoubleCoverOfBall.normalSquare ⁻¹' φ.target ∩ {y | 0 ≤ y 0} ∧
        ∀ q ∈ e.source, φ (π q) = IsBranchedDoubleCoverOfBall.normalSquare (e.extend (𝓡∂ 4) q)

end Manifold
