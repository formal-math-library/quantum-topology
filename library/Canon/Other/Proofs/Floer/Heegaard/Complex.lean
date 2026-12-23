import Canon.Other.Proofs.Floer.Heegaard.Domain
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The chain complex of a nice diagram
-/

open Set
open scoped Manifold ContDiff

namespace Canon.Floer.Heegaard.CurveSystem

variable {S : Type*} [TopologicalSpace S] {m k : ℕ} (H : CurveSystem S m k)
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  (o : ManifoldOrientation (𝓡 2) S)

/-- The vertices of a 2-chain with coefficients zero and one: the crossings at which it fills an
odd number of quadrants, that is, where its boundary turns from an alpha to a beta curve. -/
def vertices (φ : H.Chain) : Set S := {p ∈ H.crossings | Odd (H.cornerSum o φ p)}

/-- `φ` is an empty embedded `2n`-gon from `x` to `y`: a domain in `π₂⁰(x, y)` with coefficients
zero and one whose support is an embedded closed disc with `2n` vertices, at each of which its
point measure is `1/4`, and with no point of `x` or `y` in its interior.


-/
structure IsEmptyEmbeddedPolygon (n : ℕ) (x y : H.Generator) (φ : H.Chain) : Prop where
  isBasepointFreeDomain : H.IsBasepointFreeDomain o x y φ
  coeff : ∀ R, φ R = 0 ∨ φ R = 1
  isDisc : ∃ e : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → S,
    Topology.IsEmbedding e ∧ range e = H.support φ
  finite_vertices : (H.vertices o φ).Finite
  card_vertices : (H.vertices o φ).ncard = 2 * n
  cornerSum_eq_one : ∀ p ∈ H.vertices o φ, H.cornerSum o φ p = 1
  empty : ∀ i, x.point i ∉ interior (H.support φ) ∧ y.point i ∉ interior (H.support φ)

/-- The coefficient of `y` in the boundary of `x`: the number, modulo two, of empty embedded
bigons and squares from `x` to `y`. -/
noncomputable def boundaryCoeff (x y : H.Generator) : ZMod 2 :=
  (Nat.card {φ : H.Chain //
    H.IsEmptyEmbeddedPolygon o 1 x y φ ∨ H.IsEmptyEmbeddedPolygon o 2 x y φ} : ℕ)

variable [Fintype H.Generator]

/-- The linear map on the vector space over `ZMod 2` with a basis of generators that counts empty
embedded bigons and squares.

-/
noncomputable def polygonBoundary : (H.Generator → ZMod 2) →ₗ[ZMod 2] (H.Generator → ZMod 2) :=
  Matrix.mulVecLin (Matrix.of fun y x => H.boundaryCoeff o x y)

/-- The kernel of the count of bigons and squares modulo its image.

-/
abbrev polygonHomology : Type _ :=
  LinearMap.ker (H.polygonBoundary o) ⧸
    (LinearMap.range (H.polygonBoundary o)).comap (LinearMap.ker (H.polygonBoundary o)).subtype

end Canon.Floer.Heegaard.CurveSystem
