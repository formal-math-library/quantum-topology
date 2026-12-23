import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Setting

/-!
# Good levels for a surgery sphere

A second collared sphere in the three-sphere is a good level for a surgery sphere of a knot when
it meets the tube of the knot in meridian discs, is crossed there by the knot, is transverse to the
trace of the surgery sphere, and no arc of the intersection of the two cuts off, with an arc of
one meridian circle, a disc of the surgery sphere free of the meridian discs.

## Main definitions

* `Canon.PropertyR.SurgerySphere.coordinate`: the collar coordinate, read in the complement of
  the knot.
* `Canon.PropertyR.SurgerySphere.IsTrivialArc`
* `Canon.PropertyR.SurgerySphere.GoodLevel`
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

local instance goodLevel_nonempty_sphere : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype

namespace Canon.PropertyR.SurgerySphere

variable {K : Knot} (S : SurgerySphere K)

/-- The collar coordinate of the surgery sphere, read in the complement of the knot. It has a
meaning only where the map lands in the collar, as it does near the trace. -/
def coordinate (x : SphereThree) : ℝ := (invFun S.collar (S.map x)).2

/-- A closed disc of the surgery sphere that meets the meridian discs of radius one half exactly
in its lower half circle and has its open upper half circle in the zero set of `side`: an arc of
that set cuts it off. -/
structure IsTrivialArc (side : SphereThree → ℝ)
    (D : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : Prop where
  continuousOn : ContinuousOn D (closedBall 0 1)
  injOn : InjOn D (closedBall 0 1)
  mem_newTube_iff : ∀ w ∈ closedBall (0 : ℂ) 1,
    S.collar (D w, 0) ∈ S.newTube '' (univ ×ˢ closedBall 0 (1 / 2)) ↔ ‖w‖ = 1 ∧ w.im ≤ 0
  upper : ∀ w : ℂ, ‖w‖ = 1 → 0 < w.im →
    ∃ x ∈ S.planar, side x = 0 ∧ S.map x = S.collar (D w, 0)

/-- A collared sphere in the three-sphere, the zero set of `side`, that meets the tube in meridian
discs, is crossed by the knot, is transverse to the trace and has no trivial arc. -/
structure GoodLevel where
  /-- A function with the level as its zero set. -/
  side : SphereThree → ℝ
  /-- The level, with a collar. -/
  collar : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → SphereThree
  contMDiff_side : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ side
  collar_isOpenEmbedding : IsOpenEmbedding collar
  collar_isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ collar
  side_eq_zero_iff : ∀ x, side x = 0 ↔ x ∈ range fun y => collar (y, 0)
  side_collar_pos : ∀ y t, 0 < side (collar (y, t)) ↔ 0 < t
  /-- The points of the knot on the level, in the parameter of the tube. -/
  points : Finset Circle
  points_nonempty : points.Nonempty
  tube_mem_iff : ∀ z, ∀ w : ℂ, ‖w‖ ≤ 1 → (side (S.tube (z, w)) = 0 ↔ z ∈ points)
  crossing : ∀ z ∈ points, deriv (fun t => side (S.tube (z * Circle.exp t, 0))) 0 ≠ 0
  transverse : ∀ x ∈ S.planar, side x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (side y, S.coordinate y)) x)
  no_trivialArc : ∀ D, ¬ S.IsTrivialArc side D

end Canon.PropertyR.SurgerySphere

end
