import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.FaceSides.Trace
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece

/-!
# An edge filled by a surgery sphere

The edge of a piece is read through the filling of its sutures as a sphere in zero surgery that
meets the new solid torus in meridian discs, two for each filled suture, told apart by the sign of
the crossing of the new core.

## Main definitions

* `Canon.Sutured.Piece.IsFilledBy`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Sutured.Piece

open PropertyR

variable {K : Knot}

/-- The sphere is the filling of the edge: off the filled sutures the edge is carried onto the
trace of the sphere, keeping the level; the half annulus about the knot over a mark comes back to a
collar of a filled suture, on the inner side where the new core leaves, on the outer where it
enters. -/
structure IsFilledBy (P : Piece SphereThree) (S : SurgerySphere K) (r : ℝ)
    (pull : SphereThree → SphereThree) (rim : Circle → Circle → SphereThree)
    (inner outer : Set SphereThree) : Prop where
  exists_mark : ∃ u ∈ S.marks, S.markSign u = 1
  continuousOn_pull : ContinuousOn pull S.planar
  bijOn_pull : BijOn pull S.planar (P.edge \ P.filled)
  exists_push : ∃ push : SphereThree → SphereThree,
    ContinuousOn push (P.edge \ P.filled) ∧ LeftInvOn push pull S.planar
  height_pull : ∀ x ∈ S.planar, (pull x).1 3 = r ↔ x.1 3 = r
  continuousOn_collar : ∀ u ∈ S.marks, ContinuousOn (fun p : Circle × ℝ =>
    if p.2 = 0 then rim u p.1 else pull (S.tube (p.1, (p.2 : ℂ) * u))) (univ ×ˢ Icc 0 1)
  height_rim : ∀ u ∈ S.marks, ∀ θ, (rim u θ).1 3 = r ↔ (S.tube (θ, 0)).1 3 = r
  filled_eq : ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
    P.filled = uncurry rim '' ({u | u ∈ S.marks ∧ S.markSign u = σ} ×ˢ univ)
  injOn_rim : ∀ σ : ℤ, InjOn (uncurry rim) ({u | u ∈ S.marks ∧ S.markSign u = σ} ×ˢ univ)
  inner_half : ∀ u ∈ S.marks, S.markSign u = 1 → ∀ θ, ∀ t ∈ Ioc (0 : ℝ) 1,
    pull (S.tube (θ, (t : ℂ) * u)) ∈ inner
  outer_half : ∀ u ∈ S.marks, S.markSign u = -1 → ∀ θ, ∀ t ∈ Ioc (0 : ℝ) 1,
    pull (S.tube (θ, (t : ℂ) * u)) ∈ outer
  isPreconnected_outer : IsPreconnected outer

end Canon.Sutured.Piece

end
