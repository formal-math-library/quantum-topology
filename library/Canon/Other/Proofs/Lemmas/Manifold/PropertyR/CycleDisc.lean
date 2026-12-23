import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.FaceDisc
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Setting

/-!
# A disc face bounded by a Scharlemann cycle

A disc in a collared sphere that fills, in vertex discs of half the radius of the tube, the sectors
between two neighbouring marks, whose rim runs through such corners and along edges in the reducing
sphere, and whose interior meets that sphere only away from the rim.

## Main definitions

* `Canon.PropertyR.SurgerySphere.CycleDisc`, `Canon.PropertyR.SurgerySphere.CycleDisc.face`
-/

noncomputable section

open Set Metric Topology Filter Function

namespace Canon.PropertyR.SurgerySphere

variable {K : Knot} (S : SurgerySphere K)

/-- A disc face of the graph on a collared sphere whose corners all lie between the same two
neighbouring marks: the data of a Scharlemann cycle. -/
structure CycleDisc (c : TwoSphere × ℝ → SphereThree) where
  /-- The angle at which the corners begin. -/
  lo : ℝ
  /-- The angle at which the corners end. -/
  hi : ℝ
  lo_lt_hi : lo < hi
  hi_lt : hi < lo + 2 * Real.pi
  lo_mem : Circle.exp lo ∈ S.marks
  hi_mem : Circle.exp hi ∈ S.marks
  gap : ∀ θ ∈ Ioo lo hi, Circle.exp θ ∉ S.marks
  /-- The points of the knot at the corners. -/
  corners : Finset Circle
  one_lt_card : 1 < corners.card
  /-- The points of the knot on the sphere. -/
  level : Finset Circle
  tube_mem_level : ∀ z w, ‖w‖ < 1 → S.tube (z, w) ∈ range (fun x => c (x, 0)) → z ∈ level
  tube_mem : ∀ z ∈ corners, ∀ w, ‖w‖ ≤ 1 → S.tube (z, w) ∈ range fun x => c (x, 0)
  /-- The face. -/
  disc : ℂ → TwoSphere
  continuousOn_disc : ContinuousOn disc (closedBall 0 1)
  injOn_disc : InjOn disc (closedBall 0 1)
  disc_tube : ∀ x ∈ ball (0 : ℂ) 1, ∀ z w, ‖w‖ < 1 → c (disc x, 0) = S.tube (z, w) →
    z ∈ corners ∧ w ∈ sector lo hi ∧ 1 / 2 < ‖w‖
  tube_disc : ∀ z ∈ corners, ∀ w ∈ sector lo hi, 1 / 2 < ‖w‖ → ‖w‖ < 1 →
    S.tube (z, w) ∈ (fun x => c (disc x, 0)) '' ball 0 1
  disc_rim : ∀ x ∈ sphere (0 : ℂ) 1, c (disc x, 0) ∈ S.planar ∨
    ∃ z ∈ corners, ∃ w, ‖w‖ < 1 ∧ c (disc x, 0) = S.tube (z, w)
  disc_circles : ∀ x ∈ sphere (0 : ℂ) 1,
    x ∉ closure (ball 0 1 ∩ (fun y => c (disc y, 0)) ⁻¹' S.planar)
  /-- The levels of the sphere all increase or all decrease along the knot at the corners. -/
  side :
    (∀ z ∈ corners, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ q, c q = S.tube (z * Circle.exp t, 0) →
      (0 ≤ q.2 ↔ 0 ≤ t)) ∨
    ∀ z ∈ corners, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ q, c q = S.tube (z * Circle.exp t, 0) →
      (q.2 ≤ 0 ↔ 0 ≤ t)
  /-- The corner at which the rim goes on after the edge at a corner. -/
  next : Circle → Circle
  next_mem : ∀ z ∈ corners, next z ∈ corners
  next_ne : ∀ z ∈ corners, next z ≠ z
  edge : ∀ z ∈ corners, ∃ α β : ℝ,
    c (disc (Circle.exp α : ℂ), 0) = S.tube (z, ((1 / 2 : ℝ) : ℂ) * Circle.exp hi) ∧
    c (disc (Circle.exp β : ℂ), 0) = S.tube (next z, ((1 / 2 : ℝ) : ℂ) * Circle.exp lo) ∧
    ∀ t ∈ uIcc α β, c (disc (Circle.exp t : ℂ), 0) ∈ S.planar

variable {S}

/-- The face disc of a cycle disc. -/
def CycleDisc.face {c : TwoSphere × ℝ → SphereThree} (D : S.CycleDisc c) :
    FaceDisc S.tube S.planar c D.corners fun _ => {(D.lo, D.hi)} where
  end_mem _ _ q hq r hr := by
    rw [Finset.mem_singleton.1 hq]
    exact ⟨(S.tube_mem_planar_iff _ _ hr.1).2 D.lo_mem,
      (S.tube_mem_planar_iff _ _ hr.1).2 D.hi_mem⟩
  level := D.level
  tube_mem_level := D.tube_mem_level
  tube_mem := D.tube_mem
  disc := D.disc
  continuousOn_disc := D.continuousOn_disc
  injOn_disc := D.injOn_disc
  disc_tube := by simpa [sectors] using D.disc_tube
  tube_disc := by simpa [sectors] using D.tube_disc
  disc_rim := D.disc_rim
  disc_circles := D.disc_circles
  side := D.side

end Canon.PropertyR.SurgerySphere
