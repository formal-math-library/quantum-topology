/-
Quantities along the trajectories of a bubbling-off solution.
-/
import Canon.Lemmas.Riemannian.Global.LocalIsometry
import Canon.Lemmas.Riemannian.Surgery.Existence.History

/-!
# Quantities backwards in time

A point of the last stage of a history is followed backwards through the identifications of the
surgeries; a quantity defined at the points and times of the stages has a value along it.

* `Riemannian.Surgery.History.valueBack`, `History.scalBack`: a quantity, and the scalar curvature,
  at an earlier time.
* `Riemannian.Surgery.History.scal_start_eq`: the scalar curvature across a surgery.
-/

open scoped Manifold ContDiff Topology
open Bundle Set

noncomputable section

namespace Riemannian.Surgery

universe u

variable {P : SurgeryParams} {S : Stage.{u}} {H : History S}

namespace History

/-- The value at the time `t` of a quantity at a point of the last stage followed backwards, by
the stage that exists at that time. -/
def valueBack {α : Sort*} (f : ∀ S : Stage.{u}, ℝ → S.space.carrier → α) :
    {S : Stage.{u}} → History S → ℝ → S.space.carrier → α
  | _, .start S, t, x => f S t x
  | _, .surgery H B old, t, x => if B.start ≤ t then f B t x else H.valueBack f t (old x)

/-- The scalar curvature at an earlier time of a point of the last stage. -/
def scalBack (H : History S) (t : ℝ) (x : S.space.carrier) : ℝ :=
  H.valueBack (fun S t x => Global.scal (S.metric t) x) t x

/-- During the last stage a quantity has its present value. -/
theorem valueBack_of_start_le {α : Sort*} (f : ∀ S : Stage.{u}, ℝ → S.space.carrier → α) {t : ℝ}
    (ht : S.start ≤ t) (x : S.space.carrier) : H.valueBack f t x = f S t x := by
  cases H with
  | start S => rfl
  | surgery H B old => exact if_pos ht

/-- During the last stage the scalar curvature is the present one. -/
theorem scalBack_of_start_le {t : ℝ} (ht : S.start ≤ t) (x : S.space.carrier) :
    H.scalBack t x = Global.scal (S.metric t) x :=
  valueBack_of_start_le _ ht x

/-- The scalar curvature at the beginning of a stage is that at the end of the one before. -/
theorem scal_start_eq {A B : Stage.{u}}
    {old : OpenPartialHomeomorph B.space.carrier A.space.carrier} (h : IsSurgery P A B old)
    {x : B.space.carrier} (hx : x ∈ old.source) :
    Global.scal (B.metric B.start) x = Global.scal (A.metric A.finish) (old x) :=
  Global.scal_comp_eq h.contMDiffOn_old h.isometry hx

end History

end Riemannian.Surgery
