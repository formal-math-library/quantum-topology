/-
Stages ended at an earlier time.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.History
import Canon.Lemmas.RicciFlow.Setting

/-!
# Truncated stages

A stage of a bubbling-off solution stopped at a time inside it is a stage, valid when the stage
is.  Histories are truncated with it in `Surgery.Existence.Restriction`.

* `Riemannian.Surgery.Stage.truncate`: the shorter stage.
* `Riemannian.Surgery.Stage.IsValid.truncate`: it is valid.
-/

open scoped Manifold ContDiff
open Bundle Set

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)

universe u

/-- A stage ended at an earlier time. -/
def Stage.truncate (S : Stage.{u}) (t : ℝ) (h : S.start < t) (h' : t ≤ S.finish) : Stage.{u} where
  space := S.space
  start := S.start
  finish := t
  metric := S.metric
  flow := S.flow.mono (Icc_subset_Icc_right h') ordConnected_Icc
    ⟨S.start, left_mem_Icc.2 h.le, t, right_mem_Icc.2 h.le, h.ne⟩

/-- A truncated stage stays valid. -/
theorem Stage.IsValid.truncate {P : SurgeryParams} {S : Stage.{u}} (hS : S.IsValid P) {t : ℝ}
    (h : S.start < t) (h' : t ≤ S.finish) : (S.truncate t h h').IsValid P :=
  ⟨hS.start_nonneg, h'.trans hS.finish_le, fun s hs => hS.pinched s ⟨hs.1, hs.2.trans h'⟩,
    fun s hs => hS.scal_le s ⟨hs.1, hs.2.trans h'⟩⟩

end Riemannian.Surgery

end
