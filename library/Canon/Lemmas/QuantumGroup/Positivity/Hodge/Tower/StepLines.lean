/-
Families of lines on a projective bundle.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.FubiniStudy.Global
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Tower.LineClass

/-!
# Families of lines on a projective bundle

A projective bundle carries the lines of the base and the tautological line.

* `HodgeRiemann.ChartAtlas.ProjectiveFrame.pullbackLine`: a family of lines of the base.
* `HodgeRiemann.ChartAtlas.ProjectiveFrame.tautological`: the tautological line.
-/

open scoped ContDiff

noncomputable section

namespace HodgeRiemann.ChartAtlas.ProjectiveFrame

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} {m : Type} [Fintype m] {r : ℕ}
  (F : ProjectiveFrame X m r) {n : Type} [Fintype n]

/-- A family of lines of the base on the projective bundle. -/
def pullbackLine (L : X.LineFamily n) : F.step.LineFamily n where
  vec p w := L.vec p.1 (baseProj d r w)
  contDiff_vec p := (L.contDiff_vec p.1).comp (baseProj d r).contDiff
  ne_zero p w := L.ne_zero p.1 _
  compatible p q w hw := by
    rw [show baseProj d r (F.step.trans p q w) = X.trans p.1 q.1 (baseProj d r w) from
      F.baseProj_stepTrans p q w]
    exact L.compatible p.1 q.1 _ hw.1

/-- The form of a family of lines of the base is pulled back. -/
theorem curvature_pullbackLine (L : X.LineFamily n) :
    (F.pullbackLine L).curvature = pullbackBase d r L.curvature := by
  funext p w
  rw [pullbackBase_apply]
  refine (fsForm_comp (L.contDiffAt_two p.1 _) (L.ne_zero p.1 _)
    (baseProj d r).contDiff.contDiffAt).trans ?_
  rw [((baseProj d r).restrictScalars ℝ).hasFDerivAt.fderiv (f := fun w => baseProj d r w)]
  rfl

/-- The tautological line. -/
def tautological : F.step.LineFamily m where
  vec p := F.line p
  contDiff_vec := F.contDiff_line
  ne_zero := F.line_ne_zero
  compatible _ _ _ hw := ⟨_, F.line_stepTrans hw⟩

/-- The form of the tautological line is its class. -/
theorem curvature_tautological : F.tautological.curvature = F.lineClass := by
  funext p
  refine congrArg ddForm (funext fun w => congrArg Real.log ?_)
  exact ((Fintype.equivFin m).symm.sum_comp fun k => Complex.normSq (F.line p w k)).symm

end HodgeRiemann.ChartAtlas.ProjectiveFrame
