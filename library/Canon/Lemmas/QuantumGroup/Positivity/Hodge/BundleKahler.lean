/-
Kähler forms on the steps of a tower of lines.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Tower.StepLines

/-!
# Kähler forms from the lines of a step

If positive combinations of the forms of the lines of the base are Kähler, so are those of these
lines and the tautological line on a projective bundle over it.

## Main results

* `HodgeRiemann.ChartAtlas.LineFamily.isKahler_sum_stepLines`: lines of the base and of a step.
-/

noncomputable section

namespace HodgeRiemann.ChartAtlas.LineFamily

open ProjectiveFrame

variable {ι : Type} [Fintype ι] {d r : ℕ} {X : ChartAtlas ι d}

variable {G : Type} [Fintype G] {m : G → Type} [∀ g, Fintype (m g)]

/-- Positive combinations of the lines of the base and of the tautological line of a step are
Kähler if those of the base are. -/
theorem isKahler_sum_stepLines {k : Type} [Fintype k] (F : ProjectiveFrame X k r)
    (L : ∀ g, X.LineFamily (m g)) {c : G → ℝ} (hη : X.IsKahler (∑ g, c g • (L g).curvature))
    {a : ℝ} (ha : 0 < a) :
    F.step.IsKahler
      ((∑ g, c g • (F.pullbackLine (L g)).curvature) + a • F.tautological.curvature) := by
  rw [curvature_tautological]
  simpa only [curvature_pullbackLine, map_sum, map_smul] using F.isKahler_step hη ha

end HodgeRiemann.ChartAtlas.LineFamily
