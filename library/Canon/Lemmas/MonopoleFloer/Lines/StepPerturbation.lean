/-
The perturbations of short steps along a path of data of monopole Floer theory.
-/
import Canon.Lemmas.MonopoleFloer.Lines.ShortSteps

/-!
# The perturbations of short steps

During a short step along a path of data the one-forms of the path act.  Long before the step they
are blended with a perturbation of the first datum, and long after it with one of the second datum.

## Main definition

* `FurtherProofs.MonopoleKnot.DataPath.stepPerturbation`: the perturbations.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.stepPerturbation_of_abs_le`: around the step.
* `FurtherProofs.MonopoleKnot.DataPath.stepPerturbation_of_nonpos`,
  `FurtherProofs.MonopoleKnot.DataPath.stepPerturbation_of_one_le`: before and after it.
-/

open Real (smoothTransition)
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] (P : DataPath Y V)

/-- The perturbations of a short step from `s` to `s'`: `q` before it, `q'` after it, and the
one-forms of the path in between.  The one-form `b` acts, too. -/
def stepPerturbation (s s' : V) (q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y)
    (b : ℝ → Y → Fin 3 → ℝ) (r : ℝ) (x : MonopoleFloer.Field Y) : MonopoleFloer.Field Y :=
  (P.form ((TimeLine.step s s').toFun r), 0) +
    (Real.smoothTransition (-22 - r) • (q x - (P.form s, 0)) +
      Real.smoothTransition (r - 22) • (q' x - (P.form s', 0))) + (b r, 0)

variable {s s' : V} {r : ℝ} {q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {b : ℝ → Y → Fin 3 → ℝ} {x : MonopoleFloer.Field Y}

/-- Around the step only one-forms act. -/
theorem stepPerturbation_of_abs_le (hr : |r| ≤ 22) : P.stepPerturbation s s' q q' b r x =
    (P.form ((TimeLine.step s s').toFun r) + b r, 0) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hr
  rw [stepPerturbation, smoothTransition.zero_of_nonpos (x := -22 - r) (by linarith),
    smoothTransition.zero_of_nonpos (x := r - 22) (by linarith), zero_smul, zero_smul, add_zero,
    add_zero, Prod.mk_add_mk, add_zero]

/-- Before the step the first perturbation is blended with the one-form. -/
theorem stepPerturbation_of_nonpos (hr : r ≤ 0) : P.stepPerturbation s s' q q' b r x =
    (P.form s, 0) + smoothTransition (-22 - r) • (q x - (P.form s, 0)) + (b r, 0) := by
  have h1 : (TimeLine.step s s').toFun r = s := by
    simp [TimeLine.step, smoothTransition.zero_of_nonpos hr]
  rw [stepPerturbation, h1, smoothTransition.zero_of_nonpos (x := r - 22) (by linarith), zero_smul,
    add_zero]

/-- After the step the second perturbation is blended with the one-form. -/
theorem stepPerturbation_of_one_le (hr : 1 ≤ r) : P.stepPerturbation s s' q q' b r x =
    (P.form s', 0) + smoothTransition (r - 22) • (q' x - (P.form s', 0)) + (b r, 0) := by
  have h1 : (TimeLine.step s s').toFun r = s' := by
    simp [TimeLine.step, smoothTransition.one_of_one_le hr]
  rw [stepPerturbation, h1, smoothTransition.zero_of_nonpos (x := -22 - r) (by linarith), zero_smul,
    zero_add]

end FurtherProofs.MonopoleKnot.DataPath
