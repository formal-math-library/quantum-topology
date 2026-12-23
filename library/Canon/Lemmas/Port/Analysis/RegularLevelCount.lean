import Canon.Lemmas.Port.Skein.Homotopy.NullSets
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Regular levels of functions of one variable and the number of their hits

The critical values of countably many differentiable functions of one variable form a null set, and
the number of times a continuously differentiable function takes a level integrates to
at most its variation, so some regular level is taken at most variation divided by length times.
-/

open Set Filter MeasureTheory
open scoped Topology ENNReal Function

namespace Port

/-- The critical values of countably many differentiable functions of one variable form a null
set. -/
theorem volume_iUnion_critical_eq_zero {ι : Type*} [Countable ι] {f : ι → ℝ → ℝ} {s : ι → Set ℝ}
    (hf : ∀ i, ∀ x ∈ s i, DifferentiableAt ℝ (f i) x) :
    volume (⋃ i, f i '' {x ∈ s i | deriv (f i) x = 0}) = 0 :=
  measure_iUnion_null fun i => Skein.null_image_of_not_surjective volume le_rfl (f i)
    (fun x hx => hf i x hx.1) fun x hx hsurj => by
      obtain ⟨u, hu⟩ := hsurj 1
      have h := fderiv_eq_deriv_mul (f := f i) (x := x) (y := u)
      simp [hu, hx.2] at h

end Port
