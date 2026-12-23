/-
The curve under a vertically framed knot is determined by the knot up to its parametrisation.
-/
import Canon.Lemmas.Skein.SLnWebs.Parametrisation
import Canon.QuantumTrace.SLn.Monodromy

/-!
# The projection of a vertically framed knot

A knot with blackboard framing lies over exactly one oriented closed curve, its projection: the
curves over which it lies differ by changes of parameter which keep the orientation.  So being
such a knot is a property of the web alone, and the curve is no further datum.

## Main statement

* `Skein.FramedWeb.IsVerticalKnot.exists_reparametrisation`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.FramedWeb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] [T2Space S] {n : ℕ}

/-- **The curve of a vertically framed knot is unique up to its parametrisation.** -/
theorem IsVerticalKnot.exists_reparametrisation {W : FramedWeb I S n}
    {α β : C(AddCircle (1 : ℝ), S)} (hα : W.IsVerticalKnot α) (hβ : W.IsVerticalKnot β) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, φ (t + 1) = φ t + 1) ∧ (∀ t, 0 < deriv φ t) ∧
      ∀ t : ℝ, β (φ t : AddCircle (1 : ℝ)) = α (t : AddCircle (1 : ℝ)) := by
  obtain ⟨c, hp, hf, -, -, hc⟩ := hα
  obtain ⟨d, hp', hf', -, -, hd⟩ := hβ
  obtain ⟨i, φ, hφ, hper, -⟩ :=
    hp.exists_circle_reparametrisation hp' (hf.symm.trans hf') rfl 0
  exact ⟨φ, contDiffOn_univ.1 hφ.1, hper, fun t => by simpa using hφ.2.2.1 t (mem_univ t),
    fun t => (hd (φ t)).1.symm.trans
      ((congrArg Prod.fst (hφ.2.2.2.1 t (mem_univ t)).1).trans (hc t).1)⟩

end Skein.FramedWeb
