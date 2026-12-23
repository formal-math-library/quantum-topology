import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Points

/-!
# The two kinds of critical points on the blow-up

A configuration `(a, r, φ)` on the blow-up is critical in one of two ways.  On the boundary `a` is a
zero of the field restricted to the reducible configurations, and `φ` is an eigenvector of the
perturbed Dirac operator.  Off the boundary `(a, r φ)` is a zero of the field below.

## Main results

* `MonopoleFloer.isCriticalPoint_iff_exists_eigenvalue`: the two kinds.
-/

open scoped Manifold ContDiff
open Manifold MeasureTheory

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- **The critical points on the blow-up.**  A configuration is critical exactly if it is reducible,
its connection is a zero of the field on the reducible configurations and its spinor an eigenvector
of the perturbed Dirac operator, or if it is irreducible and lies over a zero of the field. -/
theorem isCriticalPoint_iff_exists_eigenvalue {c : BlownUp Y} (hc : IsConfiguration e c) :
    IsCriticalPoint he u q c ↔
      (c.radius = 0 ∧ (gradient he u q (c.form, 0)).1 = 0 ∧
        ∃ μ : ℝ, spinorGradient he u q c = μ • c.spinor) ∨
      (0 < c.radius ∧ gradient he u q (c.form, c.radius • c.spinor) = 0) := by
  rw [IsCriticalPoint, and_iff_right hc]
  obtain h0 | h0 := hc.2.1.eq_or_lt
  · have hb : c.blowDown = (c.form, 0) := by rw [BlownUp.blowDown, ← h0, zero_smul]
    simp only [← h0, lt_irrefl, false_and, or_false, true_and]
    constructor
    · exact fun h => ⟨hb ▸ congrArg Prod.fst h, rate he u q c,
        funext fun y => sub_eq_zero.1 (congrFun (congrArg (fun v => v.2.2) h) y)⟩
    · rintro ⟨h, μ, hμ⟩
      have hr : rate he u q c = μ := by
        simp only [rate, hμ, Pi.smul_apply, inner_smul_right, real_inner_self_eq_norm_sq,
          integral_const_mul, hc.2.2, mul_one]
      refine Prod.ext ?_ (Prod.ext ?_ (funext fun y => ?_))
      · exact (congrArg (fun x => (gradient he u q x).1) hb).trans h
      · simp [blownGradient, ← h0]
      · simp [blownGradient, hr, hμ]
  · simp only [h0.ne', false_and, false_or, h0, true_and]
    exact FurtherProofs.MonopoleKnot.blownGradient_eq_zero_iff h0.ne' hc.1.2

end MonopoleFloer
