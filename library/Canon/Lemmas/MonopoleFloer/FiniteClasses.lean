/-
There are finitely many irreducible classes of critical points.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.FiniteClasses

/-!
# Irreducible classes

The rate of an irreducible critical point is zero, so there are finitely many irreducible classes.

## Main results

* `MonopoleFloer.finite_irreducibleClasses`: the irreducible classes are finitely many.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- If all critical points are non-degenerate, there are finitely many irreducible classes. -/
theorem finite_irreducibleClasses
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (hc : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) :
    (irreducibleClasses he u q).Finite := by
  refine (finite_criticalClass hu hu0 hq hc 0).subset ?_
  rintro x ⟨c, h, hr⟩
  refine ⟨c, h, ?_⟩
  rw [(mul_eq_zero.1 (congrArg (fun v => v.2.1) h.1.2)).resolve_right hr.ne', abs_zero]

end MonopoleFloer

end
