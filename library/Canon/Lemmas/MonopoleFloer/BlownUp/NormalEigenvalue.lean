/-
The kinds of reducible critical points through the vector normal to the boundary.
-/
import Canon.Lemmas.Manifold.FrameHodge.SupBound
import Canon.Lemmas.MonopoleFloer.BlownUp.AdjointObstruction

/-!
# The normal vector at a reducible critical point

At a reducible critical point the vector normal to the boundary of the blow-up is an eigenvector of
the derivative of the vector field.  The point is boundary stable when its eigenvalue is positive,
so that it lies in the stable space `K⁺`, and boundary unstable when it is negative.

## Main results

* `MonopoleFloer.mem_stableClasses_iff_normal`: the boundary stable classes.
* `MonopoleFloer.mem_unstableClasses_iff_normal`: the boundary unstable classes.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {q : Field Y → Field Y} (hq : IsTame he u q)

include hu hu0 hq

/-- The normal vector is an eigenvector for the number `Λ`. -/
private theorem hessian_normal_eq_smul_iff {c : BlownUp Y} (hc : IsConfiguration e c)
    (hr : c.radius = 0) (μ : ℝ) :
    hessian he u q c (0, 1, 0) = μ • (0, 1, 0) ↔ μ = rate he u q c := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  rw [hessian_normal hu hu0 hq hc.1 hr]
  simp [Prod.ext_iff, eq_comm]

/-- **Boundary stable classes:** a class of critical points is boundary stable exactly when it
has a reducible member at which the vector normal to the boundary, the variation `(0, 1, 0)`, is an
eigenvector of the derivative of `V^σ + q^σ` with a positive eigenvalue. -/
theorem mem_stableClasses_iff_normal (a : CriticalClass he u q) :
    a ∈ stableClasses he u q ↔ ∃ c : BlownUp Y, a.IsRepresentedBy he u q c ∧ c.radius = 0 ∧
      ∃ μ : ℝ, 0 < μ ∧ hessian he u q c (0, 1, 0) = μ • (0, 1, 0) :=
  exists_congr fun c => and_congr_right fun hc => and_congr_right fun hr => by
    simp only [hessian_normal_eq_smul_iff hu hu0 hq hc.1.1 hr, exists_eq_right]

/-- **Boundary unstable classes:** a class of critical points is boundary unstable exactly when it
has a reducible member at which the vector normal to the boundary, the variation `(0, 1, 0)`, is an
eigenvector of the derivative of `V^σ + q^σ` with a negative eigenvalue. -/
theorem mem_unstableClasses_iff_normal (a : CriticalClass he u q) :
    a ∈ unstableClasses he u q ↔ ∃ c : BlownUp Y, a.IsRepresentedBy he u q c ∧ c.radius = 0 ∧
      ∃ μ : ℝ, μ < 0 ∧ hessian he u q c (0, 1, 0) = μ • (0, 1, 0) :=
  exists_congr fun c => and_congr_right fun hc => and_congr_right fun hr => by
    simp only [hessian_normal_eq_smul_iff hu hu0 hq hc.1.1 hr, exists_eq_right]

end MonopoleFloer
