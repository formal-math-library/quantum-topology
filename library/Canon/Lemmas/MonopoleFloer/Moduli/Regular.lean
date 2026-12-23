/-
Regular trajectories in the boundary of the blow-up are regular inside the boundary.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.Dimension

/-!
# Regularity inside the boundary of the blow-up

Along a trajectory in the boundary of the blow-up the linearised flow splits, so that the part of a
solution tangent to the boundary is a solution too.  For a regular perturbation such a trajectory is
thus a regular point of the reducible part of its moduli space.

## Main result

* `MonopoleFloer.IsAdmissiblePerturbation.isRegularWithin_boundaryVariations`
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {γ : ℝ → BlownUp Y}

/-- If the linearised equation can be solved in the blow-up, then it can be solved in its
boundary. -/
theorem IsSplitAlong.isRegularWithin_boundaryVariations (h : IsSplitAlong he u q γ)
    (hr : IsRegularWithin he u q univ γ) : IsRegularWithin he u q boundaryVariations γ := by
  intro w hw0 hw hwR
  obtain ⟨v, -, hv, hvw⟩ := hr w (mem_univ w) hw hwR
  refine ⟨boundaryPart v, fun _ => rfl, (isDecaying_iff.1 hv).1, funext fun t => ?_⟩
  have h1 := h.linearisedFlow_eq hv.1.2 t
  rw [hvw] at h1
  have h2 : (linearisedFlow he u q γ (boundaryPart v) t).2.1 = 0 := by
    simp [linearisedFlow, tangentTimeDeriv, boundaryPart, hessian, blownGradient, BlownUp.move,
      h.radius_eq_zero]
  have h3 := congrArg (fun v : Tangent Y => v.1) h1
  have h4 := congrArg (fun v : Tangent Y => v.2.2) h1
  exact Prod.ext (by simpa using h3.symm) (Prod.ext (h2.trans (hw0 t).symm)
    (by simpa using h4.symm))

/-- **Trajectories in the boundary of the blow-up** are regular inside the boundary, for a regular
perturbation. -/
theorem IsAdmissiblePerturbation.isRegularWithin_boundaryVariations [T2Space Y] [CompactSpace Y]
    (ha : IsAdmissiblePerturbation he u q)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    {a b : CriticalClass he u q} (hγ : IsTrajectory he u q a b γ) (h0 : ∀ t, (γ t).radius = 0) :
    IsRegularWithin he u q boundaryVariations γ := by
  have h := ha.2.1 a b γ hγ
  by_cases hab : a ∈ stableClasses he u q ∧ b ∈ unstableClasses he u q
  · exact h.1 hab
  · exact (isSplitAlong_of_isTame hu hu0 hq hγ.1 h0).isRegularWithin_boundaryVariations (h.2 hab)

end MonopoleFloer
