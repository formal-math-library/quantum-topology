/-
Framings that are standard at infinity, read on the outside of a ball.
-/
import Canon.Manifold.Propagator
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# Standard outside a ball

A parametrisation `e` of a neighbourhood of the point at infinity identifies the outside of the
unit ball of `ℝ³` with a punctured neighbourhood, by `φ x = e (x / ‖x‖²)`.  A framing is standard
at infinity within radius `r` exactly when the differential of `φ` sends the standard frame of
`ℝ³` to it outside the closed ball of radius `1 / r`.

## Main results

* `Manifold.isStandardAtInfinity_iff_outside_ball`: the criterion.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M} {e : EuclideanSpace ℝ (Fin 3) → M} {r : ℝ}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- The differential of the identification of the outside of the ball with the end. -/
theorem IsEndParametrisation.mfderiv_comp_inversion (he : IsEndParametrisation o e)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : 1 < ‖x‖) (v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡 3) (e ∘ EuclideanGeometry.inversion 0 1) x v =
      mfderiv (𝓡 3) (𝓡 3) e (EuclideanGeometry.inversion 0 1 x)
        (fderiv ℝ (EuclideanGeometry.inversion 0 1) x v) := by
  have hx0 : x ≠ 0 := norm_pos_iff.1 (one_pos.trans hx)
  have hw : EuclideanGeometry.inversion 0 1 x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [Metric.mem_ball, EuclideanGeometry.dist_inversion_center, dist_zero_right, one_pow]
    exact (div_lt_one (one_pos.trans hx)).2 hx
  rw [mfderiv_comp x ((he.1 ⟨_, hw⟩).contMDiffAt.mdifferentiableAt (by simp))
    (EuclideanGeometry.hasFDerivAt_inversion hx0).differentiableAt.mdifferentiableAt,
    mfderiv_eq_fderiv]
  rfl

/-- A framing is standard at infinity within radius `r` exactly when it is a smooth positive
framing of the complement of the point at infinity and is, outside the closed ball of radius
`1 / r`, the image of the standard frame of `ℝ³` under the identification
`x ↦ e (x / ‖x‖²)` of the outside of the ball with a neighbourhood of that point. -/
theorem isStandardAtInfinity_iff_outside_ball :
    IsStandardAtInfinity o e r τ ↔ IsEndParametrisation o e ∧ 0 < r ∧ r ≤ 1 ∧
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
        (fun i p => τ p (EuclideanSpace.single i 1)) {e 0}ᶜ ∧
      (∀ p, p ≠ e 0 → _root_.Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))
        (τ p) ((Orientation.euclidean 3).toFun 0) = o.toFun p) ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), 1 / r < ‖x‖ → ∀ v : EuclideanSpace ℝ (Fin 3),
        τ ((e ∘ EuclideanGeometry.inversion 0 1) x) v =
          mfderiv (𝓡 3) (𝓡 3) (e ∘ EuclideanGeometry.inversion 0 1) x v := by
  refine and_congr_right fun he => and_congr_right fun hr => and_congr_right fun hr1 =>
    and_congr_right fun _ => and_congr_right fun _ => ⟨fun h x hx v => ?_, fun h w hw hwr v => ?_⟩
  · have hx1 : 1 < ‖x‖ := ((one_le_div hr).2 hr1).trans_lt hx
    have h0 : x ≠ 0 := norm_pos_iff.1 (one_pos.trans hx1)
    rw [he.mfderiv_comp_inversion hx1, Function.comp_apply,
      h _ ((EuclideanGeometry.inversion_eq_center one_ne_zero).not.2 h0) ?_ v,
      EuclideanGeometry.inversion_inversion _ one_ne_zero]
    rw [← dist_zero_right, EuclideanGeometry.dist_inversion_center, dist_zero_right, one_pow]
    exact (div_lt_comm₀ hr (one_pos.trans hx1)).1 hx
  · have hx : 1 / r < ‖EuclideanGeometry.inversion 0 1 w‖ := by
      rw [← dist_zero_right, EuclideanGeometry.dist_inversion_center, dist_zero_right, one_pow]
      exact one_div_lt_one_div_of_lt (norm_pos_iff.2 hw) hwr
    have := h _ hx v
    rwa [he.mfderiv_comp_inversion (((one_le_div hr).2 hr1).trans_lt hx), Function.comp_apply,
      EuclideanGeometry.inversion_inversion _ one_ne_zero] at this

end Manifold
