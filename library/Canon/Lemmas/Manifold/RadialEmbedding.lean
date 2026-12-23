/-
Radial maps that are injective immersions.
-/
import Canon.Lemmas.Manifold.ConnectedSum.Radial
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Radial embeddings

The radial map `x ↦ a (‖x‖²) • x` of an inner product space multiplies the square `t` of the norm
by `a t ^ 2`.  If the factor is positive and `t * a t ^ 2` has positive derivative for `t > 0`, then
the map is injective with injective differential.

## Main results

* `Manifold.injective_radialMap`, `Manifold.injective_fderiv_radialMap`.
-/

open Set Function
open scoped ContDiff RealInnerProductSpace

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a : ℝ → ℝ}

/-- A radial map with positive factor that increases the norm strictly is injective. -/
theorem injective_radialMap (h0 : ∀ t, 0 ≤ t → 0 < a t)
    (hm : StrictMonoOn (fun t => t * a t ^ 2) (Ici 0)) :
    Injective (radialMap (E := E) a) := by
  intro x y e
  have h1 : ‖x‖ ^ 2 = ‖y‖ ^ 2 := hm.injOn (sq_nonneg ‖x‖) (sq_nonneg ‖y‖) <| by
    show ‖x‖ ^ 2 * a (‖x‖ ^ 2) ^ 2 = ‖y‖ ^ 2 * a (‖y‖ ^ 2) ^ 2
    rw [mul_comm, ← norm_radialMap_sq, e, norm_radialMap_sq, mul_comm]
  rw [radialMap, radialMap, h1] at e
  exact smul_right_injective E (h0 _ (sq_nonneg ‖y‖)).ne' e

/-- A radial map with positive factor that increases the norm with positive derivative has
injective differential. -/
theorem injective_fderiv_radialMap {x : E} {d : ℝ} (h0 : 0 < a (‖x‖ ^ 2))
    (hd : HasDerivAt a d (‖x‖ ^ 2)) (hp : 0 < a (‖x‖ ^ 2) + 2 * ‖x‖ ^ 2 * d) :
    Injective (fderiv ℝ (radialMap (E := E) a) x) := by
  have h1 : HasFDerivAt (radialMap (E := E) a) _ x :=
    (hd.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt).smul (hasFDerivAt_id x)
  rw [h1.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h2 : a (‖x‖ ^ 2) • v + (d * (2 * ⟪x, v⟫)) • x = 0 := by simpa using hv
  have h3 := congrArg (fun w => ⟪x, w⟫) h2
  simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, inner_zero_right] at h3
  have h4 : ⟪x, v⟫ = 0 := by
    refine (mul_eq_zero.1 (?_ : (a (‖x‖ ^ 2) + 2 * ‖x‖ ^ 2 * d) * ⟪x, v⟫ = 0)).resolve_left hp.ne'
    linarith
  rw [h4, mul_zero, mul_zero, zero_smul, add_zero] at h2
  exact (smul_eq_zero.1 h2).resolve_left h0.ne'

end Manifold
