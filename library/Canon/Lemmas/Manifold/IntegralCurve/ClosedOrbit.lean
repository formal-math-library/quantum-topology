/-
Closed integral curves as circles.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.IntegralCurve.Compact

/-!
# Closed orbits are circles

An integral curve that is not injective runs around a smooth circle without double points.

## Main result

* `Manifold.exists_circle_of_isMIntegralCurve`
-/

open Function
open scoped Manifold ContDiff Real

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

/-- An integral curve that is not injective runs around a circle, at a constant multiple of unit
speed. -/
theorem exists_circle_of_isMIntegralCurve {γ : ℝ → M} {v : (x : M) → TangentSpace I x}
    (hγ : IsMIntegralCurve γ v)
    (hv : ContMDiff I I.tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M))) (hv0 : v (γ 0) ≠ 0)
    (hinj : ¬ Injective γ) : ∃ (f : Circle → M) (a : ℝ), 0 < a ∧ ContMDiff (𝓡 1) I ∞ f ∧
      Injective f ∧ ∀ t, f (Circle.exp t) = γ (t * a) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨T, hT, hper⟩ := exists_pos_forall_eq_iff_of_isMIntegralCurve hγ (hv.of_le (by simp)) hv0
    hinj
  have ha : 0 < T / (2 * π) := by positivity
  have hT' : 2 * π * (T / (2 * π)) = T := mul_div_cancel₀ _ (by positivity)
  have hp : Periodic (fun t => γ (t * (T / (2 * π)))) (2 * π) := fun t =>
    (hper _ _).2 ⟨1, by rw [add_mul, hT']; ring⟩
  refine ⟨circleDescent fun t => γ (t * (T / (2 * π))), T / (2 * π), ha, contMDiff_circleDescent
    ((contMDiff_of_isMIntegralCurve (n := ⊤) hγ hv).comp
      (contDiff_id.mul contDiff_const).contMDiff) hp, injective_circleDescent fun s t h => ?_,
    circleDescent_exp hp⟩
  obtain ⟨k, hk⟩ := (hper _ _).1 h
  refine ⟨k, mul_right_cancel₀ ha.ne' ?_⟩
  rw [sub_mul, hk, mul_assoc, hT']

end Manifold
