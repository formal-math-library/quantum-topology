/-
Outward vectors of a half-space manifold told by a minimum on the boundary.
-/
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Manifold.OutwardMinimum

/-!
# Outward vectors told by the differential of a boundary minimum

If a function on a manifold modelled on a half-space has its least value at a boundary point and
non-zero differential there, the outward vectors at the point are exactly those in whose
direction it decreases strictly.

## Main results

* `Manifold.isOutwardPointing_iff_mfderiv_neg`
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Manifold

variable {m : ℕ} [NeZero m] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace m) W]

/-- At a boundary minimum with non-zero differential the outward vectors are those of negative
derivative. -/
theorem isOutwardPointing_iff_mfderiv_neg {f : W → ℝ} {p : W}
    (hb : (𝓡∂ m).IsBoundaryPoint p) (hf : MDifferentiableAt (𝓡∂ m) 𝓘(ℝ, ℝ) f p)
    (hmin : ∀ x, f p ≤ f x) (hne : mfderiv (𝓡∂ m) 𝓘(ℝ, ℝ) f p ≠ 0)
    (v : TangentSpace (𝓡∂ m) p) :
    IsOutwardPointing (𝓡∂ m) p v ↔ @id ℝ (mfderiv (𝓡∂ m) 𝓘(ℝ, ℝ) f p v) < 0 := by
  refine ⟨fun hv => hv.mfderiv_neg hf hmin hne, fun h => ?_⟩
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := mfderiv (𝓡∂ m) 𝓘(ℝ, ℝ) f p
  change L v < 0 at h
  have key : ∀ w : EuclideanSpace ℝ (Fin m), w 0 < 0 → L w < 0 := fun w hw =>
    IsOutwardPointing.mfderiv_neg hf hmin hne
      ((isOutwardPointing_iff_apply_zero_neg p w).2 ⟨hb, hw⟩)
  let w : EuclideanSpace ℝ (Fin m) := v
  change L w < 0 at h
  refine (isOutwardPointing_iff_apply_zero_neg p w).2 ⟨hb, ?_⟩
  rcases lt_trichotomy (w 0) 0 with hw | hw | hw
  · exact hw
  · exfalso
    let u : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single 0 (-1 : ℝ)
    have hu : L u < 0 := key u (by simp [u])
    set c := L u / L w
    have hc : 0 < c := div_pos_of_neg_of_neg hu h
    have h2 := key (u - c • w) (by simp [u, hw])
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ h.ne, sub_self] at h2
    exact lt_irrefl _ h2
  · have h2 := key (-w) (by simpa using hw)
    rw [map_neg] at h2
    linarith

end Manifold
