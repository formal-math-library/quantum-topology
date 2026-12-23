/-
The part of a section which is the image of a function, for operators like the Hodge operator.
-/
import Canon.Lemmas.SpectralFlow.RegularScale.PartialInverse

/-!
# The exact part

Let `T` be a solvable operator and `π` a symmetric projection whose image is kept by `T²`, like the
projection to the functions for the operator `(f, a) ↦ (d* a, ∗ da + df)` on functions and
one-forms.  Every `v` is the sum of a vector whose image under `T` has no part in the image of `π`,
a co-closed one-form in the example, and of `-T w` for one `w` in the image of `π` which is
orthogonal to the kernel of `T`.  The map `κ` from `v` to `w` gains one order.

## Main results

* `SpectralFlow.SolvableOperator.exists_exactPart`: the map `κ`.
-/

open Module
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow.SolvableOperator

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  (hT : SolvableOperator T)

include hT

/-- A vector whose second image vanishes is in the kernel. -/
theorem apply_eq_zero_of_apply_apply {v : S} (h : T (T v) = 0) : T v = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℝ), hT.isSymmetric v (T v), h, inner_zero_right]

/-- **The exact part.** -/
theorem exists_exactPart {π : End ℝ S} (hs : ∀ v w, ⟪π v, w⟫ = ⟪v, π w⟫)
    (hi : ∀ v, π (π v) = π v) (h2 : ∀ v, π (T (T (π v))) = T (T (π v)))
    (hb : ∀ m, hT.IsScaleBounded m m π) : ∃ κ : End ℝ S, (∀ v, π (κ v) = κ v) ∧
      (∀ v z, T z = 0 → ⟪κ v, z⟫ = 0) ∧
      (∀ v, (∀ z, π z = z → T z = 0 → ⟪v, z⟫ = 0) → κ (T v) = -π v) ∧
      (∀ v, κ v = 0 → π (T v) = 0) ∧
      (∀ σ : End ℝ S, (∀ v w, ⟪σ v, w⟫ = ⟪v, σ w⟫) → (∀ v, T (σ v) = σ (T v)) →
        (∀ v, π (σ v) = 0) → ∀ v, κ (σ v) = 0) ∧
      ∀ m, hT.IsScaleBounded m (m + 1) κ := by
  obtain ⟨R, hR0, hR, hRz, hRb⟩ := hT.exists_partialInverse
  -- the projection keeps the square of the operator and its kernel
  have h3 (v : S) : π (T (T v)) = T (T (π v)) := by
    refine ext_inner_right ℝ fun w => ?_
    rw [hs, hT.isSymmetric, hT.isSymmetric, ← h2 w, ← hs, ← hT.isSymmetric, ← hT.isSymmetric, ← hs,
      h2]
  have hz {z : S} (h : T z = 0) : T (π z) = 0 := hT.apply_eq_zero_of_apply_apply (by
    rw [← h3, h, map_zero, map_zero])
  -- the inverse commutes with the operator
  have hRT (v : S) : T (R (T v)) = T v := hR _ fun z h => by
    rw [hT.isSymmetric, h, inner_zero_right]
  have hTR (v : S) : T (R v) = R (T v) := by
    have h4 : R v = R (R (T v)) := by
      rw [← sub_eq_zero, ← map_sub, hRz]
      rw [map_sub, hRT, sub_self]
    rw [h4, hR _ fun z => hR0 _ z]
  refine ⟨-(π ∘ₗ R), fun v => ?_, fun v z h => ?_, fun v hv => ?_, fun v hv => ?_,
    fun σ hσ hσT hσπ v => ?_, fun m => ?_⟩
  · simp [hi]
  · simp [hs, hR0 v _ (hz h)]
  · have h4 : T (v - R (T v)) = 0 := by rw [map_sub, hRT, sub_self]
    have h5 : π (v - R (T v)) = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ), hs, hi, inner_sub_left, hv _ (hi _) (hz h4),
        hR0 _ _ (hz h4), sub_zero]
    rw [map_sub, sub_eq_zero] at h5
    simp [h5]
  · have h4 : π (R v) = 0 := by simpa using hv
    rw [← hRT, ← hTR, h3, h4, map_zero, map_zero]
  · have hσz {z : S} (h : T z = 0) (w : S) : ⟪R (σ w) - σ (R w), z⟫ = 0 := by
      rw [inner_sub_left, hR0 _ _ h, hσ, hR0 _ _ (by rw [hσT, h, map_zero]), sub_zero]
    have h4 : T (T (R (σ v) - σ (R v))) = 0 := by
      rw [map_sub, hTR, hσT (R v), hTR, map_sub, hRT, hσT (R (T v)), hRT, hσT, sub_self]
    have h5 : R (σ v) = σ (R v) := sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1
      (hσz (hT.apply_eq_zero_of_apply_apply h4) v))
    simp [h5, hσπ]
  · obtain ⟨C, hC⟩ := (hb (m + 1)).comp (hRb m)
    exact ⟨C, fun v => by simpa using hC v⟩

end SpectralFlow.SolvableOperator
