import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.CuspCover

/-!
# Compact sets and the high parts of cusps

In a cusp cover the translates of a compact set reach only bounded heights, and the points that no
element takes above given heights form a set compact modulo the group.

## Main results

* `Canon.CuspCover.exists_height_le`
* `Canon.CuspCover.exists_isCompact_or_high`
-/

noncomputable section

open Set Metric

namespace Canon.CuspCover

open UpperHalfSpace3

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {ι : Type*}

/-- The translates of a compact set have bounded heights in each cusp. -/
theorem exists_height_le (C : CuspCover Γ ι) (i : ι) {K : Set UpperHalfSpace3} (hK : IsCompact K) :
    ∃ B : ℝ, ∀ γ : Γ, ∀ x ∈ K, ((C.frame i)⁻¹ • γ • x).height ≤ B := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall default
  set y : UpperHalfSpace3 := default
  obtain ⟨B, hB⟩ : ∃ B, ∀ γ : Γ, ((C.frame i)⁻¹ • γ • y).height ≤ B := by
    by_cases hy : ∃ γ₀ : Γ, C.height i < ((C.frame i)⁻¹ • γ₀ • y).height
    · obtain ⟨γ₀, hy⟩ := hy
      refine ⟨((C.frame i)⁻¹ • γ₀ • y).height, fun γ => ?_⟩
      by_cases hγ : C.height i < ((C.frame i)⁻¹ • γ • y).height
      · obtain ⟨-, m, n, rfl⟩ := C.eq_translation_mul_of_mem hy hγ
        rw [mul_smul, C.height_translation_smul]
      · exact (not_lt.1 hγ).trans hy.le
    · push Not at hy
      exact ⟨C.height i, hy⟩
  refine ⟨Real.exp r * B, fun γ x hx => ?_⟩
  refine (height_le_exp_dist ((C.frame i)⁻¹ • γ • y) _).trans ?_
  rw [dist_smul, show dist (γ • y) (γ • x) = dist x y from (γ.1.dist_eq y x).trans (dist_comm y x)]
  exact mul_le_mul (Real.exp_le_exp.2 (hr hx)) (hB γ)
    (UpperHalfSpace3.height_pos _).le (Real.exp_pos r).le

/-- Some element takes each point into a compact set or higher than `T` in some cusp. -/
theorem exists_isCompact_or_high (C : CuspCover Γ ι) [Finite ι] (T : ℝ) :
    ∃ K : Set UpperHalfSpace3, IsCompact K ∧
      ∀ x, ∃ γ : Γ, γ • x ∈ K ∨ ∃ i, T < ((C.frame i)⁻¹ • γ • x).height := by
  let f : ι → ℝ × ℝ × ℝ → UpperHalfSpace3 := fun i v =>
    C.frame i • ⟨v.1 * C.first i + v.2.1 * C.second i, max v.2.2 (C.height i),
      lt_max_of_lt_right (C.height_pos i)⟩
  have hf : ∀ i, Continuous (f i) := fun i =>
    (continuous_const_smul _).comp (continuous_mk (by fun_prop) (by fun_prop) _)
  refine ⟨C.core ∪ ⋃ i, f i '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc (C.height i) T),
    C.isCompact_core.union (isCompact_iUnion fun i =>
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image (hf i)), fun x => ?_⟩
  obtain ⟨γ, hγ | ⟨i, hi⟩⟩ := C.exists_smul_mem x
  · exact ⟨γ, .inl (.inl hγ)⟩
  rcases lt_or_ge T ((C.frame i)⁻¹ • γ • x).height with hT | hT
  · exact ⟨γ, .inr ⟨i, hT⟩⟩
  obtain ⟨c, hc⟩ := C.exists_coordinates i ((C.frame i)⁻¹ • γ • x).base
  refine ⟨C.translation i (-⌊c.1⌋) (-⌊c.2⌋) * γ, .inl (.inr (mem_iUnion.2 ⟨i,
    (Int.fract c.1, Int.fract c.2, ((C.frame i)⁻¹ • γ • x).height),
    ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hi.le, hT⟩, ?_⟩))⟩
  refine MulAction.injective (C.frame i)⁻¹ ?_
  simp only [f, mul_smul, C.inv_smul_translation_smul, inv_smul_smul]
  ext1
  · rw [translationMatrix_smul_base, hc, ← Int.self_sub_floor, ← Int.self_sub_floor]
    push_cast
    ring
  · rw [translationMatrix_smul_height]
    exact max_eq_left hi.le

end Canon.CuspCover

end
