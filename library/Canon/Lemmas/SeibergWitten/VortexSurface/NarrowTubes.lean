/-
Narrow tubes about holomorphic curves.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalDiscs
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallNormalDiscs

/-!
# Narrow tubes about a curve

## Main results

* `SeibergWitten.VortexSurface.IsCurveSetting.mono`: the tube about a curve may be smaller.
* `SeibergWitten.VortexSurface.IsCurveSetting.exists_forall_mem`: the part of a small tube over a
  compact set is near this set.
-/

open Manifold SeibergWitten.LargeField Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- A smaller tube. -/
theorem IsCurveSetting.mono (h : IsCurveSetting he u v Ω σ P B d foot R) {d' : ℝ} (h0 : 0 < d')
    (hd : d' ≤ d) : IsCurveSetting he u v Ω σ P B d' foot R :=
  { h with
    isRetraction := h.isRetraction.mono h0 hd
    exists_norm_le := h.exists_norm_le.imp fun _ hC t y hy => hC t y (hy.trans_le hd) }

/-- **In a small tube** the points over a compact set are near this set. -/
theorem IsCurveSetting.exists_forall_mem [T2Space Y] [CompactSpace Y]
    (h : IsCurveSetting he u v Ω σ P B d foot R) (hσ : IsTransverseSection he u v σ) {S O : Set Y}
    (hS : IsClosed S) (hO : IsOpen O) (hSO : S ⊆ O) : ∃ d' ∈ Ioc 0 d, ∀ t y, ‖σ t y‖ < d' →
      (foot (t, y)).2 ∈ S → y ∈ O := by
  obtain ⟨f, hf, -, hf0, hf1⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed (𝓡 3) (n := ⊤)
    hO.isClosed_compl hS (disjoint_compl_left_iff_subset.2 hSO)
  obtain ⟨C, hC⟩ := h.exists_abs_sub_foot_le hσ (hasBoundedDerivs_const he hf)
  have hd := h.isRetraction.pos
  refine ⟨min d (|C| + 1)⁻¹, ⟨by positivity, min_le_left _ _⟩, fun t y hy hS => ?_⟩
  by_contra hyO
  have h1 := hC t y (hy.trans_le (min_le_left _ _))
  rw [(hf0 y).1 hyO, (hf1 _).1 hS, zero_sub, abs_neg, abs_one] at h1
  have h2 : (|C| + 1) * ‖σ t y‖ < 1 := by
    have h2 := mul_lt_mul_of_pos_left (hy.trans_le (min_le_right _ _)) (by positivity : 0 < |C| + 1)
    rwa [mul_inv_cancel₀ (by positivity)] at h2
  nlinarith [le_abs_self C, norm_nonneg (σ t y)]

end SeibergWitten.VortexSurface
