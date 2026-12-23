/-
Moving the levels of a system of discs.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.DiscSystem
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Field

/-!
# Levels of bands

A system of discs may be read on other levels of its bands, and a homeomorphism of the levels that
fixes the high ones moves the space along the bands, keeping every colour of the boundary.

## Main definitions and results

* `LowDimensionalTopology.DiscSystem.reparam`.
* `LowDimensionalTopology.DiscSystem.exists_homeomorph_levels`.
* `LowDimensionalTopology.exists_levelShrink`, `LowDimensionalTopology.exists_levelRange`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Topology Function Filter
open Canon (manifoldBoundary)

noncomputable section

namespace LowDimensionalTopology

open CylinderPush (Disc)

/-- A homeomorphism of the line that carries `[-1, 1]` to `[-δ, δ]` and fixes what is beyond two. -/
theorem exists_levelShrink {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    ∃ g : ℝ ≃ₜ ℝ, (∀ t, 2 ≤ |t| → g t = t) ∧ StrictMono g ∧ g 1 = δ ∧ g (-1) = -δ := by
  let f : ℝ → ℝ := fun t => max (min (δ * t) (max t ((2 - δ) * t + 2 - 2 * δ)))
    (min t ((2 - δ) * t - 2 + 2 * δ))
  have hlin : ∀ a b : ℝ, 0 < a → StrictMono fun t : ℝ => a * t + b := fun a b ha x y h => by
    nlinarith
  have hmono : StrictMono f := fun x y h => by
    have h2 := hlin (2 - δ) (2 - 2 * δ) (by linarith) h
    have h3 := hlin (2 - δ) (-2 + 2 * δ) (by linarith) h
    exact max_lt_max (min_lt_min (mul_lt_mul_of_pos_left h h0) (max_lt_max h (by linarith)))
      (min_lt_min h (by linarith))
  have hfix : ∀ t, 2 ≤ |t| → f t = t := fun t ht => by
    simp only [f]
    rcases le_abs.1 ht with ht | ht
    · rw [min_eq_left (le_max_of_le_left (by nlinarith : δ * t ≤ t)),
        min_eq_left (by nlinarith), max_eq_right (by nlinarith)]
    · rw [max_eq_left (b := (2 - δ) * t + 2 - 2 * δ) (by nlinarith),
        min_eq_right (by nlinarith : t ≤ δ * t), max_eq_left (min_le_left _ _)]
  have hc : Continuous f := by fun_prop
  have hsurj : Surjective f := hc.surjective
    (tendsto_id.congr' (by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
      exact (hfix t (ht.trans (le_abs_self t))).symm))
    (tendsto_id.congr' (by
      filter_upwards [eventually_le_atBot (-2 : ℝ)] with t ht
      exact (hfix t (le_abs.2 (Or.inr (by linarith)))).symm))
  refine ⟨(StrictMono.orderIsoOfSurjective f hmono hsurj).toHomeomorph, hfix, hmono, ?_, ?_⟩
  · show f 1 = δ
    simp only [f]
    rw [min_eq_left (le_max_of_le_left (by linarith)), min_eq_right (by linarith),
      max_eq_left (by linarith), mul_one]
  · show f (-1) = -δ
    simp only [f]
    rw [min_eq_left (le_max_of_le_right (by linarith)), min_eq_right (by linarith),
      max_eq_left (by linarith)]
    ring

/-- An increasing open embedding of the line into `(-r, r)` that fixes `1` and `-1`. -/
theorem exists_levelRange {r : ℝ} (hr : 1 < r) :
    ∃ h : ℝ → ℝ, IsOpenEmbedding h ∧ StrictMono h ∧ (∀ t, |h t| < r) ∧ h 1 = 1 ∧ h (-1) = -1 ∧
      h 0 = 0 := by
  have hk : 0 < (r - 1)⁻¹ := inv_pos.2 (by linarith)
  let h : ℝ → ℝ := fun t => r * ((orderIsoIooNegOneOne ℝ ((r - 1)⁻¹ * t) : ℝ))
  have hval : ∀ x : ℝ, (orderIsoIooNegOneOne ℝ x : ℝ) = x / (1 + |x|) := fun x => by
    rw [orderIsoIooNegOneOne]
    rfl
  refine ⟨h, ?_, fun x y hxy => ?_, fun t => ?_, ?_, ?_, ?_⟩
  · exact (Homeomorph.mulLeft₀ r (by linarith)).isOpenEmbedding.comp
      (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
        ((orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding.comp
          (Homeomorph.mulLeft₀ (r - 1)⁻¹ hk.ne').isOpenEmbedding))
  · exact mul_lt_mul_of_pos_left ((orderIsoIooNegOneOne ℝ).strictMono
      (mul_lt_mul_of_pos_left hxy hk)) (by linarith)
  · show |r * _| < r
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < r)]
    exact mul_lt_of_lt_one_right (by linarith) (abs_lt.2 (orderIsoIooNegOneOne ℝ _).2)
  all_goals simp only [h, hval, mul_one, mul_zero, mul_neg, abs_zero, zero_div, abs_neg,
    abs_of_pos hk]
  · field_simp [(by linarith : r - 1 ≠ 0), (by linarith : r ≠ 0)]
    ring
  · field_simp [(by linarith : r - 1 ≠ 0), (by linarith : r ≠ 0)]
    ring

/-- An increasing map of the levels with symmetric values at one keeps the height one. -/
theorem abs_lt_iff_of_strictMono {h : ℝ → ℝ} (hm : StrictMono h) {δ : ℝ} (h1 : h 1 = δ)
    (h2 : h (-1) = -δ) (t : ℝ) :
    (|h t| < δ ↔ |t| < 1) ∧ (|h t| ≤ δ ↔ |t| ≤ 1) := by
  rw [abs_lt, abs_lt, abs_le, abs_le, ← h2, ← h1]
  exact ⟨and_congr hm.lt_iff_lt hm.lt_iff_lt, and_congr hm.le_iff_le hm.le_iff_le⟩

variable {X : Type} [TopologicalSpace X]

namespace DiscSystem

variable (D : DiscSystem X)

/-- The system on other levels of its bands. -/
def reparam (h : ℝ → ℝ) (hh : IsOpenEmbedding h) : DiscSystem X where
  num := D.num
  band p := D.band (p.1, p.2.1, h p.2.2)
  isOpenEmbedding := D.isOpenEmbedding.comp
    (IsOpenEmbedding.id.prodMap (IsOpenEmbedding.id.prodMap hh))
  band_mem_boundary _ := D.band_mem_boundary _

/-- **A homeomorphism of the levels moves the space along the bands.** -/
theorem exists_homeomorph_levels [T2Space X] (g : ℝ ≃ₜ ℝ) {R : ℝ}
    (hg : ∀ t, R ≤ |t| → g t = t) :
    ∃ Φ : X ≃ₜ X, (∀ p, Φ (D.band p) = D.band (p.1, p.2.1, g p.2.2)) ∧
      ∀ x ∉ range D.band, Φ x = x := by
  classical
  let f : (ℝ ≃ₜ ℝ) → X → X := fun g => Function.extend D.band
    (fun p => D.band (p.1, p.2.1, g p.2.2)) id
  have hon : ∀ (g : ℝ ≃ₜ ℝ) p, f g (D.band p) = D.band (p.1, p.2.1, g p.2.2) := fun g p =>
    D.isOpenEmbedding.injective.extend_apply _ _ p
  have hoff : ∀ (g : ℝ ≃ₜ ℝ), ∀ x ∉ range D.band, f g x = x := fun g x hx =>
    Function.extend_apply' _ _ _ hx
  have hinv : ∀ (g : ℝ ≃ₜ ℝ) x, f g.symm (f g x) = x := fun g x => by
    by_cases hx : x ∈ range D.band
    · obtain ⟨p, rfl⟩ := hx
      rw [hon, hon, g.symm_apply_apply]
    · rw [hoff g x hx, hoff g.symm x hx]
  have hcont : ∀ g : ℝ ≃ₜ ℝ, (∀ t, R ≤ |t| → g t = t) → Continuous (f g) := fun g hg => by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ range D.band
    · obtain ⟨p, rfl⟩ := hx
      refine D.isOpenEmbedding.continuousAt_iff.1 ?_
      rw [funext (hon g) (f := f g ∘ D.band)]
      exact (D.isOpenEmbedding.continuous.comp (by fun_prop)).continuousAt
    · have hK := (D.isCompact_band_image (isCompact_Icc (a := -R) (b := R))).isClosed
      refine ContinuousAt.congr continuousAt_id ?_
      filter_upwards [hK.isOpen_compl.mem_nhds fun h => hx (image_subset_range _ _ h)] with y hy
      by_cases hy' : y ∈ range D.band
      · obtain ⟨p, rfl⟩ := hy'
        rw [id, hon, hg _ (le_of_not_gt fun h => hy ⟨p, abs_le.1 h.le, rfl⟩)]
      · exact (hoff g y hy').symm
  have hg' : ∀ t, R ≤ |t| → g.symm t = t := fun t ht => g.symm_apply_eq.2 (hg t ht).symm
  exact ⟨⟨⟨f g, f g.symm, hinv g, fun x => by simpa using hinv g.symm x⟩, hcont g hg,
    hcont g.symm hg'⟩, hon g, hoff g⟩

/-- A move along the bands keeps the colours. -/
theorem mem_iff_of_levels {ι : Type*} [Finite ι] {col : ι → Set X} (hc : IsBoundaryColouring col)
    {g : ℝ → ℝ} {Φ : X ≃ₜ X} (hΦ : ∀ p, Φ (D.band p) = D.band (p.1, p.2.1, g p.2.2))
    (hoff : ∀ x ∉ range D.band, Φ x = x) (j : ι) (x : X) : Φ x ∈ col j ↔ x ∈ col j := by
  by_cases hx : x ∈ range D.band
  · obtain ⟨p, rfl⟩ := hx
    rw [hΦ]
    by_cases hp : ‖(p.2.1 : ℂ)‖ = 1
    · rw [D.band_mem_iff hc hp, D.band_mem_iff hc (p := (p.1, p.2.1, g p.2.2)) hp]
    · exact iff_of_false
        (fun h => hp ((D.band_mem_boundary (p.1, p.2.1, g p.2.2)).1
          (hc.iUnion_eq.le (mem_iUnion.2 ⟨j, h⟩))))
        fun h => hp ((D.band_mem_boundary p).1 (hc.iUnion_eq.le (mem_iUnion.2 ⟨j, h⟩)))
  · rw [hoff x hx]

end DiscSystem

end LowDimensionalTopology

end
