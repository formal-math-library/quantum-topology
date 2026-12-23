/-
Changes of height which carry two standard intervals onto two given ones.
-/
import Canon.Lemmas.Tangle.TensorIsotopy

/-!
# Heights of a puncture ball

An increasing diffeomorphism of the line may carry the intervals of radius `1/4` around `±1`
linearly onto two given disjoint intervals and `[-3, 3]` into a given larger one.

## Main statement

* `Skein.RogerYang.Merge.exists_heightScale`.
-/

open scoped ContDiff
open Set

namespace Skein.RogerYang.Merge

/-- An affine map of positive slope is an increasing diffeomorphism. -/
theorem isIncrDiffeo_affine {s : ℝ} (hs : 0 < s) (y x : ℝ) :
    TangleB.IsIncrDiffeo fun t => y + s * (t - x) :=
  ⟨by fun_prop,
    fun t => by
      rw [show deriv (fun t => y + s * (t - x)) t = s * 1 from
        ((((hasDerivAt_id t).sub_const x).const_mul s).const_add y).deriv]
      linarith,
    fun z => ⟨x + (z - y) / s, by field_simp; ring⟩⟩

/-- **Heights of a puncture ball.** -/
theorem exists_heightScale {m₁ w₁ m₂ w₂ lo hi : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hlo : lo < m₂ - w₂) (hmid : m₂ + w₂ < m₁ - w₁) (hhi : m₁ + w₁ < hi) :
    ∃ h : ℝ → ℝ, TangleB.IsIncrDiffeo h ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, h (1 + s / 4) = m₁ + w₁ * s) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, h (-1 + s / 4) = m₂ + w₂ * s) ∧
      ∀ z ∈ Icc (-3 : ℝ) 3, h z ∈ Icc lo hi := by
  obtain ⟨g₁, hg₁, hg₁l, hg₁r⟩ := (isIncrDiffeo_affine one_pos lo (-3)).exists_glue
    (isIncrDiffeo_affine (mul_pos (by norm_num : (0 : ℝ) < 4) hw₂) m₂ (-1))
    (a := -3) (b := -(5 / 4)) (by norm_num) (by linarith)
  obtain ⟨g₂, hg₂, hg₂l, hg₂r⟩ := hg₁.exists_glue
    (isIncrDiffeo_affine (mul_pos (by norm_num : (0 : ℝ) < 4) hw₁) m₁ 1)
    (a := -(3 / 4)) (b := 3 / 4) (by norm_num) (by rw [hg₁r _ (by norm_num)]; linarith)
  obtain ⟨h, hh, hl, hr⟩ := hg₂.exists_glue (isIncrDiffeo_affine one_pos hi 3)
    (a := 5 / 4) (b := 3) (by norm_num) (by rw [hg₂r _ (by norm_num)]; linarith)
  have hmono := (strictMono_of_deriv_pos hh.deriv_pos).monotone
  have h₁ : ∀ s ∈ Icc (-1 : ℝ) 1, h (1 + s / 4) = m₁ + w₁ * s := fun s hs => by
    rw [hl _ (by linarith [hs.2]), hg₂r _ (by linarith [hs.1])]
    ring
  have h₂ : ∀ s ∈ Icc (-1 : ℝ) 1, h (-1 + s / 4) = m₂ + w₂ * s := fun s hs => by
    rw [hl _ (by linarith [hs.2]), hg₂l _ (by linarith [hs.2]), hg₁r _ (by linarith [hs.1])]
    ring
  refine ⟨h, hh, h₁, h₂, fun z hz => ⟨?_, (hmono hz.2).trans (hr 3 le_rfl ▸ ?_)⟩⟩
  · refine le_trans (le_of_eq ?_) (hmono hz.1)
    rw [hl _ (by norm_num), hg₂l _ (by norm_num), hg₁l _ le_rfl]
    simp
  · simp

end Skein.RogerYang.Merge
