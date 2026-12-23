/-
Squashing the line into an interval.
-/
import Canon.Lemmas.Skein.BallCompress

/-!
# Squashing the line into an interval

A smooth function with positive derivative carries the line into an open interval and fixes a
closed interval inside.

## Main results

* `Skein.Bigon.exists_compressIcc`: into the unit interval.
* `Skein.Bigon.exists_compressLineIcc`: into any open interval.
-/

open scoped ContDiff

open Set

noncomputable section

namespace Skein.Bigon

open Skein

/-- For `0 < a ≤ b < 1` some smooth function on the line with positive derivative and values in
the open interval `(0, 1)` is the identity on `[a, b]`. -/
theorem exists_compressIcc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ (∀ t, g t ∈ Ioo (0 : ℝ) 1) ∧
      ∀ t ∈ Icc a b, g t = t := by
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = min a (1 - b) := ⟨_, rfl⟩
  have hd0 : 0 < d := by
    rw [hd]
    exact lt_min ha (by linarith)
  have hda : d ≤ a := by
    rw [hd]
    exact min_le_left _ _
  have hdb : d ≤ 1 - b := by
    rw [hd]
    exact min_le_right _ _
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (b - a) / 6 + d / 12 := ⟨_, rfl⟩
  have hw0 : 0 < w := by
    rw [hw]
    have : 0 ≤ (b - a) / 6 := by linarith
    linarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = d / (8 * w) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    positivity
  have hεw : ε * w = d / 8 := by
    rw [hε, div_mul_eq_mul_div, mul_div_mul_right _ _ hw0.ne']
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (a + b) / 2 := ⟨_, rfl⟩
  have hder : ∀ t, HasDerivAt (fun t : ℝ => m + w * compressLine ε ((t - m) / w))
      (deriv (compressLine ε) ((t - m) / w)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => (t - m) / w) (1 / w) t := by
      simpa using ((hasDerivAt_id t).sub_const m).div_const w
    have h2 : HasDerivAt (compressLine ε) (deriv (compressLine ε) ((t - m) / w)) ((t - m) / w) :=
      ((contDiff_compressLine ε).differentiable (by simp) _).hasDerivAt
    have h3 := ((h2.comp t h1).const_mul w).const_add m
    exact h3.congr_deriv (by rw [mul_left_comm, mul_one_div_cancel hw0.ne', mul_one])
  refine ⟨fun t => m + w * compressLine ε ((t - m) / w), ?_, fun t => ?_, fun t => ?_,
    fun t ht => ?_⟩
  · exact contDiff_const.add (contDiff_const.mul ((contDiff_compressLine ε).comp
      ((contDiff_id.sub contDiff_const).div_const w)))
  · rw [(hder t).deriv]
    exact deriv_compressLine_pos hε0 _
  · have h1 := abs_lt.1 (abs_compressLine_lt hε0 ((t - m) / w))
    have h2 : w * (3 + ε) = (b - a) / 2 + 3 * d / 8 := by
      rw [mul_add, mul_comm w ε, hεw, hw]
      ring
    have h3 : w * compressLine ε ((t - m) / w) < w * (3 + ε) :=
      mul_lt_mul_of_pos_left h1.2 hw0
    have h4 : -(w * (3 + ε)) < w * compressLine ε ((t - m) / w) := by
      have h5 := mul_lt_mul_of_pos_left h1.1 hw0
      rwa [mul_neg] at h5
    constructor
    · show 0 < m + w * compressLine ε ((t - m) / w)
      linarith
    · show m + w * compressLine ε ((t - m) / w) < 1
      linarith
  · show m + w * compressLine ε ((t - m) / w) = t
    have h1 : |(t - m) / w| ≤ 3 := by
      rw [abs_div, abs_of_pos hw0, div_le_iff₀ hw0, abs_le]
      rw [hm, hw]
      constructor
      · linarith [ht.1]
      · linarith [ht.2]
    rw [compressLine_of_abs_le hε0 h1]
    field_simp
    ring

/-- An increasing map of the line into an interval that is the identity on a smaller one. -/
theorem exists_compressLineIcc {l lo hi r : ℝ} (h₁ : l < lo) (h₂ : lo ≤ hi) (h₃ : hi < r) :
    ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧ (∀ t, 0 < deriv p t) ∧ (∀ t, p t ∈ Ioo l r) ∧
      ∀ t ∈ Icc lo hi, p t = t := by
  have hd : 0 < r - l := by linarith
  obtain ⟨g, hg, hgd, hgm, hgid⟩ := exists_compressIcc
    (a := (lo - l) / (r - l)) (b := (hi - l) / (r - l)) (div_pos (by linarith) hd) (by gcongr)
    (by rw [div_lt_one hd]; linarith)
  have hder : ∀ t, HasDerivAt (fun t => l + (r - l) * g ((t - l) / (r - l)))
      (deriv g ((t - l) / (r - l))) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => (t - l) / (r - l)) (1 / (r - l)) t :=
      ((hasDerivAt_id t).sub_const l).div_const _
    exact ((((hg.differentiable (by simp) _).hasDerivAt.comp t h1).const_mul (r - l)).const_add
      l).congr_deriv (by field_simp)
  refine ⟨fun t => l + (r - l) * g ((t - l) / (r - l)), by fun_prop,
    fun t => by rw [(hder t).deriv]; exact hgd _, fun t => ?_, fun t ht => ?_⟩
  · obtain ⟨h4, h5⟩ := hgm ((t - l) / (r - l))
    constructor <;> nlinarith
  · dsimp only
    rw [hgid _ ⟨by gcongr; exact ht.1, by gcongr; exact ht.2⟩]
    field_simp
    ring

end Skein.Bigon
