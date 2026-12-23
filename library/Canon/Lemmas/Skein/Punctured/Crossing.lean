/-
Two paths that cross a rectangle in different directions meet.
-/
import Canon.Lemmas.Brouwer.FixedPoint

/-!
# Crossing paths in the plane

A path from left to right and a path from bottom to top of a rectangle have a common point. This
follows from the fixed point theorem of Brouwer.

## Main results

* `Skein.Punctured.exists_eq_of_crossing`: the two paths have a common point.
-/

namespace Skein.Punctured

open Set

/-- **Crossing paths.**  Let `p` and `q` be paths in the plane such that every point of `q` lies
between the end points of `p` in its first coordinate, and every point of `p` lies between the
end points of `q` in its second coordinate.  Then `p` and `q` have a common point. -/
theorem exists_eq_of_crossing {p q : ℝ → ℝ × ℝ} (hp : ContinuousOn p (Icc 0 1))
    (hq : ContinuousOn q (Icc 0 1))
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, (p 0).1 ≤ (q t).1 ∧ (q t).1 ≤ (p 1).1)
    (h2 : ∀ s ∈ Icc (0 : ℝ) 1, (q 0).2 ≤ (p s).2 ∧ (p s).2 ≤ (q 1).2) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, p s = q t := by
  by_contra hne
  push Not at hne
  -- the parameters of a point of the plane, clamped to the unit interval
  set σ : ℂ → ℝ := fun z => max 0 (min (z.re + 1 / 2) 1) with hσ
  set τ : ℂ → ℝ := fun z => max 0 (min (z.im + 1 / 2) 1) with hτ
  have hσm : ∀ z, σ z ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hτm : ∀ z, τ z ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hσc : Continuous σ := by fun_prop
  have hτc : Continuous τ := by fun_prop
  have hpσ : Continuous fun z => p (σ z) := hp.comp_continuous hσc hσm
  have hqτ : Continuous fun z => q (τ z) := hq.comp_continuous hτc hτm
  set d₁ : ℂ → ℝ := fun z => (q (τ z)).1 - (p (σ z)).1 with hd₁
  set d₂ : ℂ → ℝ := fun z => (p (σ z)).2 - (q (τ z)).2 with hd₂
  have hd₁c : Continuous d₁ := hqτ.fst.sub hpσ.fst
  have hd₂c : Continuous d₂ := hpσ.snd.sub hqτ.snd
  set N : ℂ → ℝ := fun z => max |d₁ z| |d₂ z| with hN
  have hNc : Continuous N := hd₁c.abs.max hd₂c.abs
  have hNpos : ∀ z, 0 < N z := by
    intro z
    by_contra hz
    have h0 : N z = 0 := le_antisymm (not_lt.mp hz) (le_max_of_le_left (abs_nonneg _))
    have e1 : d₁ z = 0 := abs_eq_zero.mp
      (le_antisymm (h0 ▸ le_max_left _ _) (abs_nonneg _))
    have e2 : d₂ z = 0 := abs_eq_zero.mp
      (le_antisymm (h0 ▸ le_max_right _ _) (abs_nonneg _))
    exact hne _ (hσm z) _ (hτm z) (Prod.ext (by linarith) (by linarith))
  set f : ℂ → ℂ := fun z => ((d₁ z / (2 * N z) : ℝ) : ℂ) + ((d₂ z / (2 * N z) : ℝ) : ℂ) * Complex.I
    with hf
  have hfc : Continuous f := by
    have h2N : ∀ z, 2 * N z ≠ 0 := fun z => by have := hNpos z; positivity
    exact (Complex.continuous_ofReal.comp (hd₁c.div (continuous_const.mul hNc) h2N)).add
      ((Complex.continuous_ofReal.comp (hd₂c.div (continuous_const.mul hNc) h2N)).mul
        continuous_const)
  have hre : ∀ z, (f z).re = d₁ z / (2 * N z) := fun z => by
    simp only [hf, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]
    ring
  have him : ∀ z, (f z).im = d₂ z / (2 * N z) := fun z => by
    simp only [hf, Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]
    ring
  have hre_le : ∀ z, |(f z).re| ≤ 1 / 2 := by
    intro z
    have := hNpos z
    rw [hre, abs_div, abs_of_pos (by positivity : 0 < 2 * N z), div_le_iff₀ (by positivity)]
    have : |d₁ z| ≤ N z := le_max_left _ _
    linarith
  have him_le : ∀ z, |(f z).im| ≤ 1 / 2 := by
    intro z
    have := hNpos z
    rw [him, abs_div, abs_of_pos (by positivity : 0 < 2 * N z), div_le_iff₀ (by positivity)]
    have : |d₂ z| ≤ N z := le_max_right _ _
    linarith
  obtain ⟨z, -, hz⟩ := Brouwer.exists_fixedPoint_closedBall (f := f) hfc.continuousOn (by
    intro z _
    rw [mem_closedBall_zero_iff]
    have := Complex.norm_le_abs_re_add_abs_im (f z)
    have := hre_le z
    have := him_le z
    linarith)
  have hNz := hNpos z
  have hzre : z.re = d₁ z / (2 * N z) := by rw [← hre, hz]
  have hzim : z.im = d₂ z / (2 * N z) := by rw [← him, hz]
  have hzre_le : |z.re| ≤ 1 / 2 := by have := hre_le z; rwa [hz] at this
  have hzim_le : |z.im| ≤ 1 / 2 := by have := him_le z; rwa [hz] at this
  rw [abs_le] at hzre_le hzim_le
  have hσz : σ z = z.re + 1 / 2 := by
    simp only [hσ]
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  have hτz : τ z = z.im + 1 / 2 := by
    simp only [hτ]
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  have h1' := h1 _ (hτm z)
  have h2' := h2 _ (hσm z)
  rcases max_choice |d₁ z| |d₂ z| with h | h
  · rcases (abs_eq hNz.le).mp (h.symm.trans rfl : |d₁ z| = N z) with e | e
    · have hs : σ z = 1 := by rw [hσz, hzre, e]; field_simp; norm_num
      have : d₁ z ≤ 0 := by simp only [hd₁, hs]; linarith
      linarith
    · have hs : σ z = 0 := by rw [hσz, hzre, e]; field_simp; norm_num
      have : 0 ≤ d₁ z := by simp only [hd₁, hs]; linarith
      linarith
  · rcases (abs_eq hNz.le).mp (h.symm.trans rfl : |d₂ z| = N z) with e | e
    · have ht : τ z = 1 := by rw [hτz, hzim, e]; field_simp; norm_num
      have : d₂ z ≤ 0 := by simp only [hd₂, ht]; linarith
      linarith
    · have ht : τ z = 0 := by rw [hτz, hzim, e]; field_simp; norm_num
      have : 0 ≤ d₂ z := by simp only [hd₂, ht]; linarith
      linarith

end Skein.Punctured
