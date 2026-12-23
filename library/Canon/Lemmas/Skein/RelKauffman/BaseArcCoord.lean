/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.BaseArcCanon
import Canon.Lemmas.Skein.RelKauffman.BaseArcs

/-!
# The coordinate of the standard band along an arc

Along an arc of a gated family with a layering, the coordinate of the standard band of the arc
is a smooth function of the parameter: the distance from the lateral surface at the two ends of
the arc, and the height in between.

## Main results

* `Skein.RelKauffmanCylinder.exists_arcCoord`: coordinates of the standard band along an arc
  exist.
-/

open scoped Manifold ContDiff

open Set Diagram

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3 coreLink)

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} {σ : Fin n → ℝ × ℝ → E3}

/-- The coordinate at an end of the standard band is a smooth function of the distance from the
lateral surface. -/
theorem contDiff_endCoord (lo : Prop) [Decidable lo] : ContDiff ℝ ∞ (endCoord lo) := by
  by_cases h : lo
  · rw [show endCoord lo = fun d => d - 3 / 8 from funext (endCoord_of_pos h)]
    fun_prop
  · rw [show endCoord lo = fun d => 11 / 8 - d from funext (endCoord_of_neg h)]
    fun_prop

/-- Between the distances `11/32` and `3/8` from the lateral surface the height of the standard
band is the affine function of the coordinate. -/
theorem canonHeight_endCoord (n g : ℕ) (lo : Prop) [Decidable lo] {d : ℝ} (h1 : 11 / 32 ≤ d)
    (h2 : d ≤ 3 / 8) :
    canonHeight n g (endCoord lo d) = slabLevel n g + slabStep n * endCoord lo d := by
  by_cases h : lo
  · rw [endCoord_of_pos h]
    exact canonHeight_of_mem n g (by linarith) (by linarith)
  · rw [endCoord_of_neg h]
    exact canonHeight_of_mem n g (by linarith) (by linarith)

/-- **The coordinate of the standard band along an arc.**  Along the arc from the window `j` to
the window `j'` of a gated family with a layering `H` there is a smooth coordinate `τ`: the
coordinate of the standard band at the distance `d ≤ 3/8` from the lateral surface at the two
ends of the arc, and the height `H`, counted in the slab of the arc, on the inner part of the
arc.

With `d₁ = (s - a) / |cW j|` and `d₃ = (a + ℓ - s) / |cW j'|` the distances of the parameter `s`
from the two ends `a` and `a + ℓ` of the arc, `e₁` and `e₃` the coordinates of the standard band
at these distances and `h = (H - slabLevel) / slabStep`, the coordinate is
`e₁ + S (64 d₁ - 22) (h - e₁) + S (23 - 64 d₃) (e₃ - h)` for the smooth step `S`: the height
agrees with `e₁` for `d₁` in `[11/32, 3/8]` and with `e₃` for `d₃` in `[11/32, 3/8]`, since the
height of the standard band is affine there, and the two end zones do not meet. -/
theorem exists_arcCoord (hθ : IsStdAngles θ w) (hσ : IsOuterStrips θ w σ) {k : ℕ}
    {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
    (hg : IsGated σ Ψ iW tW cW eW) {H : Fin k → ℝ → ℝ} (hH : IsLayering iW tW cW H)
    {j j' : Fin n} {m : ℤ} (harc : IsArc iW tW cW j j' m) :
    ∃ τ : ℝ → ℝ, IsArcCoord iW tW cW H j j' τ := by
  unfold IsArcCoord
  obtain ⟨hHs, -, -, -, hHarc⟩ := hH
  obtain ⟨hH1, hH2, -⟩ := hHarc j j' m harc
  have hc1 : 0 < |cW j| := abs_pos.2 (hg.cW_ne_zero j)
  have hc2 : 0 < |cW j'| := abs_pos.2 (hg.cW_ne_zero j')
  have hinner := hg.innerStart_lt_innerEnd hθ hσ harc
  have hη := slabStep_pos n
  unfold innerStart innerEnd at hinner ⊢
  set a := entryAt tW cW j with ha
  set ℓ := arcLen iW (entryAt tW cW) (exitAt tW cW) j with hℓ
  set B := slabLevel n (arcLo cW j j') with hB
  refine ⟨fun s => endCoord (entryGate cW j < exitGate cW j') ((s - a) / |cW j|) +
      Real.smoothTransition (64 * ((s - a) / |cW j|) - 22) *
        ((H (iW j) s - B) / slabStep n -
          endCoord (entryGate cW j < exitGate cW j') ((s - a) / |cW j|)) +
      Real.smoothTransition (23 - 64 * ((a + ℓ - s) / |cW j'|)) *
        (endCoord (exitGate cW j' < entryGate cW j) ((a + ℓ - s) / |cW j'|) -
          (H (iW j) s - B) / slabStep n), ?_, ?_, ?_, ?_⟩
  · -- smoothness
    have h1 : ContDiff ℝ ∞ fun s : ℝ => (s - a) / |cW j| := by fun_prop
    have h3 : ContDiff ℝ ∞ fun s : ℝ => (a + ℓ - s) / |cW j'| := by fun_prop
    have hh : ContDiff ℝ ∞ fun s : ℝ => (H (iW j) s - B) / slabStep n :=
      ((hHs (iW j)).sub contDiff_const).div_const _
    have he1 := (contDiff_endCoord (entryGate cW j < exitGate cW j')).comp h1
    have he3 := (contDiff_endCoord (exitGate cW j' < entryGate cW j)).comp h3
    exact (he1.add ((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul h1).sub contDiff_const)).mul (hh.sub he1))).add
        ((Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul h3))).mul
          (he3.sub hh))
  · -- the entry zone: the exit step vanishes, and the height is the coordinate where the entry
    -- step does not vanish
    intro d hd
    have hd1 : (a + |cW j| * d - a) / |cW j| = d := by
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hc1.ne']
    have hmul : |cW j| * d ≤ |cW j| * (3 / 8) := mul_le_mul_of_nonneg_left hd.2 hc1.le
    have hS3 : Real.smoothTransition (23 - 64 * ((a + ℓ - (a + |cW j| * d)) / |cW j'|)) = 0 := by
      apply Real.smoothTransition.zero_of_nonpos
      have : 3 / 8 ≤ (a + ℓ - (a + |cW j| * d)) / |cW j'| := by
        rw [le_div_iff₀ hc2]
        linarith
      linarith
    simp only [hd1, hS3, zero_mul, add_zero]
    rcases le_or_gt d (11 / 32) with hle | hgt
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]
    · rw [hH1 d hd, canonHeight_endCoord n _ _ hgt.le hd.2, add_sub_cancel_left,
        mul_div_cancel_left₀ _ hη.ne', sub_self, mul_zero, add_zero]
  · -- the exit zone: the entry step is one, and the height is the coordinate where the exit
    -- step is not one
    intro d hd
    have hd3 : (a + ℓ - (a + ℓ - |cW j'| * d)) / |cW j'| = d := by
      rw [sub_sub_cancel, mul_div_cancel_left₀ _ hc2.ne']
    have hmul : |cW j'| * d ≤ |cW j'| * (3 / 8) := mul_le_mul_of_nonneg_left hd.2 hc2.le
    have hS1 : Real.smoothTransition (64 * ((a + ℓ - |cW j'| * d - a) / |cW j|) - 22) = 1 := by
      apply Real.smoothTransition.one_of_one_le
      have : 3 / 8 ≤ (a + ℓ - |cW j'| * d - a) / |cW j| := by
        rw [le_div_iff₀ hc1]
        linarith
      linarith
    simp only [hd3, hS1, one_mul]
    rcases le_or_gt d (11 / 32) with hle | hgt
    · rw [Real.smoothTransition.one_of_one_le (by linarith)]
      ring
    · rw [hH2 d hd, canonHeight_endCoord n _ _ hgt.le hd.2, add_sub_cancel_left,
        mul_div_cancel_left₀ _ hη.ne']
      ring
  · -- the inner zone: the entry step is one and the exit step vanishes
    intro s hs
    have hS1 : Real.smoothTransition (64 * ((s - a) / |cW j|) - 22) = 1 := by
      apply Real.smoothTransition.one_of_one_le
      have : 3 / 8 ≤ (s - a) / |cW j| := by
        rw [le_div_iff₀ hc1]
        linarith [hs.1]
      linarith
    have hS3 : Real.smoothTransition (23 - 64 * ((a + ℓ - s) / |cW j'|)) = 0 := by
      apply Real.smoothTransition.zero_of_nonpos
      have : 3 / 8 ≤ (a + ℓ - s) / |cW j'| := by
        rw [le_div_iff₀ hc2]
        linarith [hs.2]
      linarith
    simp only [hS1, hS3]
    ring

end RelKauffmanCylinder

end Skein
