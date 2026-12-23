/-
The Hopf links `L₊` and `L₋` of the torus chart as oriented links differing at one crossing.
-/
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Skein.HopfQuadruple
import Canon.Skein.Kauffman

/-!
# The two Hopf links as oriented links differing at one crossing

`Canon.Lemmas.Skein.HopfTriple` and `Canon.Lemmas.Skein.HopfQuadruple` give two families of two
bands in the periodic chart of a thickened torus: the bands `plusBands` of the link `L₊`, a
meridian band and an equator band which cross once, the meridian passing outside, and the bands
`minusBands` of the link `L₋`, with the equator passing outside.  Here the bands of `L₋` are
listed in the other order, the meridian band first.  Then each band of `L₋` is the band of `L₊`
with the same number, with the same parametrisation, pushed through the other band inside the
image of the cube `[-3, 3]³`: outside that image the two bands agree point by point, and inside
it the bands of `L₊` are the two bands of the standard crossing, while the bands of `L₋` are the
two bands of the crossing with the other strand on top, each run in the direction of the band
it has replaced.

## Main results

* `Skein.HopfTriple.isBandFamily_minusBands_swap`: the bands of `L₋`, the meridian band first,
  form a family of bands.
* `Skein.HopfTriple.minusBands_swap_eq_plusBands`: outside the image of the cube each of them is
  the band of `L₊` with the same number, point by point.
* `Skein.HopfTriple.exists_orientedBall_plusBands_minusBands`: the chart is an oriented
  coordinate ball in which the two families differ by a change of one crossing.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.HopfTriple

open Skein.TorusChart

/-- The bands of the link `L₋`, the meridian band first, form a family of bands. -/
theorem isBandFamily_minusBands_swap :
    IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ![minusBands 1, minusBands 0] := by
  have h := isBandFamily_minusBands.reindex (σ := ![1, 0]) (by decide)
  have e : ![minusBands 1, minusBands 0] = fun j => minusBands (![1, 0] j) := by
    funext j
    fin_cases j <;> rfl
  rw [e]
  exact h

/-- The periodic hill vanishes at `τ` unless `τ` is within `1 / 10` of an integer. -/
theorem hillP_eq_zero_or (τ : ℝ) : hillP τ = 0 ∨ |10 * (τ - round τ)| < 1 := by
  by_cases h : 1 ≤ |10 * (τ - round τ)|
  · exact Or.inl (Real.smoothTransition_one_sub_mul_self_eq_zero h)
  · exact Or.inr (not_le.1 h)

/-- A point of the chart whose first two coordinates are, up to a multiple of `10` in one of
them, at most `1` in absolute value, and whose height is a value of the periodic hill or its
negative, lies in the image of the cube `[-3, 3]³`. -/
theorem torusChart_mem_image_standardBall {q : EuclideanSpace ℝ (Fin 3)} {m n : ℤ} {τ : ℝ}
    (h0 : |q 0 - 10 * m| ≤ 1) (h1 : |q 1 - 10 * n| ≤ 1) (h2 : |q 2| = hillP τ) :
    torusChart q ∈ torusChart '' standardBall := by
  refine ⟨!₂[q 0 - 10 * m, q 1 - 10 * n, q 2], ?_, ?_⟩
  · have h3 : |q 2| ≤ 1 := by
      rw [h2]
      exact Real.smoothTransition.le_one _
    intro k
    fin_cases k
    · exact h0.trans (by norm_num)
    · exact h1.trans (by norm_num)
    · exact h3.trans (by norm_num)
  · exact (torusChart_eq_of_lattice (m := m) (n := n) (by simp) (by simp) (by simp)).symm

/-- **Outside the image of the cube the two links agree point by point.**  Each band of the link
`L₋`, the meridian band first, takes the same value as the band of `L₊` with the same number at
every point of the strip which the band of `L₊` does not send into the image of the cube
`[-3, 3]³`. -/
theorem minusBands_swap_eq_plusBands (i : Fin 2) (s t : ℝ) (ht : |t| ≤ 1)
    (h : plusBands i (s, t) ∉ torusChart '' standardBall) :
    ![minusBands 1, minusBands 0] i (s, t) = plusBands i (s, t) := by
  have ht4 : |t / 4| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    linarith
  have hz : hillP s = 0 := by
    rcases hillP_eq_zero_or s with h0 | h0
    · exact h0
    · refine absurd ?_ h
      have e : (10 : ℝ) * s - 10 * round s = 10 * (s - round s) := by ring
      have habs : |hillP s| = hillP s := abs_of_nonneg (hillP_nonneg s)
      fin_cases i
      · exact torusChart_mem_image_standardBall (q := overCore (s, t)) (m := round s) (n := 0)
          (τ := s) (by simpa [e] using h0.le) (by simpa using ht4) (by simpa using habs)
      · exact torusChart_mem_image_standardBall (q := underCore (s, t)) (m := 0) (n := round s)
          (τ := s) (by simpa using ht4) (by simpa [e] using h0.le) (by simpa using habs)
  fin_cases i
  · show torusChart (swap (underCore (s, t))) = torusChart (overCore (s, t))
    congr 1
    ext k
    fin_cases k <;> simp [hz]
  · show torusChart (swap (overCore (s, t))) = torusChart (underCore (s, t))
    congr 1
    ext k
    fin_cases k <;> simp [hz]

/-- **The two Hopf links differ by a change of one crossing, as oriented links.**  The chart of
the thickened torus is an oriented coordinate ball of `ℝ³` such that: the bands of `L₊` and the
bands of `L₋`, the meridian band first, are families of bands; the meridian band of `L₊` runs
through the upper band of the standard crossing, and for the same parameters the meridian band
of `L₋` runs through the lower band of the crossing with the other strand on top; the equator
band of `L₊` runs through the lower band of the standard crossing, and for the same parameters
the equator band of `L₋` runs through the upper band of the other crossing; inside the image of
the standard ball `L₊` is the image of the standard crossing; and outside it the bands of `L₋`
agree with those of `L₊` point by point. -/
theorem exists_orientedBall_plusBands_minusBands :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsOrientedBall (Manifold.Orientation.euclidean 3) φ ∧
      IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) plusBands ∧
      IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ![minusBands 1, minusBands 0] ∧
      (∃ (i : Fin 2) (t₀ c e : ℝ), 0 < c ∧ |e| = 1 ∧
        ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
          plusBands i (t₀ + c * t, e * s) = φ (overStrip (t, s)) ∧
            ![minusBands 1, minusBands 0] i (t₀ + c * t, e * s) =
              φ (oppositeUnderStrip (t, s))) ∧
      (∃ (j : Fin 2) (t₀ c e : ℝ), 0 < c ∧ |e| = 1 ∧
        ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
          plusBands j (t₀ + c * t, e * s) = φ (underStrip (t, s)) ∧
            ![minusBands 1, minusBands 0] j (t₀ + c * t, e * s) =
              φ (oppositeOverStrip (t, s))) ∧
      bandSet plusBands ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) ∧
      ∀ i s t, |t| ≤ 1 → plusBands i (s, t) ∉ φ '' standardBall →
        ![minusBands 1, minusBands 0] i (s, t) = plusBands i (s, t) := by
  have hI : ∀ t ∈ Icc (-3 : ℝ) 3, |t| ≤ 5 := fun t ht =>
    abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨torusChart, ⟨contMDiff_torusChart, preserves_torusChart, injOn_torusChart⟩,
    isBandFamily_plusBands, isBandFamily_minusBands_swap,
    ⟨0, 0, 1 / 10, 1, by norm_num, abs_one, fun t ht s _ => ⟨?_, ?_⟩⟩,
    ⟨1, 0, 1 / 10, 1, by norm_num, abs_one, fun t ht s _ => ⟨?_, ?_⟩⟩,
    bandSet_plusBands_inter, fun i s t ht h => minusBands_swap_eq_plusBands i s t ht h⟩
  · rw [zero_add, one_mul, show 1 / 10 * t = t / 10 by ring, plusBands_zero_apply (hI t ht)]
    rfl
  · show minusBands 1 (0 + 1 / 10 * t, 1 * s) = _
    rw [zero_add, one_mul, show 1 / 10 * t = t / 10 by ring, minusBands_one_apply (hI t ht)]
    rfl
  · rw [zero_add, one_mul, show 1 / 10 * t = t / 10 by ring, plusBands_one_apply (hI t ht)]
    rfl
  · show minusBands 0 (0 + 1 / 10 * t, 1 * s) = _
    rw [zero_add, one_mul, show 1 / 10 * t = t / 10 by ring, minusBands_zero_apply (hI t ht)]
    rfl

end Skein.HopfTriple
