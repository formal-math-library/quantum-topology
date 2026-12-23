/-
The common points of the images of the two lifts of the plumbing of two bands.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiFourValue.Low
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingSeparated

/-!
# The common points of the two loops of the plumbing

The lifts `Skein.TwicePuncturedDisc.Plumbing.loopX` and `Skein.TwicePuncturedDisc.Plumbing.loopY` of
the curves of the slopes `(1, 1)` and `(0, 1)` of the punctured torus cross once in the torus.
Their images in the plane meet at the image of this crossing, which lies above the line `y = 4/5`,
and where the band passes a second time, below this line; there the first curve is lifted over the
second.

## Main results

* `Skein.TwicePuncturedDisc.Plumbing.common_loopX_loopY`: the common points of the two images.
-/

open Real
open scoped ContDiff Real Topology

noncomputable section

namespace Skein.TwicePuncturedDisc.Plumbing

/-- Where the two lifts have the same point of the torus, the curves are off the band. -/
theorem not_lt_of_loopX_sub_loopY_mem {s s' : ℝ}
    (h : loopX s - loopY s' ∈ Skein.Punctured.lattice) : ¬|offHalf s'| < 1 / 4 := by
  intro hs'
  obtain ⟨m, n, hmn⟩ := Skein.Punctured.mem_lattice_iff_exists_eq_mk.1 h
  have hX : loopX s = loopY s' + ((m : ℝ), (n : ℝ)) := by
    rw [← hmn]
    abel
  have hs : s = s' + n := by simpa using congrArg Prod.snd hX
  have hoff : offHalf s = offHalf s' := by rw [hs, offHalf_add_intCast]
  have ha : bandAngle (loopX s) = bandAngle (loopY s') + m * (2 * π) := by rw [hX, bandAngle_add]
  rw [bandAngle_loopX, bandAngle_loopY, hoff] at ha
  have hpi := pi_gt_three
  have hν := abs_lt.1 hs'
  have h1 := mul_le_mul_of_nonneg_left (shear_le_one (offHalf s'))
    (by linarith : (0 : ℝ) ≤ π - 1 / 8)
  have h2 := mul_le_mul_of_nonneg_left (shear_le_one (-offHalf s'))
    (by linarith : (0 : ℝ) ≤ π - 1 / 8)
  have h3 := mul_nonneg (by linarith : (0 : ℝ) ≤ π - 1 / 8) (shear_nonneg (offHalf s'))
  have h4 := mul_nonneg (by linarith : (0 : ℝ) ≤ π - 1 / 8) (shear_nonneg (-offHalf s'))
  have h5 : 0 < ((m : ℝ) - round (s - 1 / 2)) * (2 * π) := by linarith
  have h6 : ((m : ℝ) - round (s - 1 / 2)) * (2 * π) < 1 * (2 * π) := by linarith
  have h7 : 0 < (m : ℝ) - round (s - 1 / 2) := pos_of_mul_pos_left h5 (by positivity)
  have h8 : (m : ℝ) - round (s - 1 / 2) < 1 := lt_of_mul_lt_mul_right h6 (by positivity)
  have h9 : (0 : ℤ) < m - round (s - 1 / 2) := by exact_mod_cast h7
  have h10 : m - round (s - 1 / 2) < (1 : ℤ) := by exact_mod_cast h8
  omega

/-- **The common points of the two images.**  Where the image of the second lift meets that of the
first above the line `y = 4/5`, both are at the height `0`; where they meet below this line, the
second lift is lifted over the first, whatever the levels. -/
theorem common_loopX_loopY {s s' : ℝ} (h : planeMap (loopX s) = planeMap (loopY s')) :
    4 / 5 < planeMap (loopY s') 1 ∧ planeHeight (loopX s) = 0 ∨
      planeMap (loopY s') 1 < 4 / 5 ∧ ∀ t t', level t' < planeHeight (loopX s) + level t := by
  by_cases hm : loopX s - loopY s' ∈ Skein.Punctured.lattice
  · have hy := lt_loopY_of_notMem_band (not_lt_of_loopX_sub_loopY_mem hm)
    exact Or.inl ⟨hy, planeHeight_loopX_eq_zero (by rw [h]; exact hy.le)⟩
  · refine Or.inr ⟨?_, fun t t' => ?_⟩
    · by_contra hcon
      have h0 := planeHeight_loopX_eq_zero (t := s) (by rw [h]; exact not_lt.1 hcon)
      exact hm (sub_mem_lattice_of_planeMap_eq 0 0 (loopX_mem s) (loopY_mem s') h
        (by rw [h0, planeHeight_loopY]))
    · by_contra hcon
      rw [not_lt] at hcon
      obtain ⟨t'', ht''⟩ := intermediate_value_univ t t' contDiff_level.continuous
        (show level t' - planeHeight (loopX s) ∈ Set.Icc (level t) (level t') from
          ⟨by linarith, by linarith [planeHeight_loopX_nonneg s]⟩)
      exact hm (sub_mem_lattice_of_planeMap_eq t'' t' (loopX_mem s) (loopY_mem s') h
        (by rw [ht'', planeHeight_loopY]; ring))

end Skein.TwicePuncturedDisc.Plumbing
