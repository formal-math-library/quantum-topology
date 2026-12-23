/-
The capped dumbbell in the two oval charts.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeCassini
import Canon.Lemmas.QuantumRep.InfiniteImage.NeckCaps
import Canon.Lemmas.QuantumRep.InfiniteImage.NeckDumbbellIsotopy
import Canon.Lemmas.Skein.TwoCentre.RayPoints

/-!
# The capped dumbbell in the two oval charts

The capped dumbbell `Surface.StandardModel.neckCapped g` is cut out on the rays of the
two-centre coordinate `(z - x₀)² - (3ρ)²` by two radii
(`Surface.StandardModel.exists_neckCapped_radii`).  This file shows that it stays away from the
centres of the holes `0` and `1`, and that it is therefore the union of the annuli between the
two radii of the two oval charts about the centres.

## Main statements

* `Surface.StandardModel.lt_norm_sub_of_mem_neckCapped`: the capped dumbbell is further than
  `3/2 ρ` from the centres of the holes `0` and `1`.
* `Surface.StandardModel.iUnion_chartAnnulus_eq_neckCapped`: the capped dumbbell as the union
  of two annuli of the oval charts.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand Skein.TwoCentre Skein.TwoStrand

variable {g : ℕ}

/-- The points of the capped dumbbell are further than `3/2 ρ` from the centres of the holes
`0` and `1`. -/
theorem lt_norm_sub_of_mem_neckCapped (hg : 2 ≤ g) {z : ℂ} (hz : z ∈ neckCapped g)
    (i : Fin 2) : 3 / 2 * holeRadius g < ‖z - (holeCentre g i : ℂ)‖ := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  rcases (mem_neckCapped_iff hg0).1 hz with ⟨hzD, -⟩ | ⟨-, hre, -⟩
  · obtain ⟨s, R, h1, h2, rfl⟩ := exists_loopChart_eq_of_mem_neckDumbbell hg0 hzD
    exact (loopChart_mem_sheetRegion_of_neckLower_lt hg h1 h2).2 i
  · have hδ : (1 : ℝ) / (5 * g) = 3 / 5 * holeRadius g := by
      have hgr : (0 : ℝ) < g := by exact_mod_cast hg0
      unfold holeRadius
      field_simp
    have h1 : |2 * ((i : ℕ) : ℝ) - 1| = 1 := by
      fin_cases i <;> norm_num
    have h2 : 12 / 5 * holeRadius g ≤ |(z - (holeCentre g i : ℂ)).re| := by
      have e : (z - (holeCentre g i : ℂ)).re =
          z.re - neckCentre g - (2 * ((i : ℕ) : ℝ) - 1) * (3 * holeRadius g) := by
        rw [Complex.sub_re, Complex.ofReal_re, holeCentre_eq_neckCentre_add hg0 i]
        ring
      have h3 := abs_sub_abs_le_abs_sub ((2 * ((i : ℕ) : ℝ) - 1) * (3 * holeRadius g))
        (z.re - neckCentre g)
      rw [abs_mul, h1, one_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * holeRadius g)] at h3
      rw [e, abs_sub_comm]
      linarith
    exact lt_of_lt_of_le (by linarith) (h2.trans (Complex.abs_re_le_norm _))

/-- **The capped dumbbell in the oval charts.**  Positive radii `r₁ ≤ r₂` that cut out the
capped dumbbell on the rays of the two-centre coordinate make it the union of the annuli of the
two oval charts between `r₁` and `r₂`. -/
theorem iUnion_chartAnnulus_eq_neckCapped (hg : 2 ≤ g) {r₁ r₂ : ℝ → ℝ} (h0 : ∀ s, 0 < r₁ s)
    (hiff : ∀ (z : ℂ) (s R : ℝ), 0 < R →
      (z - (neckCentre g : ℂ)) ^ 2 = ((3 * holeRadius g : ℝ) : ℂ) ^ 2 + R * curve s →
      (z ∈ neckCapped g ↔ r₁ s ≤ R ∧ R ≤ r₂ s)) :
    ⋃ i : Fin 2, chartAnnulus
      (ovalChart (neckCentre g : ℂ) (3 * holeRadius g) (2 * (i : ℝ) - 1)) r₁ r₂ =
        neckCapped g := by
  have hg0 : 0 < g := by omega
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg0
  have hρ := holeRadius_pos hg0
  have he : ∀ i : Fin 2, (2 * ((i : ℕ) : ℝ) - 1) ^ 2 = 1 := by
    intro i
    fin_cases i <;> norm_num
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, s, R, h1, h2, rfl⟩
    exact (hiff _ s R (lt_of_lt_of_le (h0 s) h1)
      (ovalChart_sub_sq (neckCentre g : ℂ) (3 * holeRadius g) (he i) (s, R))).2 ⟨h1, h2⟩
  · intro hz
    -- the point is not one of the two centres
    have hne : (z - (neckCentre g : ℂ)) ^ 2 ≠ ((3 * holeRadius g : ℝ) : ℂ) ^ 2 := by
      intro h
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h1 | h1
      · have h2 := lt_norm_sub_of_mem_neckCapped hg hz 1
        have e : z - ((holeCentre g ((1 : Fin 2) : ℕ) : ℝ) : ℂ) = 0 := by
          rw [Fin.val_one, holeCentre_one hg0]
          push_cast at h1 ⊢
          linear_combination h1
        rw [e, norm_zero] at h2
        linarith
      · have h2 := lt_norm_sub_of_mem_neckCapped hg hz 0
        have e : z - ((holeCentre g ((0 : Fin 2) : ℕ) : ℝ) : ℂ) = 0 := by
          rw [Fin.val_zero, holeCentre_zero hg0]
          push_cast at h1 ⊢
          linear_combination h1
        rw [e, norm_zero] at h2
        linarith
    obtain ⟨R, α, hR, hW⟩ := exists_sq_eq_of_ne hne
    have hsq : (z - (neckCentre g : ℂ)) ^ 2 =
        ((3 * holeRadius g : ℝ) : ℂ) ^ 2 + R * curve (α / (2 * Real.pi)) := by
      have hα : 2 * Real.pi * (α / (2 * Real.pi)) = α := by
        have hpi := Real.pi_ne_zero
        field_simp
      rw [hW, curve_eq_exp, hα, add_comm]
    obtain ⟨h1, h2⟩ := (hiff z _ R hR hsq).1 hz
    -- the point does not lie on the axis between the holes
    have hre : (z - (neckCentre g : ℂ)).re ≠ 0 := by
      rw [Complex.sub_re, Complex.ofReal_re]
      intro h0'
      rcases (mem_neckCapped_iff hg0).1 hz with ⟨-, h⟩ | ⟨h, -, -⟩
      · rw [h0', abs_zero] at h
        have : (0 : ℝ) < 1 / (5 * g) := by positivity
        linarith
      · rw [h0', abs_zero] at h
        have : (0 : ℝ) < 8 * (1 / (800 * g)) := by positivity
        linarith
    rcases lt_or_gt_of_ne hre with hneg | hpos
    · refine ⟨0, α / (2 * Real.pi), R, h1, h2, (ovalChart_eq_of_sq_eq (he 0) hsq ?_).symm⟩
      rw [Fin.val_zero, Nat.cast_zero]
      linarith
    · refine ⟨1, α / (2 * Real.pi), R, h1, h2, (ovalChart_eq_of_sq_eq (he 1) hsq ?_).symm⟩
      rw [Fin.val_one, Nat.cast_one]
      linarith

end Surface.StandardModel
