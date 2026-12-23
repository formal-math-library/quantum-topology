/-
The region of the sheets of the standard surface near the first two holes, in terms of the
distances from the two centres.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.ModelAnnuli

/-!
# The region of the sheets round the first two holes

The standard surface of genus `g ≥ 2` has two sheets over every point of the plane whose
distance from the point `x₀` half-way between the centres `c₀`, `c₁` of the holes `0` and `1`
is less than `6 ρ` and which lies outside the two closed holes.  In the two-centre coordinate
`ζ = (w - c₀) (w - c₁) = (w - x₀)² - (3 ρ)²` these are in particular the points with
`7 ρ² < |ζ| < 27 ρ²`.

## Main statements

* `Surface.StandardModel.profile_pos_of_two_centre`: positivity of the profile there.
* `Surface.StandardModel.mem_sheetRegion_of_sq_eq_of_norm_lt`,
  `Surface.StandardModel.mem_sheetRegion_of_sq_eq`: the forms in the coordinate `ζ`.
-/

open Set

noncomputable section

namespace Surface.StandardModel

/-- **The profile round the first two holes, outside the holes.**  For `g ≥ 2` the profile is
positive at the points of the plane whose distance from the point `x₀` half-way between the
centres of the holes `0` and `1` is less than `6 ρ` and whose distances from these two centres
are more than `ρ`. -/
theorem profile_pos_of_two_centre {g : ℕ} (hg : 2 ≤ g) {w : ℂ}
    (h0 : holeRadius g < ‖w - (holeCentre g 0 : ℂ)‖)
    (h1 : holeRadius g < ‖w - (holeCentre g 1 : ℂ)‖)
    (h2 : ‖w - (neckCentre g : ℂ)‖ < 6 * holeRadius g) : 0 < profile g w.re w.im := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hg2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hρ := holeRadius_pos (by omega : 0 < g)
  have hρg : holeRadius g * g = 1 / 3 := by
    unfold holeRadius
    field_simp
  have hm : neckCentre g = -1 + 6 * holeRadius g := by
    unfold neckCentre holeRadius
    field_simp
    ring
  have h12 : 12 * holeRadius g ≤ 2 := by nlinarith
  have hrsq := sq_norm_sub_ofReal w (neckCentre g)
  rw [profile_eq]
  refine mul_pos ?_ (Finset.prod_pos fun j _ => ?_)
  · refine disc_pos_of_sq_le (c := neckCentre g) (norm_nonneg (w - (neckCentre g : ℂ)))
      (by linarith) (by linarith) ?_
    rw [← hrsq]
    linarith
  · have hj : holeRadius g < ‖w - (holeCentre g j : ℂ)‖ := by
      rcases Nat.lt_or_ge (j : ℕ) 2 with hj | hj
      · have hj' : (j : ℕ) = 0 ∨ (j : ℕ) = 1 := by omega
        rcases hj' with h | h
        · rw [h]
          exact h0
        · rw [h]
          exact h1
      · have hj' : (2 : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hj
        have hcj : holeCentre g j - neckCentre g =
            (2 * ((j : ℕ) : ℝ) - 1) * (3 * holeRadius g) := by
          unfold holeCentre neckCentre holeRadius
          field_simp
          ring
        have h9 : 9 * holeRadius g ≤ holeCentre g j - neckCentre g := by
          rw [hcj]
          nlinarith
        have htri : ‖(holeCentre g j : ℂ) - (neckCentre g : ℂ)‖ ≤
            ‖w - (holeCentre g j : ℂ)‖ + ‖w - (neckCentre g : ℂ)‖ := by
          have := norm_sub_le (w - (neckCentre g : ℂ)) (w - (holeCentre g j : ℂ))
          rw [sub_sub_sub_cancel_left] at this
          linarith
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith)] at htri
        linarith
    have hsq := sq_norm_sub_ofReal w (holeCentre g j)
    have hlt : holeRadius g ^ 2 < ‖w - (holeCentre g j : ℂ)‖ ^ 2 :=
      pow_lt_pow_left₀ hj hρ.le two_ne_zero
    rw [hsq] at hlt
    unfold hole
    unfold holeCentre holeRadius at hlt
    linarith

/-- **The region of the sheets round the first two holes, in the two-centre coordinate.**  For
`g ≥ 2` let `ζ = (w - x₀)² - (3 ρ)²`, the product of the differences of `w` and the centres of
the holes `0` and `1`.  If `7 ρ² < |ζ|` and the distance of `w` from `x₀` is less than `6 ρ`
then `w` lies in the region over which the standard surface has two sheets. -/
theorem mem_sheetRegion_of_sq_eq_of_norm_lt {g : ℕ} (hg : 2 ≤ g) {w ζ : ℂ}
    (h : (w - (neckCentre g : ℂ)) ^ 2 = ((3 * holeRadius g : ℝ) : ℂ) ^ 2 + ζ)
    (h1 : 7 * holeRadius g ^ 2 < ‖ζ‖) (h2 : ‖w - (neckCentre g : ℂ)‖ < 6 * holeRadius g) :
    w ∈ sheetRegion g := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  have hζ : ζ = (w - (holeCentre g 0 : ℂ)) * (w - (holeCentre g 1 : ℂ)) := by
    have e0 := holeCentre_zero hg0
    have e1 := holeCentre_one hg0
    rw [e0, e1]
    push_cast at h ⊢
    linear_combination -h
  have hnorm : ‖ζ‖ = ‖w - (holeCentre g 0 : ℂ)‖ * ‖w - (holeCentre g 1 : ℂ)‖ := by
    rw [hζ, norm_mul]
  have hdist : ‖(holeCentre g 0 : ℂ) - (holeCentre g 1 : ℂ)‖ = 6 * holeRadius g := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, holeCentre_zero hg0,
      holeCentre_one hg0, abs_sub_comm, abs_of_nonneg (by linarith)]
    ring
  have htri0 : ‖w - (holeCentre g 1 : ℂ)‖ ≤ ‖w - (holeCentre g 0 : ℂ)‖ + 6 * holeRadius g := by
    have := norm_add_le (w - (holeCentre g 0 : ℂ)) ((holeCentre g 0 : ℂ) - (holeCentre g 1 : ℂ))
    rw [sub_add_sub_cancel, hdist] at this
    exact this
  have htri1 : ‖w - (holeCentre g 0 : ℂ)‖ ≤ ‖w - (holeCentre g 1 : ℂ)‖ + 6 * holeRadius g := by
    have := norm_add_le (w - (holeCentre g 1 : ℂ)) ((holeCentre g 1 : ℂ) - (holeCentre g 0 : ℂ))
    rw [sub_add_sub_cancel, norm_sub_rev (holeCentre g 1 : ℂ), hdist] at this
    exact this
  have hn0 := norm_nonneg (w - (holeCentre g 0 : ℂ))
  have hn1 := norm_nonneg (w - (holeCentre g 1 : ℂ))
  refine mem_sheetRegion.2 (profile_pos_of_two_centre hg ?_ ?_ h2)
  · by_contra hcon
    rw [not_lt] at hcon
    nlinarith
  · by_contra hcon
    rw [not_lt] at hcon
    nlinarith

/-- **The region of the sheets in the two-centre coordinate.**  For `g ≥ 2` let
`ζ = (w - x₀)² - (3 ρ)²`, the product of the differences of `w` and the centres of the holes
`0` and `1`.  If `7 ρ² < |ζ| < 27 ρ²` then `w` lies in the region over which the standard
surface has two sheets. -/
theorem mem_sheetRegion_of_sq_eq {g : ℕ} (hg : 2 ≤ g) {w ζ : ℂ}
    (h : (w - (neckCentre g : ℂ)) ^ 2 = ((3 * holeRadius g : ℝ) : ℂ) ^ 2 + ζ)
    (h1 : 7 * holeRadius g ^ 2 < ‖ζ‖) (h2 : ‖ζ‖ < 27 * holeRadius g ^ 2) :
    w ∈ sheetRegion g := by
  have hρ := holeRadius_pos (by omega : 0 < g)
  refine mem_sheetRegion_of_sq_eq_of_norm_lt hg h h1 ?_
  have hsq : ‖w - (neckCentre g : ℂ)‖ ^ 2 < (6 * holeRadius g) ^ 2 := by
    rw [← norm_pow, h]
    have h3 : ‖((3 * holeRadius g : ℝ) : ℂ) ^ 2‖ = 9 * holeRadius g ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      ring
    have := norm_add_le (((3 * holeRadius g : ℝ) : ℂ) ^ 2) ζ
    rw [h3] at this
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by linarith) hsq

end Surface.StandardModel
