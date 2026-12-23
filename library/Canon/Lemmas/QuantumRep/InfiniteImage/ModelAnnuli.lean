/-
The annuli of the model: round annuli about the holes and about the neck of the standard surface.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.SheetAnnuli
import Canon.Lemmas.QuantumRep.InfiniteImage.PlusChart

/-!
# Round annuli about the holes and about the neck

The standard surface of genus `g` lies over the unit disc with `g` round holes of radius
`ρ = 1 / (3 g)` and centres `cᵢ = -1 + (2 i + 1) / g` on the `x`-axis; consecutive centres are
`6 ρ` apart, and the first and the last are `3 ρ` from the unit circle.  This file locates two
kinds of round annuli in the region where the profile is positive:

* annuli about the centre of a hole, between the radii `ρ` and `2 ρ`;
* for `g ≥ 2`, annuli about the point `x₀ = -1 + 2 / g` half-way between the holes `0` and `1`,
  between the radii `4 ρ` and `6 ρ`: they run round both holes.

## Main statements

* `Surface.StandardModel.profile_pos_of_near_hole`,
  `Surface.StandardModel.profile_pos_of_near_neck`: positivity of the profile on these annuli.
* `Surface.StandardModel.annuliInRegion_holes`, `Surface.StandardModel.annuliInRegion_neck`: such
  annuli are annuli of the region of the sheets.
* `Surface.StandardModel.neckAnnulus`, `Surface.StandardModel.holeAnnuli`: the planar annuli of
  the two links `u` (round the holes `0` and `1`) and `v` (round each of them) of the model, and
  `Surface.StandardModel.exists_model_links`: the two flat framed links, in the thickened
  surface and in every open neighbourhood of the surface in `ℝ³`.
* `Surface.StandardModel.le_abs_re_sub_of_mem_holeAnnuli`,
  `Surface.StandardModel.le_abs_re_sub_of_mem_neckAnnulus`: `v` stays away from the neck and `u`
  from the bridge between the two holes.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

/-- The centres of two different holes are at least `2 / g` apart. -/
theorem two_div_le_abs_centre_sub {g : ℕ} {i j : Fin g} (hij : i ≠ j) :
    2 / (g : ℝ) ≤ |(-1 + (2 * (i : ℝ) + 1) / g) - (-1 + (2 * (j : ℝ) + 1) / g)| := by
  have hg : (0 : ℝ) < g := Nat.cast_pos.2 (Fin.pos i)
  have h : (-1 + (2 * (i : ℝ) + 1) / g) - (-1 + (2 * (j : ℝ) + 1) / g) =
      2 * ((i : ℝ) - j) / g := by
    field_simp
    ring
  rw [h, abs_div, abs_of_pos hg, div_le_div_iff_of_pos_right hg, abs_mul, abs_two]
  have h2 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
    have h3 : ((i : ℕ) : ℤ) - (j : ℕ) ≠ 0 := by
      intro h4
      exact hij (Fin.ext (by omega))
    have h5 : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - (j : ℕ)| := Int.one_le_abs h3
    have h6 : ((|((i : ℕ) : ℤ) - (j : ℕ)| : ℤ) : ℝ) = |(i : ℝ) - j| := by
      push_cast
      rfl
    rw [← h6]
    exact_mod_cast h5
  linarith

/-- **The profile near a hole.**  The profile is positive at the points whose distance from the
centre of a hole is more than the radius `ρ` of the hole and at most `2 ρ`. -/
theorem profile_pos_of_near_hole {g : ℕ} (i : Fin g) {x y : ℝ}
    (h1 : (1 / (3 * (g : ℝ))) ^ 2 < (x - (-1 + (2 * (i : ℝ) + 1) / g)) ^ 2 + y ^ 2)
    (h2 : (x - (-1 + (2 * (i : ℝ) + 1) / g)) ^ 2 + y ^ 2 ≤ (2 * (1 / (3 * (g : ℝ)))) ^ 2) :
    0 < profile g x y := by
  have hg : (0 : ℝ) < g := Nat.cast_pos.2 (Fin.pos i)
  have hρ : 0 < 1 / (3 * (g : ℝ)) := radius_pos i
  have h3ρ : 3 * (1 / (3 * (g : ℝ))) = 1 / g := by field_simp
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
  have hi1 : (i : ℝ) + 1 ≤ g := by exact_mod_cast i.2
  -- the centre is at least `3 ρ` from the unit circle
  have hcl : -1 + 3 * (1 / (3 * (g : ℝ))) ≤ -1 + (2 * (i : ℝ) + 1) / g := by
    rw [h3ρ]
    have : 1 / (g : ℝ) ≤ (2 * (i : ℝ) + 1) / g := by
      rw [div_le_div_iff_of_pos_right hg]
      linarith
    linarith
  have hcr : -1 + (2 * (i : ℝ) + 1) / g ≤ 1 - 3 * (1 / (3 * (g : ℝ))) := by
    rw [h3ρ]
    have : (2 * (i : ℝ) + 1) / g + 1 / g ≤ 2 := by
      rw [← add_div, div_le_iff₀ hg]
      linarith
    linarith
  rw [profile_eq]
  refine mul_pos ?_ (Finset.prod_pos fun j _ => ?_)
  · exact disc_pos_of_sq_le (by positivity) (by linarith) (by linarith)
      (sub_nonpos.2 h2)
  · by_cases hij : j = i
    · subst hij
      unfold hole
      linarith
    · have hd := two_div_le_abs_centre_sub (Ne.symm hij)
      have h6ρ : 2 / (g : ℝ) = 6 * (1 / (3 * (g : ℝ))) := by field_simp; norm_num
      rw [h6ρ] at hd
      have hx : |x - (-1 + (2 * (i : ℝ) + 1) / g)| ≤ 2 * (1 / (3 * (g : ℝ))) :=
        abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg y]) (by positivity) |>
          fun h => abs_le.2 h
      have hx' : 4 * (1 / (3 * (g : ℝ))) ≤ |x - (-1 + (2 * (j : ℝ) + 1) / g)| := by
        have htri := abs_sub_le (-1 + (2 * (i : ℝ) + 1) / g) x (-1 + (2 * (j : ℝ) + 1) / g)
        rw [abs_sub_comm (-1 + (2 * (i : ℝ) + 1) / g) x] at htri
        linarith
      unfold hole
      have hsq : (4 * (1 / (3 * (g : ℝ)))) ^ 2 ≤ (x - (-1 + (2 * (j : ℝ) + 1) / g)) ^ 2 := by
        rw [← sq_abs (x - (-1 + (2 * (j : ℝ) + 1) / g))]
        exact pow_le_pow_left₀ (by positivity) hx' 2
      nlinarith [sq_nonneg y]

/-- **The profile round the first two holes.**  For `g ≥ 2` the profile is positive at the
points whose distance from the point `x₀ = -1 + 2 / g`, half-way between the centres of the holes
`0` and `1`, is more than `4 ρ` and less than `6 ρ`. -/
theorem profile_pos_of_near_neck {g : ℕ} (hg : 2 ≤ g) {x y : ℝ}
    (h1 : (4 * (1 / (3 * (g : ℝ)))) ^ 2 < (x - (-1 + 2 / (g : ℝ))) ^ 2 + y ^ 2)
    (h2 : (x - (-1 + 2 / (g : ℝ))) ^ 2 + y ^ 2 < (6 * (1 / (3 * (g : ℝ)))) ^ 2) :
    0 < profile g x y := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hg2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  set ρ : ℝ := 1 / (3 * (g : ℝ)) with hρdef
  have hρ : 0 < ρ := by positivity
  have h6ρ : 2 / (g : ℝ) = 6 * ρ := by rw [hρdef]; field_simp; norm_num
  have hρg : ρ * g = 1 / 3 := by rw [hρdef]; field_simp
  have h12 : 12 * ρ ≤ 2 := by nlinarith
  set t : ℝ := x - (-1 + 2 / (g : ℝ)) with htdef
  set r : ℝ := Real.sqrt (t ^ 2 + y ^ 2) with hrdef
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrsq : r ^ 2 = t ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hr4 : 4 * ρ < r := by
    rw [hrdef]
    exact Real.lt_sqrt_of_sq_lt h1
  have hr6 : r < 6 * ρ := by
    rw [hrdef, Real.sqrt_lt' (by positivity)]
    exact h2
  have htr : |t| ≤ r := by
    rw [hrdef]
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg y])
  obtain ⟨htr1, htr2⟩ := abs_le.1 htr
  rw [profile_eq]
  refine mul_pos ?_ (Finset.prod_pos fun j _ => ?_)
  · refine disc_pos_of_sq_le (c := -1 + 2 / (g : ℝ)) hr0 (by linarith) (by linarith) ?_
    rw [hrsq, ← htdef]
    linarith
  · -- the distance from `x₀` to the centre of the hole `j`
    have hκ : x - (-1 + (2 * (j : ℝ) + 1) / g) = t - (2 * (j : ℝ) - 1) * (3 * ρ) := by
      rw [htdef, hρdef]
      field_simp
      ring
    unfold hole
    rw [hκ, ← hρdef]
    rcases Nat.lt_or_ge (j : ℕ) 2 with hj | hj
    · have hj' : (j : ℕ) = 0 ∨ (j : ℕ) = 1 := by omega
      rcases hj' with h0 | h0
      · have : ((j : ℕ) : ℝ) = 0 := by exact_mod_cast h0
        rw [this]
        nlinarith
      · have : ((j : ℕ) : ℝ) = 1 := by exact_mod_cast h0
        rw [this]
        nlinarith
    · have hj' : (2 : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hj
      have hκ9 : 9 * ρ ≤ (2 * ((j : ℕ) : ℝ) - 1) * (3 * ρ) := by nlinarith
      nlinarith

/-! ### The constants of the model -/

/-- The radius `ρ = 1 / (3 g)` of the holes of the standard surface of genus `g`. -/
def holeRadius (g : ℕ) : ℝ :=
  1 / (3 * (g : ℝ))

/-- The centre `-1 + (2 i + 1) / g` of the hole `i`, a point of the `x`-axis. -/
def holeCentre (g : ℕ) (i : ℕ) : ℝ :=
  -1 + (2 * (i : ℝ) + 1) / g

/-- The radius of the holes is positive. -/
theorem holeRadius_pos {g : ℕ} (hg : 0 < g) : 0 < holeRadius g := by
  have : (0 : ℝ) < g := Nat.cast_pos.2 hg
  unfold holeRadius
  positivity

/-- The centre of the hole `0` is `3 ρ` to the left of the point `x₀ = -1 + 2 / g`
(`Surface.StandardModel.neckCentre`) half-way between the holes `0` and `1`. -/
theorem holeCentre_zero {g : ℕ} (hg : 0 < g) :
    holeCentre g 0 = neckCentre g - 3 * holeRadius g := by
  have : (0 : ℝ) < g := Nat.cast_pos.2 hg
  unfold holeCentre neckCentre holeRadius
  field_simp
  ring

/-- The centre of the hole `1` is `3 ρ` to the right of `x₀`. -/
theorem holeCentre_one {g : ℕ} (hg : 0 < g) :
    holeCentre g 1 = neckCentre g + 3 * holeRadius g := by
  have : (0 : ℝ) < g := Nat.cast_pos.2 hg
  unfold holeCentre neckCentre holeRadius
  field_simp
  ring

/-- The square of the distance from a point of the plane to a point of the real axis. -/
theorem sq_norm_sub_ofReal (w : ℂ) (c : ℝ) : ‖w - (c : ℂ)‖ ^ 2 = (w.re - c) ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  ring

/-- The profile is positive at the points of the plane whose distance from the centre of a hole
is more than `ρ` and at most `2 ρ`. -/
theorem profile_pos_of_norm_sub_holeCentre {g : ℕ} (i : Fin g) {w : ℂ}
    (h1 : holeRadius g < ‖w - (holeCentre g i : ℂ)‖)
    (h2 : ‖w - (holeCentre g i : ℂ)‖ ≤ 2 * holeRadius g) : 0 < profile g w.re w.im := by
  have hρ := holeRadius_pos (Fin.pos i)
  apply profile_pos_of_near_hole i
  · have := sq_norm_sub_ofReal w (holeCentre g i)
    unfold holeCentre holeRadius at *
    rw [← this]
    exact pow_lt_pow_left₀ h1 hρ.le two_ne_zero
  · have := sq_norm_sub_ofReal w (holeCentre g i)
    unfold holeCentre holeRadius at *
    rw [← this]
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2

/-- For `g ≥ 2` the profile is positive at the points of the plane whose distance from `x₀` is
more than `4 ρ` and less than `6 ρ`. -/
theorem profile_pos_of_norm_sub_neckCentre {g : ℕ} (hg : 2 ≤ g) {w : ℂ}
    (h1 : 4 * holeRadius g < ‖w - (neckCentre g : ℂ)‖)
    (h2 : ‖w - (neckCentre g : ℂ)‖ < 6 * holeRadius g) : 0 < profile g w.re w.im := by
  have hρ := holeRadius_pos (by omega : 0 < g)
  apply profile_pos_of_near_neck hg
  · have := sq_norm_sub_ofReal w (neckCentre g)
    unfold neckCentre holeRadius at *
    rw [← this]
    exact pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
  · have := sq_norm_sub_ofReal w (neckCentre g)
    unfold neckCentre holeRadius at *
    rw [← this]
    exact pow_lt_pow_left₀ h2 (norm_nonneg _) two_ne_zero

/-! ### Families of annuli of the region -/

/-- **An annulus round the first two holes.**  For `g ≥ 2`, a round annulus about `x₀` whose
widening lies between the radii `4 ρ` and `6 ρ` is an annulus of the region of the sheets. -/
theorem annuliInRegion_neck {g : ℕ} (hg : 2 ≤ g) {ρ₁ ρ₂ : ℝ} (h12 : ρ₁ < ρ₂)
    (hlo : 4 * holeRadius g < (3 * ρ₁ - ρ₂) / 2) (hhi : (3 * ρ₂ - ρ₁) / 2 < 6 * holeRadius g) :
    AnnuliInRegion g (fun _ : Fin 1 => (neckCentre g : ℂ)) (fun _ => ρ₁) (fun _ => ρ₂) where
  pos _ := by
    have := holeRadius_pos (by omega : 0 < g)
    linarith
  lt _ := h12
  disjoint i j _ _ _ _ _ := Subsingleton.elim i j
  profile_pos _ _ h1 h2 :=
    profile_pos_of_norm_sub_neckCentre hg (lt_of_lt_of_le hlo h1) (lt_of_le_of_lt h2 hhi)

/-- **Annuli about holes.**  Round annuli about centres of holes whose widenings lie between the
radii `ρ` and `2 ρ`, any two of them about different holes or with disjoint intervals of radii,
are annuli of the region of the sheets. -/
theorem annuliInRegion_holes {g n : ℕ} (k : Fin n → Fin g) {ρ₁ ρ₂ : Fin n → ℝ}
    (h12 : ∀ i, ρ₁ i < ρ₂ i) (hlo : ∀ i, holeRadius g < (3 * ρ₁ i - ρ₂ i) / 2)
    (hhi : ∀ i, (3 * ρ₂ i - ρ₁ i) / 2 ≤ 2 * holeRadius g)
    (hsep : ∀ i j, i ≠ j → k i = k j → ρ₂ i < ρ₁ j ∨ ρ₂ j < ρ₁ i) :
    AnnuliInRegion g (fun i => (holeCentre g (k i) : ℂ)) ρ₁ ρ₂ where
  pos i := by
    have := holeRadius_pos (Fin.pos (k i))
    linarith [h12 i, hlo i]
  lt := h12
  disjoint i j z hi1 hi2 hj1 hj2 := by
    by_contra hij
    by_cases hk : k i = k j
    · rcases hsep i j hij hk with h | h
      · rw [hk] at hi2
        linarith
      · rw [hk] at hi1
        linarith
    · have hd := two_div_le_abs_centre_sub hk
      have hρ := holeRadius_pos (Fin.pos (k i))
      have h6 : 2 / (g : ℝ) = 6 * holeRadius g := by
        have : (0 : ℝ) < g := Nat.cast_pos.2 (Fin.pos (k i))
        unfold holeRadius
        field_simp
        norm_num
      have hnorm : ‖(holeCentre g (k i) : ℂ) - (holeCentre g (k j) : ℂ)‖ =
          |holeCentre g (k i) - holeCentre g (k j)| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have htri : ‖(holeCentre g (k i) : ℂ) - (holeCentre g (k j) : ℂ)‖ ≤
          ‖z - (holeCentre g (k i) : ℂ)‖ + ‖z - (holeCentre g (k j) : ℂ)‖ := by
        have := norm_sub_le (z - (holeCentre g (k j) : ℂ)) (z - (holeCentre g (k i) : ℂ))
        rw [sub_sub_sub_cancel_left] at this
        linarith
      have hd' : 6 * holeRadius g ≤ |holeCentre g (k i) - holeCentre g (k j)| := by
        rw [← h6]
        exact hd
      rw [hnorm] at htri
      linarith [h12 i, h12 j, hhi i, hhi j]
  profile_pos i _ h1 h2 :=
    profile_pos_of_norm_sub_holeCentre (k i) (lt_of_lt_of_le (hlo i) h1) (h2.trans (hhi i))

/-! ### The two links of the model -/

/-- The planar annulus of the link `u` of the model: the round annulus about `x₀` between the
radii `26/5 ρ` and `11/2 ρ`, which runs round the holes `0` and `1`. -/
def neckAnnulus (g : ℕ) : Set ℂ :=
  {w | 26 / 5 * holeRadius g ≤ ‖w - (neckCentre g : ℂ)‖ ∧
    ‖w - (neckCentre g : ℂ)‖ ≤ 11 / 2 * holeRadius g}

/-- The planar annuli of the link `v` of the model: the round annuli about the centres of the
holes `0` and `1` between the radii `6/5 ρ` and `7/5 ρ`. -/
def holeAnnuli (g : ℕ) : Set ℂ :=
  {w | ∃ i : Fin 2, 6 / 5 * holeRadius g ≤ ‖w - (holeCentre g i : ℂ)‖ ∧
    ‖w - (holeCentre g i : ℂ)‖ ≤ 7 / 5 * holeRadius g}

/-- The annulus of `u` is an annulus of the region of the sheets. -/
theorem annuliInRegion_neckAnnulus {g : ℕ} (hg : 2 ≤ g) :
    AnnuliInRegion g (fun _ : Fin 1 => (neckCentre g : ℂ)) (fun _ => 26 / 5 * holeRadius g)
      (fun _ => 11 / 2 * holeRadius g) := by
  have hρ := holeRadius_pos (by omega : 0 < g)
  exact annuliInRegion_neck hg (by linarith) (by linarith) (by linarith)

/-- The annuli of `v` are annuli of the region of the sheets. -/
theorem annuliInRegion_holeAnnuli {g : ℕ} (hg : 2 ≤ g) :
    AnnuliInRegion g (fun i : Fin 2 => (holeCentre g i : ℂ)) (fun _ => 6 / 5 * holeRadius g)
      (fun _ => 7 / 5 * holeRadius g) := by
  have hρ := holeRadius_pos (by omega : 0 < g)
  exact annuliInRegion_holes (fun i : Fin 2 => Fin.castLE hg i) (fun _ => by linarith)
    (fun _ => by linarith) (fun _ => by linarith)
    (fun i j hij h => absurd (Fin.castLE_injective hg h) hij)

/-- The annuli of `v` stay away from the neck: their points are at least `8/5 ρ` to the left or
to the right of `x₀`. -/
theorem le_abs_re_sub_of_mem_holeAnnuli {g : ℕ} (hg : 2 ≤ g) {w : ℂ} (hw : w ∈ holeAnnuli g) :
    8 / 5 * holeRadius g ≤ |w.re - neckCentre g| := by
  have hg0 : 0 < g := by omega
  obtain ⟨i, -, hi⟩ := hw
  have hre : |w.re - holeCentre g i| ≤ 7 / 5 * holeRadius g := by
    have h := Complex.abs_re_le_norm (w - (holeCentre g i : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re] at h
    exact h.trans hi
  obtain ⟨h1, h2⟩ := abs_le.1 hre
  have hcases : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by omega
  rcases hcases with h0 | h0
  · rw [h0, holeCentre_zero hg0] at h1 h2
    rw [le_abs]
    right
    linarith
  · rw [h0, holeCentre_one hg0] at h1 h2
    rw [le_abs]
    left
    linarith

/-- The annulus of `u` stays away from the bridge: its points with `|y| ≤ ρ` are at least `5 ρ`
to the left or to the right of `x₀`. -/
theorem le_abs_re_sub_of_mem_neckAnnulus {g : ℕ} (hg : 0 < g) {w : ℂ} (hw : w ∈ neckAnnulus g)
    (hy : |w.im| ≤ holeRadius g) : 5 * holeRadius g ≤ |w.re - neckCentre g| := by
  have hρ := holeRadius_pos hg
  have h1 : (26 / 5 * holeRadius g) ^ 2 ≤ ‖w - (neckCentre g : ℂ)‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) hρ.le) hw.1 2
  rw [sq_norm_sub_ofReal] at h1
  have h2 : w.im ^ 2 ≤ holeRadius g ^ 2 := by
    rw [← sq_abs w.im]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have h3 : (5 * holeRadius g) ^ 2 ≤ (w.re - neckCentre g) ^ 2 := by nlinarith
  have h4 := sq_le_sq.1 h3
  rwa [abs_of_pos (mul_pos (by norm_num) hρ)] at h4

/-- **The links `u` and `v` of the model.**  Let `g ≥ 2`, let `U` be an open subset of `ℝ³`
containing the standard surface of genus `g`, and `j` a map of the thickened surface into `ℝ³`
which is the inclusion at height `0`.  There are framed links `K 0`, `K 1` of the thickened
surface with shadows at height `0` and framed links `N 0`, `N 1` of `U` with `N i = j(K i)` as
sets, such that `N 0` is the lift to the upper sheet of the annulus round the holes `0` and `1`
and `N 1` the lift of the two annuli round the hole `0` and round the hole `1`. -/
theorem exists_model_links {g : ℕ} (hg : 2 ≤ g)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : Surface.standard g ⊆ (U : Set (EuclideanSpace ℝ (Fin 3))))
    {j : Surface.standard g × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hj : ∀ p : Surface.standard g, j (p, 0) = p) :
    ∃ (K : Fin 2 → Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (QuantumRep.punctured (∅ : Set (Surface.standard g)) × ℝ))
      (N : Fin 2 → Skein.FramedLink (𝓡 3) U),
      (∀ i, QuantumRep.shadow (K i) ⊆ univ ×ˢ {0}) ∧
      (∀ i, Subtype.val '' (N i : Set U) = j '' QuantumRep.shadow (K i)) ∧
      Subtype.val '' (N 0 : Set U) = sheet g 1 '' neckAnnulus g ∧
      Subtype.val '' (N 1 : Set U) = sheet g 1 '' holeAnnuli g := by
  have hu := annuliInRegion_neckAnnulus hg
  have hv := annuliInRegion_holeAnnuli hg
  have hUu : ∀ (i : Fin 1) (p : ℝ × ℝ), sheet g 1 (Skein.clampBand
      (Skein.PlanarAnnuli.annulusBand (neckCentre g : ℂ) (26 / 5 * holeRadius g)
        (11 / 2 * holeRadius g)) p) ∈ U := fun i p =>
    hU (sheet_mem_carrier (one_pow 2) (mem_sheetRegion.1 (hu.clampBand_mem i p)).le)
  have hUv : ∀ (i : Fin 2) (p : ℝ × ℝ), sheet g 1 (Skein.clampBand
      (Skein.PlanarAnnuli.annulusBand (holeCentre g i : ℂ) (6 / 5 * holeRadius g)
        (7 / 5 * holeRadius g)) p) ∈ U := fun i p =>
    hU (sheet_mem_carrier (one_pow 2) (mem_sheetRegion.1 (hv.clampBand_mem i p)).le)
  obtain ⟨Ku, Nu, hKu, hNu, hNu'⟩ :=
    exists_flat_links hu.isBandFamily_clampBand hu.clampBand_mem hUu hj
  obtain ⟨Kv, Nv, hKv, hNv, hNv'⟩ :=
    exists_flat_links hv.isBandFamily_clampBand hv.clampBand_mem hUv hj
  rw [hu.bandSet_clampBand] at hNu'
  rw [hv.bandSet_clampBand] at hNv'
  refine ⟨![Ku, Kv], ![Nu, Nv], ?_, ?_, ?_, hNv'⟩
  · intro i
    fin_cases i
    · exact hKu
    · exact hKv
  · intro i
    fin_cases i
    · exact hNu
    · exact hNv
  · refine hNu'.trans (congrArg (fun T => sheet g 1 '' T) ?_)
    ext w
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩

end Surface.StandardModel
