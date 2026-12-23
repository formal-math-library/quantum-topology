/-
A radial vortex at nearby radii.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ProfileBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexDeficit
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexFactors

/-!
# A radial vortex at nearby radii

The explicit field near a line of zeros of the perturbation contains a radial vortex at the distance
`s`, which is near the distance `y` from the line. We compare both.

## Main results

* `SeibergWitten.VortexSurface.HasRadialBounds.abs_sub_le`: a radial vortex at two radii.
* `SeibergWitten.ZeroLine.abs_slope_sub_le`, `SeibergWitten.ZeroLine.abs_profile_sub_le`,
  `SeibergWitten.ZeroLine.abs_inv_profile_sub_le`: the connection and the two parts of the spinor.
-/

open SeibergWitten.VortexLine Set

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Functions of the radius at two radii. -/
private theorem abs_sub_le_of_deriv {F F' : ℝ → ℝ} {a b K : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hF : ∀ r, 0 < r → HasDerivAt F (F' r) r) (hK : ∀ r ∈ Icc a b, |F' r| ≤ K) :
    |F b - F a| ≤ K * (b - a) := by
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => (hF r (ha.trans_le hr.1)).hasDerivWithinAt) hK ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] at h

/-- A radial vortex at two radii. -/
theorem HasRadialBounds.abs_sub_le {g : ℂ → ℝ} {C δ a b : ℝ} (hg : IsProfile (1 / 2) g)
    (hC : HasRadialBounds g C δ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2 * a) :
    |Real.exp (g b) - Real.exp (g a)| ≤ 4 * C ^ 2 / (1 + b) ^ 2 * (b - a) ∧
      |Real.exp (-g b) - Real.exp (-g a)| ≤ C ^ 2 * (b - a) ∧
        |b ^ 2 * slope g b - a ^ 2 * slope g a| ≤ 2 * C / (1 + b) * (b - a) := by
  have hC0 := hC.nonneg
  have hb0 : 0 < b := ha.trans_le hab
  have hr {r : ℝ} (hr : r ∈ Icc a b) : 0 < r ∧ 1 + b ≤ 2 * (1 + r) :=
    ⟨ha.trans_le hr.1, by linarith [hr.1]⟩
  refine ⟨abs_sub_le_of_deriv ha hab (fun r hr => (hasDerivAt_profile hg hr).exp) fun r h => ?_,
    abs_sub_le_of_deriv ha hab (fun r hr => (hasDerivAt_profile hg hr).fun_neg.exp) fun r h => ?_,
    ?_⟩
  · obtain ⟨h1, h2⟩ := hr h
    have h3 := hC.mul_exp_le r h1.le
    have h4 := hC.mul_slope_le r h1.le
    rw [abs_mul, abs_mul, abs_of_pos h1, abs_of_pos (Real.exp_pos _), le_div_iff₀ (by positivity)]
    calc Real.exp (g r) * (r * |slope g r|) * (1 + b) ^ 2
      _ ≤ Real.exp (g r) * ((1 + r) * |slope g r|) * (2 * (1 + r)) ^ 2 := by gcongr; simp
      _ = 4 * (((1 + r) * Real.exp (g r)) * ((1 + r) ^ 2 * |slope g r|)) := by ring
      _ ≤ 4 * (C * C) := by gcongr
      _ = 4 * C ^ 2 := by ring
  · obtain ⟨h1, h2⟩ := hr h
    have h3 := hC.radius_mul_exp_neg_mul_slope_le h1.le
    rw [abs_mul, abs_neg, abs_mul, abs_of_pos h1, abs_of_pos (Real.exp_pos _)]
    linarith
  · rw [abs_sub_comm, ← neg_sub_neg]
    refine abs_sub_le_of_deriv (F := fun r => -(r ^ 2 * slope g r)) ha hab
      (fun r hr => hasDerivAt_sq_mul_slope hg hr) fun r h => ?_
    obtain ⟨h1, h2⟩ := hr h
    have h3 := hC.one_sub_nonneg r h1.le
    have h4 := hC.mul_one_sub_le r h1.le
    have h5 := hC.exp_neg_le_one h1.le
    rw [abs_of_nonneg (mul_nonneg (by positivity) h3), le_div_iff₀ (by positivity)]
    calc 1 / 2 * r * (1 - (r * Real.exp (g r)) ^ 2) * (1 + b)
      _ ≤ 1 / 2 * (1 + r) * (1 - (r * Real.exp (g r)) ^ 2) * (2 * (1 + r)) := by gcongr; simp
      _ = (1 + r) ^ 2 * (1 - (r * Real.exp (g r)) ^ 2) := by ring
      _ ≤ (1 + r) ^ 4 * (1 - (r * Real.exp (g r)) ^ 2) := by gcongr <;> linarith
      _ ≤ C * Real.exp (-(δ * r)) := h4
      _ ≤ C * 1 := by gcongr
      _ ≤ 2 * C := by linarith

end SeibergWitten.VortexSurface

namespace SeibergWitten.ZeroLine

open SeibergWitten.VortexSurface

/-- The length of the section near the ray. -/
private theorem radius_bounds {M y L s : ℝ} (hy : 0 < y) (hM : 8 * (M * y) ^ 2 ≤ 1)
    (hL : L = √(1 + 4 * (M * y) ^ 2)) (hs : 0 ≤ s) (hsL : s ^ 2 * (L * (L + 1)) = 2 * y ^ 2) :
    1 ≤ L ∧ L ≤ 2 ∧ L - 1 ≤ 2 * (M * y) ^ 2 ∧ 0 < s ∧ s ≤ y ∧ y ≤ 2 * s ∧
      y - s ≤ 3 * (M * y) ^ 2 * y := by
  have h1 : L ^ 2 = 1 + 4 * (M * y) ^ 2 := by rw [hL, Real.sq_sqrt (by positivity)]
  have h2 : 1 ≤ L := by
    rw [hL]
    exact Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (M * y)])
  have h3 : L ≤ 2 := by nlinarith
  have h4 : 0 < s := by
    refine hs.lt_of_ne' fun h => ?_
    rw [h] at hsL
    nlinarith [pow_pos hy 2]
  have h5 : s ≤ y := by
    refine abs_le_of_sq_le_sq' ?_ hy.le |>.2
    nlinarith [mul_le_mul_of_nonneg_left (show 2 ≤ L * (L + 1) by nlinarith) (sq_nonneg s)]
  have h6 : y ^ 2 - s ^ 2 ≤ 3 * (M * y) ^ 2 * y ^ 2 := by
    have h7 : 0 ≤ (L - 1) * (3 * (L * (L + 1) ^ 2) - 4 * (L + 2)) :=
      mul_nonneg (by linarith) (by nlinarith [sq_nonneg (L - 1)])
    have h8 : (y ^ 2 - s ^ 2) * (L * (L + 1)) ≤ 3 * (M * y) ^ 2 * y ^ 2 * (L * (L + 1)) := by
      have h9 : 4 * (M * y) ^ 2 = L ^ 2 - 1 := by linarith
      nlinarith [mul_nonneg h7 (sq_nonneg y)]
    exact le_of_mul_le_mul_right h8 (by positivity)
  have h7 : y - s ≤ 3 * (M * y) ^ 2 * y := by
    refine le_of_mul_le_mul_right ?_ hy
    nlinarith
  refine ⟨h2, h3, by nlinarith, h4, h5, ?_, h7⟩
  nlinarith

section Near

variable {g : ℂ → ℝ} {C δ M y L s ρ : ℝ} (hg : IsProfile (1 / 2) g) (hC : HasRadialBounds g C δ)
  (hy : 0 < y) (hM : 8 * (M * y) ^ 2 ≤ 1) (hL : L = √(1 + 4 * (M * y) ^ 2)) (hs : 0 ≤ s)
  (hsL : s ^ 2 * (L * (L + 1)) = 2 * y ^ 2) (hρ : 0 < ρ)
include hg hC hy hM hL hs hsL hρ

/-- The connection of the vortex near the ray. -/
theorem abs_slope_sub_le : |-((ρ * s) ^ 2 * VortexSurface.slope g (ρ * s)) * ((L + 1) / (2 * L)) +
    (ρ * y) ^ 2 * VortexSurface.slope g (ρ * y)| ≤ 7 * C * (M * y) ^ 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := radius_bounds hy hM hL hs hsL
  obtain ⟨-, -, h8⟩ := hC.abs_sub_le hg (mul_pos hρ h4) (mul_le_mul_of_nonneg_left h5 hρ.le)
    (by nlinarith)
  obtain ⟨h9, h10⟩ := sq_mul_slope_mem hg (by norm_num) hC (mul_pos hρ h4).le
  have hC1 := hC.one_le
  have hL0 : 0 < L := by linarith
  have hy0 : 0 < ρ * y := mul_pos hρ hy
  have h11 : 2 * C / (1 + ρ * y) * (ρ * y - ρ * s) ≤ 6 * C * (M * y) ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h12 := mul_le_mul_of_nonneg_left h7 hρ.le
    have h13 : 0 ≤ 6 * C * (M * y) ^ 2 := by positivity
    nlinarith
  generalize (ρ * s) ^ 2 * VortexSurface.slope g (ρ * s) = A at *
  generalize (ρ * y) ^ 2 * VortexSurface.slope g (ρ * y) = B at *
  have h12 : -A * ((L + 1) / (2 * L)) + B = (B - A) + A * ((L - 1) / (2 * L)) := by
    field_simp
    ring
  have h13 : |A * ((L - 1) / (2 * L))| ≤ (M * y) ^ 2 := by
    rw [abs_mul, abs_of_nonpos h10, abs_of_nonneg (div_nonneg (by linarith) (by linarith)),
      ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (M * y)]
  rw [h12]
  refine (abs_add_le _ _).trans ((add_le_add (h8.trans h11) h13).trans ?_)
  nlinarith [sq_nonneg (M * y)]

/-- The large part of the vortex near the ray. -/
theorem abs_profile_sub_le : |√L * (ρ ^ 2 * Real.exp (g (ρ * s : ℝ)) / L -
    (1 - (ρ * s * Real.exp (g (ρ * s : ℝ))) ^ 2) * Real.exp (-g (ρ * s : ℝ)) * M ^ 2 / L) -
      ρ ^ 2 * Real.exp (g (ρ * y : ℝ))| ≤ 15 * C ^ 2 * M ^ 2 * (1 + ρ * y) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := radius_bounds hy hM hL hs hsL
  obtain ⟨h8, -, -⟩ := hC.abs_sub_le hg (mul_pos hρ h4) (mul_le_mul_of_nonneg_left h5 hρ.le)
    (by nlinarith)
  have hC1 := hC.one_le
  have hL0 : 0 < L := by linarith
  have hy0 : 0 < ρ * y := mul_pos hρ hy
  have hs0 := mul_pos hρ h4
  have h9 := hC.one_sub_mul_exp_neg_le_const hs0.le
  have h10 := hC.one_sub_mul_exp_neg_nonneg hs0.le
  have h11 := hC.mul_exp_le _ hy0.le
  obtain ⟨q, hq⟩ : ∃ q, q = √L / L := ⟨_, rfl⟩
  have hq1 : q ≤ 1 := by
    rw [hq, div_le_one hL0]
    exact Real.sqrt_le_iff.2 ⟨hL0.le, by nlinarith⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hq2 : 1 - q ≤ 2 * (M * y) ^ 2 := by
    refine le_trans ?_ h3
    have h12 : L * q ^ 2 = 1 := by
      rw [hq, div_pow, Real.sq_sqrt hL0.le]
      field_simp
    nlinarith [mul_nonneg hq0 (sub_nonneg.2 hq1), mul_nonneg (mul_nonneg (sub_nonneg.2 h1)
      (sub_nonneg.2 hq1)) (add_nonneg zero_le_one hq0)]
  have hys : 0 ≤ ρ * y - ρ * s := sub_nonneg.2 (mul_le_mul_of_nonneg_left h5 hρ.le)
  have h12 : |ρ ^ 2 * (Real.exp (g (ρ * s : ℝ)) - Real.exp (g (ρ * y : ℝ))) * q| ≤
      12 * C ^ 2 * M ^ 2 * (1 + ρ * y) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_nonneg (sq_nonneg ρ), abs_sub_comm]
    calc ρ ^ 2 * |Real.exp (g (ρ * y : ℝ)) - Real.exp (g (ρ * s : ℝ))| * q
      _ ≤ ρ ^ 2 * (4 * C ^ 2 / (1 + ρ * y) ^ 2 * (ρ * y - ρ * s)) * 1 := by gcongr
      _ = ρ ^ 2 * (4 * C ^ 2 / (1 + ρ * y) ^ 2 * (ρ * (y - s))) := by ring
      _ ≤ ρ ^ 2 * (4 * C ^ 2 / (1 + ρ * y) ^ 2 * (ρ * (3 * (M * y) ^ 2 * y))) := by gcongr
      _ = 12 * C ^ 2 * M ^ 2 * ((ρ * y) ^ 3 / (1 + ρ * y) ^ 2) := by ring
      _ ≤ 12 * C ^ 2 * M ^ 2 * (1 + ρ * y) := by
        gcongr
        rw [div_le_iff₀ (by positivity), ← pow_succ']
        exact pow_le_pow_left₀ hy0.le (by linarith) 3
  have h13 : |ρ ^ 2 * Real.exp (g (ρ * y : ℝ)) * (q - 1)| ≤ 2 * C ^ 2 * M ^ 2 * (1 + ρ * y) := by
    rw [abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hq1), abs_of_nonneg (by positivity)]
    calc ρ ^ 2 * Real.exp (g (ρ * y : ℝ)) * (1 - q)
      _ ≤ ρ ^ 2 * Real.exp (g (ρ * y : ℝ)) * (2 * (M * y) ^ 2) := by gcongr
      _ = 2 * M ^ 2 * (ρ * y * ((ρ * y) * Real.exp (g (ρ * y : ℝ)))) := by ring
      _ ≤ 2 * M ^ 2 * ((1 + ρ * y) * C) := by
        gcongr
        · linarith
        · exact (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans h11
      _ ≤ 2 * M ^ 2 * ((1 + ρ * y) * C ^ 2) := by gcongr; nlinarith
      _ = 2 * C ^ 2 * M ^ 2 * (1 + ρ * y) := by ring
  have h14 : |(1 - (ρ * s * Real.exp (g (ρ * s : ℝ))) ^ 2) * Real.exp (-g (ρ * s : ℝ)) *
      M ^ 2 * q| ≤ C ^ 2 * M ^ 2 * (1 + ρ * y) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_nonneg (sq_nonneg M), abs_of_nonneg h10]
    have h15 := mul_le_mul (mul_le_mul_of_nonneg_right h9 (sq_nonneg M)) hq1 hq0 (by positivity)
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg C) (sq_nonneg M)) hy0.le]
  generalize (1 - (ρ * s * Real.exp (g (ρ * s : ℝ))) ^ 2) * Real.exp (-g (ρ * s : ℝ)) = N at *
  have h15 : √L * (ρ ^ 2 * Real.exp (g (ρ * s : ℝ)) / L - N * M ^ 2 / L) -
      ρ ^ 2 * Real.exp (g (ρ * y : ℝ)) =
        ρ ^ 2 * (Real.exp (g (ρ * s : ℝ)) - Real.exp (g (ρ * y : ℝ))) * q +
          ρ ^ 2 * Real.exp (g (ρ * y : ℝ)) * (q - 1) - N * M ^ 2 * q := by
    rw [hq]
    ring
  rw [h15]
  refine (abs_sub _ _).trans
    ((add_le_add ((abs_add_le _ _).trans (add_le_add h12 h13)) h14).trans_eq ?_)
  ring

/-- The small part of the vortex near the ray. -/
theorem abs_inv_profile_sub_le : |√L * (Real.exp (-g (ρ * s : ℝ)) *
    (1 - (1 - (ρ * s * Real.exp (g (ρ * s : ℝ))) ^ 2) * ((L - 1) / (2 * L)))) -
      Real.exp (-g (ρ * y : ℝ))| ≤ 7 * C ^ 2 * (M * y) ^ 2 * (1 + ρ * y) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := radius_bounds hy hM hL hs hsL
  obtain ⟨-, h8, -⟩ := hC.abs_sub_le hg (mul_pos hρ h4) (mul_le_mul_of_nonneg_left h5 hρ.le)
    (by nlinarith)
  have hC1 := hC.one_le
  have hL0 : 0 < L := by linarith
  have hy0 : 0 < ρ * y := mul_pos hρ hy
  have hs0 := mul_pos hρ h4
  have h9 := hC.one_sub_mul_exp_neg_le_const hs0.le
  have h10 := hC.one_sub_mul_exp_neg_nonneg hs0.le
  have h11 := hC.exp_neg_le _ hs0.le
  have h12 : √L ≤ L := Real.sqrt_le_iff.2 ⟨hL0.le, by nlinarith⟩
  have h13 : 1 ≤ √L := Real.one_le_sqrt.2 h1
  have h14 : |(√L - 1) * Real.exp (-g (ρ * s : ℝ))| ≤ 2 * C ^ 2 * (M * y) ^ 2 * (1 + ρ * y) := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 h13), abs_of_pos (Real.exp_pos _)]
    calc (√L - 1) * Real.exp (-g (ρ * s : ℝ))
      _ ≤ 2 * (M * y) ^ 2 * (C * (1 + ρ * s)) := by gcongr; linarith
      _ ≤ 2 * (M * y) ^ 2 * (C ^ 2 * (1 + ρ * y)) := by gcongr; nlinarith
      _ = 2 * C ^ 2 * (M * y) ^ 2 * (1 + ρ * y) := by ring
  have h15 : |Real.exp (-g (ρ * s : ℝ)) - Real.exp (-g (ρ * y : ℝ))| ≤
      3 * C ^ 2 * (M * y) ^ 2 * (1 + ρ * y) := by
    rw [abs_sub_comm]
    calc |Real.exp (-g (ρ * y : ℝ)) - Real.exp (-g (ρ * s : ℝ))|
      _ ≤ C ^ 2 * (ρ * y - ρ * s) := h8
      _ = C ^ 2 * (ρ * (y - s)) := by ring
      _ ≤ C ^ 2 * (ρ * (3 * (M * y) ^ 2 * y)) := by gcongr
      _ = 3 * C ^ 2 * (M * y) ^ 2 * (ρ * y) := by ring
      _ ≤ 3 * C ^ 2 * (M * y) ^ 2 * (1 + ρ * y) := by gcongr; linarith
  have h16 : |(1 - (ρ * s * Real.exp (g (ρ * s : ℝ))) ^ 2) * Real.exp (-g (ρ * s : ℝ)) *
      (√L / L * ((L - 1) / 2))| ≤ 2 * C ^ 2 * (M * y) ^ 2 * (1 + ρ * y) := by
    have h17 : √L / L ≤ 1 := (div_le_one hL0).2 h12
    have h18 : 0 ≤ (L - 1) / 2 := by linarith
    rw [abs_of_nonneg (mul_nonneg h10 (by positivity))]
    calc (1 - (ρ * s * Real.exp (g (ρ * s : ℝ))) ^ 2) * Real.exp (-g (ρ * s : ℝ)) *
          (√L / L * ((L - 1) / 2))
      _ ≤ C ^ 2 * (1 * (2 * (M * y) ^ 2)) := by gcongr; linarith
      _ = 2 * C ^ 2 * (M * y) ^ 2 * 1 := by ring
      _ ≤ 2 * C ^ 2 * (M * y) ^ 2 * (1 + ρ * y) := by gcongr; linarith
  have h17 : √L * (Real.exp (-g (ρ * s : ℝ)) *
      (1 - (1 - (ρ * s * Real.exp (g (ρ * s : ℝ))) ^ 2) * ((L - 1) / (2 * L)))) -
        Real.exp (-g (ρ * y : ℝ)) = (√L - 1) * Real.exp (-g (ρ * s : ℝ)) +
          (Real.exp (-g (ρ * s : ℝ)) - Real.exp (-g (ρ * y : ℝ))) -
            (1 - (ρ * s * Real.exp (g (ρ * s : ℝ))) ^ 2) * Real.exp (-g (ρ * s : ℝ)) *
              (√L / L * ((L - 1) / 2)) := by
    field_simp
    ring
  rw [h17]
  refine (abs_sub _ _).trans
    ((add_le_add ((abs_add_le _ _).trans (add_le_add h14 h15)) h16).trans_eq ?_)
  ring

end Near

end SeibergWitten.ZeroLine
