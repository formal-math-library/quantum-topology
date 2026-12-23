import Canon.Lemmas.SurfaceSubgroups.GoodPants.Tent
import Canon.Lemmas.SurfaceSubgroups.Matching.Feet
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Bumps for the feet on an axis

The product of two tents in the coordinates of the torus of periods `τ` and `2πi`, carried to the
punctured plane by the exponential, is a Lipschitz bump near one. Summing it over the translates
by the multiples of `τ` gives the product of the periodic tents.

## Main results

* `Hyperbolic.GoodPants.tsum_footBump`: the periodisation.
* `Hyperbolic.GoodPants.abs_footBump_sub_le`: the Lipschitz bound.
* `Hyperbolic.GoodPants.tsum_plateau_le`: a bump near one has boundedly many translates at a point.
-/

open Complex Finset
open SurfaceSubgroups.Matching (coords coords_spec)

noncomputable section

namespace Hyperbolic.GoodPants

/-- The bump equal to one within `ρ / 2` of one and supported within `ρ` of one. -/
def plateau (ρ : ℝ) (z : ℂ) : ℝ :=
  min 1 (max 0 (2 - 2 * ‖z - 1‖ / ρ))

theorem plateau_nonneg (ρ : ℝ) (z : ℂ) : 0 ≤ plateau ρ z :=
  le_min zero_le_one (le_max_left _ _)

theorem plateau_le_one (ρ : ℝ) (z : ℂ) : plateau ρ z ≤ 1 := min_le_left _ _

theorem abs_plateau_le_one (ρ : ℝ) (z : ℂ) : |plateau ρ z| ≤ 1 :=
  (abs_of_nonneg (plateau_nonneg ρ z)).trans_le (plateau_le_one ρ z)

theorem plateau_eq_one {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (h : ‖z - 1‖ ≤ ρ / 2) : plateau ρ z = 1 := by
  have : 2 * ‖z - 1‖ / ρ ≤ 1 := (div_le_one hρ).2 (by linarith)
  exact min_eq_left (le_max_of_le_right (by linarith))

theorem norm_sub_one_le_of_plateau_ne_zero {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (h : plateau ρ z ≠ 0) :
    ‖z - 1‖ ≤ ρ := by
  by_contra hlt
  have : 2 ≤ 2 * ‖z - 1‖ / ρ := (le_div_iff₀ hρ).2 (by linarith [not_le.1 hlt])
  exact h (by rw [plateau, max_eq_left (by linarith), min_eq_right zero_le_one])

/-- The plateau is Lipschitz. -/
theorem abs_plateau_sub_le {ρ : ℝ} (hρ : 0 < ρ) (z z' : ℂ) :
    |plateau ρ z - plateau ρ z'| ≤ 2 / ρ * ‖z - z'‖ := by
  refine (abs_min_sub_min_le_max 1 _ 1 _).trans (max_le (by simp; positivity) ?_)
  refine (abs_max_sub_max_le_max 0 _ 0 _).trans (max_le (by simp; positivity) ?_)
  rw [show 2 - 2 * ‖z - 1‖ / ρ - (2 - 2 * ‖z' - 1‖ / ρ) = 2 / ρ * (‖z' - 1‖ - ‖z - 1‖) by ring,
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / ρ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [abs_sub_comm]
  simpa using abs_norm_sub_norm_le (z - 1) (z' - 1)

variable {τ : ℂ}

/-- The coordinates are additive. -/
theorem coords_add (τ z w : ℂ) : coords τ (z + w) = coords τ z + coords τ w := by
  refine Prod.ext ?_ ?_ <;> simp [coords] <;> ring

/-- The coordinates of a point of the lattice plus a real combination. -/
theorem coords_combination (hτ : τ.re ≠ 0) (x y : ℝ) :
    coords τ ((x : ℂ) * τ + (y : ℂ) * (2 * Real.pi * I)) = (x, y) := by
  have := Real.pi_ne_zero
  refine Prod.ext ?_ ?_ <;> simp [coords] <;> field_simp
  ring

/-- A number is bounded by its coordinates. -/
theorem norm_le_coords (hτ : τ.re ≠ 0) (z : ℂ) :
    ‖z‖ ≤ |(coords τ z).1| * ‖τ‖ + |(coords τ z).2| * (2 * Real.pi) := by
  conv_lhs => rw [← coords_spec hτ z]
  refine (norm_add_le _ _).trans_eq ?_
  simp [abs_of_pos Real.pi_pos]

/-- The second coordinate is bounded by the imaginary part and the first coordinate. -/
theorem abs_coords_snd_le (τ z : ℂ) :
    |(coords τ z).2| * (2 * Real.pi) ≤ |z.im| + |(coords τ z).1| * ‖τ‖ := by
  rw [coords, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
    div_mul_cancel₀ _ (by positivity)]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_im_le_norm τ) (abs_nonneg _)

/-- The logarithm is two-Lipschitz near one. -/
theorem norm_log_sub_log_le {x y : ℂ} (hx : ‖x - 1‖ < 1 / 4) (hy : ‖y - 1‖ < 1 / 4) :
    ‖log x - log y‖ ≤ 2 * ‖x - y‖ := by
  have hre : ∀ z ∈ Metric.ball (1 : ℂ) (1 / 4), 3 / 4 ≤ z.re := fun z hz => by
    have h : |(z - 1).re| ≤ 1 / 4 :=
      (abs_re_le_norm (z - 1)).trans (mem_ball_iff_norm.1 hz).le
    simp only [sub_re, one_re] at h
    linarith [(abs_le.1 h).1]
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun z => z⁻¹)
    (fun z hz => ((Complex.hasStrictDerivAt_log
      (Or.inl (by linarith [hre z hz]))).hasDerivAt.hasDerivWithinAt))
    (fun z hz => ?_) (convex_ball 1 (1 / 4)) (mem_ball_iff_norm.2 hy) (mem_ball_iff_norm.2 hx)
  rw [norm_inv]
  exact (inv_le_comm₀ (lt_of_lt_of_le (by norm_num) ((hre z hz).trans (re_le_norm z)))
    (by norm_num)).2 (le_trans (by norm_num) ((hre z hz).trans (re_le_norm z)))

/-- The product of two tents in the coordinates of the logarithm, near one. -/
def footBump (τ : ℂ) (Q₁ Q₂ : ℕ) (ζ : ℂ) : ℝ :=
  if ‖ζ - 1‖ < 1 / 4 then
    tent (Q₁ * (coords τ (log ζ)).1) * tent (Q₂ * (coords τ (log ζ)).2) else 0

theorem footBump_nonneg (τ : ℂ) (Q₁ Q₂ : ℕ) (ζ : ℂ) : 0 ≤ footBump τ Q₁ Q₂ ζ := by
  unfold footBump
  split_ifs
  · exact mul_nonneg (tent_nonneg _) (tent_nonneg _)
  · exact le_rfl

theorem abs_footBump_le_one (τ : ℂ) (Q₁ Q₂ : ℕ) (ζ : ℂ) : |footBump τ Q₁ Q₂ ζ| ≤ 1 := by
  rw [abs_of_nonneg (footBump_nonneg τ Q₁ Q₂ ζ)]
  unfold footBump
  split_ifs
  · exact mul_le_one₀ (tent_le_one _) (tent_nonneg _) (tent_le_one _)
  · exact zero_le_one

variable {Q₁ Q₂ : ℕ}

/-- Coordinates inside the tents give a number near zero. -/
theorem norm_le_of_tent_ne_zero (hτ : τ.re ≠ 0) (hQ₁ : 0 < Q₁) (hQ₂ : 0 < Q₂)
    (hsmall : ‖τ‖ / Q₁ + 2 * Real.pi / Q₂ ≤ 1 / 16) {z : ℂ}
    (h₁ : tent (Q₁ * (coords τ z).1) ≠ 0) (h₂ : tent (Q₂ * (coords τ z).2) ≠ 0) :
    ‖z‖ ≤ 1 / 16 := by
  have key : ∀ (Q : ℕ) (x : ℝ), 0 < Q → tent (Q * x) ≠ 0 → |x| ≤ 1 / Q := fun Q x hQ hx => by
    have := (abs_lt_one_of_tent_ne_zero hx).le
    rw [abs_mul, Nat.abs_cast] at this
    rw [le_div_iff₀ (by exact_mod_cast hQ)]
    linarith
  refine (norm_le_coords hτ z).trans (le_trans ?_ hsmall)
  refine add_le_add ?_ ?_
  · rw [div_eq_mul_one_div, mul_comm ‖τ‖]
    exact mul_le_mul_of_nonneg_right (key _ _ hQ₁ h₁) (norm_nonneg _)
  · rw [div_eq_mul_one_div, mul_comm (2 * Real.pi)]
    exact mul_le_mul_of_nonneg_right (key _ _ hQ₂ h₂) (by positivity)

/-- The bump is supported within `1 / 8` of one. -/
theorem norm_sub_one_le_of_footBump_ne_zero (hτ : τ.re ≠ 0) (hQ₁ : 0 < Q₁) (hQ₂ : 0 < Q₂)
    (hsmall : ‖τ‖ / Q₁ + 2 * Real.pi / Q₂ ≤ 1 / 16) {ζ : ℂ} (h : footBump τ Q₁ Q₂ ζ ≠ 0) :
    ‖ζ - 1‖ ≤ 1 / 8 := by
  unfold footBump at h
  split_ifs at h with hζ
  · obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h
    have hz := norm_le_of_tent_ne_zero hτ hQ₁ hQ₂ hsmall h₁ h₂
    have hne : ζ ≠ 0 := fun e => by rw [e] at hζ; norm_num at hζ
    rw [← exp_log hne]
    exact (Complex.norm_exp_sub_one_le (hz.trans (by norm_num))).trans (by linarith)
  · exact absurd rfl h

/-- The bump is Lipschitz. -/
theorem abs_footBump_sub_le {c : ℝ} (hc : 0 < c) (hcτ : c ≤ τ.re) (hQ₁ : 0 < Q₁) (hQ₂ : 0 < Q₂)
    (hsmall : ‖τ‖ / Q₁ + 2 * Real.pi / Q₂ ≤ 1 / 16) (ζ ζ' : ℂ) :
    |footBump τ Q₁ Q₂ ζ - footBump τ Q₁ Q₂ ζ'| ≤
      (8 + 2 * (Q₁ / c + Q₂ * (1 + ‖τ‖ / c))) * ‖ζ - ζ'‖ := by
  have hτ : τ.re ≠ 0 := (hc.trans_le hcτ).ne'
  set L := 8 + 2 * ((Q₁ : ℝ) / c + Q₂ * (1 + ‖τ‖ / c))
  have hL : 8 ≤ L := le_add_of_nonneg_right (by positivity)
  have far : ∀ x y : ℂ, ‖x - 1‖ < 1 / 4 → ¬‖y - 1‖ < 1 / 4 →
      |footBump τ Q₁ Q₂ x - footBump τ Q₁ Q₂ y| ≤ L * ‖x - y‖ := by
    intro x y hx hy
    rw [show footBump τ Q₁ Q₂ y = 0 from if_neg hy, sub_zero]
    by_cases h : footBump τ Q₁ Q₂ x = 0
    · rw [h, abs_zero]; positivity
    have h8 := norm_sub_one_le_of_footBump_ne_zero hτ hQ₁ hQ₂ hsmall h
    have hd : 1 / 8 ≤ ‖x - y‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub y x (1 : ℂ)
      rw [norm_sub_rev y x] at this
      linarith [not_lt.1 hy]
    calc |footBump τ Q₁ Q₂ x| ≤ 8 * (1 / 8) := by
          rw [show (8 : ℝ) * (1 / 8) = 1 by norm_num]; exact abs_footBump_le_one ..
      _ ≤ L * ‖x - y‖ := by gcongr
  by_cases hζ : ‖ζ - 1‖ < 1 / 4 <;> by_cases hζ' : ‖ζ' - 1‖ < 1 / 4
  · set z := log ζ
    set z' := log ζ'
    have hlog : ‖z - z'‖ ≤ 2 * ‖ζ - ζ'‖ := norm_log_sub_log_le hζ hζ'
    have e : coords τ (z - z') = coords τ z - coords τ z' := by
      rw [eq_sub_iff_add_eq, ← coords_add, sub_add_cancel]
    have h1 : |(coords τ (z - z')).1| ≤ ‖z - z'‖ / c := by
      rw [coords, abs_div, abs_of_pos (hc.trans_le hcτ)]
      exact div_le_div₀ (norm_nonneg _) (abs_re_le_norm _) hc hcτ
    have h2 : |(coords τ (z - z')).2| ≤ ‖z - z'‖ * (1 + ‖τ‖ / c) := by
      refine le_trans (le_mul_of_one_le_right (abs_nonneg _)
        (show 1 ≤ 2 * Real.pi by linarith [Real.two_le_pi])) ?_
      refine (abs_coords_snd_le τ _).trans ?_
      calc |(z - z').im| + |(coords τ (z - z')).1| * ‖τ‖ ≤ ‖z - z'‖ + ‖z - z'‖ / c * ‖τ‖ := by
            gcongr; exact abs_im_le_norm _
        _ = _ := by ring
    rw [e] at h1 h2
    simp only [footBump, if_pos hζ, if_pos hζ']
    set a := tent (Q₁ * (coords τ z).1)
    set b := tent (Q₂ * (coords τ z).2)
    set a' := tent (Q₁ * (coords τ z').1)
    set b' := tent (Q₂ * (coords τ z').2)
    calc |a * b - a' * b'| = |(a - a') * b + a' * (b - b')| := by ring_nf
      _ ≤ |a - a'| * 1 + 1 * |b - b'| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        gcongr
        · exact (abs_of_nonneg (tent_nonneg _)).trans_le (tent_le_one _)
        · exact (abs_of_nonneg (tent_nonneg _)).trans_le (tent_le_one _)
      _ ≤ Q₁ * (‖z - z'‖ / c) + Q₂ * (‖z - z'‖ * (1 + ‖τ‖ / c)) := by
        rw [mul_one, one_mul]
        refine add_le_add ((abs_tent_sub_le _ _).trans ?_) ((abs_tent_sub_le _ _).trans ?_) <;>
          rw [← mul_sub, abs_mul, Nat.abs_cast] <;>
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _) <;> simpa
      _ = ((Q₁ : ℝ) / c + Q₂ * (1 + ‖τ‖ / c)) * ‖z - z'‖ := by ring
      _ ≤ ((Q₁ : ℝ) / c + Q₂ * (1 + ‖τ‖ / c)) * (2 * ‖ζ - ζ'‖) := by gcongr
      _ ≤ L * ‖ζ - ζ'‖ := by
        rw [← mul_assoc, mul_comm _ (2 : ℝ)]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (norm_nonneg _)
  · exact far _ _ hζ hζ'
  · rw [abs_sub_comm, norm_sub_rev]
    exact far _ _ hζ' hζ
  · simp only [footBump, if_neg hζ, if_neg hζ', sub_zero, abs_zero]
    positivity

/-- The bump at an exponential: a tent times a periodic tent. -/
theorem footBump_exp (hτ : τ.re ≠ 0) (hQ₁ : 0 < Q₁) (hQ₂ : 2 ≤ Q₂)
    (hsmall : ‖τ‖ / Q₁ + 2 * Real.pi / Q₂ ≤ 1 / 16) (f : ℂ) :
    footBump τ Q₁ Q₂ (exp f) =
      tent (Q₁ * (coords τ f).1) * tentPer Q₂ (coords τ f).2 := by
  have hturn : ∀ (z : ℂ) (j : ℤ),
      coords τ (z + j * (2 * Real.pi * I)) = ((coords τ z).1, (coords τ z).2 + j) := fun z j => by
    have h := coords_combination hτ 0 j
    simp only [ofReal_zero, zero_mul, zero_add, ofReal_intCast] at h
    rw [coords_add, h, Prod.mk_add_mk, add_zero]
  by_cases hu : tent (Q₁ * (coords τ f).1) = 0
  · rw [hu, zero_mul]
    unfold footBump
    split_ifs with h
    · obtain ⟨j, hj⟩ := exp_eq_exp_iff_exists_int.1 (exp_log (exp_ne_zero f))
      rw [hj, hturn, hu, zero_mul]
    · rfl
  have hu' : |(coords τ f).1| * ‖τ‖ ≤ 1 / 16 := by
    have h := (abs_lt_one_of_tent_ne_zero hu).le
    rw [abs_mul, Nat.abs_cast] at h
    have : |(coords τ f).1| ≤ 1 / Q₁ := by
      rw [le_div_iff₀ (by exact_mod_cast hQ₁)]; linarith
    calc |(coords τ f).1| * ‖τ‖ ≤ 1 / Q₁ * ‖τ‖ := by gcongr
      _ = ‖τ‖ / Q₁ := by ring
      _ ≤ 1 / 16 := le_trans (le_add_of_nonneg_right (by positivity)) hsmall
  unfold footBump
  split_ifs with h
  · obtain ⟨j, hj⟩ := exp_eq_exp_iff_exists_int.1 (exp_log (exp_ne_zero f))
    have hz : ‖log (exp f)‖ ≤ 3 / 8 := by
      have := Complex.norm_log_one_add_half_le_self (z := exp f - 1) (h.le.trans (by norm_num))
      rw [add_sub_cancel] at this
      linarith
    have hv : |(coords τ (log (exp f))).2| ≤ 1 / 2 := by
      have h1 := abs_coords_snd_le τ (log (exp f))
      rw [hj, hturn] at h1
      rw [← hj] at h1
      have h2 := (abs_im_le_norm (log (exp f))).trans hz
      rw [hj, hturn]
      nlinarith [abs_nonneg ((coords τ f).2 + j), Real.two_le_pi]
    rw [hj, hturn] at hv ⊢
    rw [tentPer_eq_tent hQ₂ (a := j) (hv.trans ?_)]
    have : (1 : ℝ) / Q₂ ≤ 1 / 2 := by gcongr; exact_mod_cast hQ₂
    linarith
  · refine (mul_eq_zero.2 (Or.inr ?_)).symm
    by_contra hv
    obtain ⟨a, ha⟩ := exists_of_tentPer_ne_zero hv
    have hne : tent (Q₂ * ((coords τ f).2 + a)) ≠ 0 := by
      rw [tent, max_eq_right (by linarith)]
      linarith
    have hz := norm_le_of_tent_ne_zero (z := f + a * (2 * Real.pi * I)) hτ hQ₁ (by omega) hsmall
      (by rw [hturn]; exact hu) (by rw [hturn]; exact hne)
    refine h ?_
    rw [show exp f = exp (f + a * (2 * Real.pi * I)) by
      rw [Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]]
    exact lt_of_le_of_lt (Complex.norm_exp_sub_one_le (hz.trans (by norm_num))) (by linarith)

/-- **The periodisation of the bump is a product of periodic tents.** -/
theorem tsum_footBump (hτ : τ.re ≠ 0) (hQ₁ : 2 ≤ Q₁) (hQ₂ : 2 ≤ Q₂)
    (hsmall : ‖τ‖ / Q₁ + 2 * Real.pi / Q₂ ≤ 1 / 16) (f : ℂ) :
    ∑' k : ℤ, footBump τ Q₁ Q₂ (exp (f + k * τ)) =
      tentPer Q₁ (coords τ f).1 * tentPer Q₂ (coords τ f).2 := by
  have hk : ∀ k : ℤ, coords τ (f + k * τ) = ((coords τ f).1 + k, (coords τ f).2) := fun k => by
    have h := coords_combination hτ k 0
    simp only [ofReal_zero, zero_mul, add_zero, ofReal_intCast] at h
    rw [coords_add, h, Prod.mk_add_mk, add_zero]
  simp only [footBump_exp hτ (by omega : 0 < Q₁) hQ₂ hsmall, hk]
  rw [tsum_mul_right]
  congr 1
  rw [tsum_eq_single (-round (coords τ f).1)]
  · simp [tentPer, sub_eq_add_neg]
  · intro k hk
    have h1 : (1 : ℝ) ≤ |((k + round (coords τ f).1 : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs fun e => hk (by omega)
    have h2 := abs_sub_round (coords τ f).1
    have h3 : 1 / 2 ≤ |(coords τ f).1 + k| := by
      have := abs_sub_abs_le_abs_sub ((k + round (coords τ f).1 : ℤ) : ℝ) ((coords τ f).1 + k)
      rw [show ((k + round (coords τ f).1 : ℤ) : ℝ) - ((coords τ f).1 + k) =
        -((coords τ f).1 - round (coords τ f).1) by push_cast; ring, abs_neg] at this
      linarith
    refine tent_eq_zero ?_
    rw [abs_mul, Nat.abs_cast]
    have : (2 : ℝ) ≤ Q₁ := by exact_mod_cast hQ₁
    nlinarith

/-- Boundedly many translates of a bump near one meet a point. -/
theorem tsum_plateau_le {c ρ : ℝ} (hc : 0 < c) (hcτ : c ≤ τ.re) (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 8)
    (f : ℂ) : ∑' k : ℤ, plateau ρ (exp (f + k * τ)) ≤ 1 / c + 1 := by
  have hτ : 0 < τ.re := hc.trans_le hcτ
  set lo := ⌈(-f.re - 1 / 2) / τ.re⌉
  set hi := ⌊(-f.re + 1 / 2) / τ.re⌋
  have hsupp : ∀ k ∉ Finset.Icc lo hi, plateau ρ (exp (f + k * τ)) = 0 := fun k hk => by
    by_contra hne
    refine hk ?_
    have h := (norm_sub_one_le_of_plateau_ne_zero hρ hne).trans hρ'
    have hz : ‖log (exp (f + k * τ))‖ ≤ 1 / 2 := by
      have := Complex.norm_log_one_add_half_le_self (z := exp (f + k * τ) - 1)
        (h.trans (by norm_num))
      rw [add_sub_cancel] at this
      linarith
    have hre : |f.re + k * τ.re| ≤ 1 / 2 := by
      have := (abs_re_le_norm _).trans hz
      rwa [log_re, Complex.norm_exp, Real.log_exp, add_re, mul_re, intCast_re, intCast_im,
        zero_mul, sub_zero] at this
    rw [abs_le] at hre
    rw [Finset.mem_Icc]
    constructor
    · exact Int.ceil_le.2 (by rw [div_le_iff₀ hτ]; linarith)
    · exact Int.le_floor.2 (by rw [le_div_iff₀ hτ]; linarith)
  rw [tsum_eq_sum hsupp]
  refine (sum_le_sum fun k _ => plateau_le_one ρ _).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
  rcases le_or_gt 0 (hi + 1 - lo) with h0 | h0
  · have e : (((hi + 1 - lo).toNat : ℕ) : ℝ) = (hi : ℝ) + 1 - lo := by
      exact_mod_cast Int.toNat_of_nonneg h0
    rw [e]
    have h1 : (hi : ℝ) ≤ (-f.re + 1 / 2) / τ.re := Int.floor_le _
    have h2 : (-f.re - 1 / 2) / τ.re ≤ lo := Int.le_ceil _
    have h3 : (-f.re + 1 / 2) / τ.re - (-f.re - 1 / 2) / τ.re = 1 / τ.re := by ring
    have h4 : 1 / τ.re ≤ 1 / c := one_div_le_one_div_of_le hc hcτ
    linarith
  · rw [Int.toNat_of_nonpos h0.le]
    simp
    positivity

end Hyperbolic.GoodPants
