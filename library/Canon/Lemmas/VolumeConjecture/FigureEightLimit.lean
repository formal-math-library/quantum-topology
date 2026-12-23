import Canon.Lemmas.Hyperbolic.Lobachevsky
import Canon.Lemmas.VolumeConjecture.FigureEightStructure
import Canon.Lemmas.VolumeConjecture.LogSinRiemann
import Mathlib.Algebra.Order.Round
import Mathlib.NumberTheory.Real.Irrational

/-!
# The growth of the largest term of Habiro's sum for the figure-eight knot

For `|a - 1| ≤ 1/10` the largest partial product `P` of Habiro's sum at `q = exp (2πi a / N)` is
the product of the factors `4 sin (iη + y) sin (iη - y)`, `η = πa / N`, `y = π|a - 1|`, over the
indices `i ≥ 1` with `iη ≤ π - θ`.  Its logarithm is a sum of two Riemann sums of `log |2 sin t|`,
over `[y, π - θ + y]` and over `[-y, π - θ - y]`, and
`η log |P| → Λ(θ + y) + Λ(θ - y)` as `N → ∞`, for `a = 1` and for the irrational `a` such that
`log ‖N/a‖ / N → 0`, where `‖x‖` is the distance from `x` to the nearest integer: the factor
nearest to the zero `t = y` of the second sine is of the size `η ‖N/a‖`.

## Main results

* `VolumeConjecture.tendsto_log_abs_figureEightProd`: the limit of `η log |P|`.
-/

open Real Filter Topology Hyperbolic

namespace VolumeConjecture

/-- For `|a - 1| ≤ 1/10` the angle `θ` is less than `π/4`. -/
theorem figureEightAngle_lt {a : ℝ} (ha : |a - 1| ≤ 1 / 10) : figureEightAngle a < π / 4 := by
  by_contra h
  rw [not_lt] at h
  obtain ⟨h1, h2⟩ := figureEightAngle_mem ha
  have hc := cos_two_mul_figureEightAngle ha
  obtain ⟨hy0, hy1⟩ := pi_mul_abs_sub_one_mem ha
  have hcy := three_quarters_le_cos_two_mul hy0 hy1
  have h3 : cos (2 * figureEightAngle a) ≤ cos (π / 2) :=
    cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  rw [Real.cos_pi_div_two] at h3
  linarith

/-- The factor number `i` of Habiro's sum as a product of two sines:
`4 sin (iη + y) sin (iη - y)` with `η = πa / N` and `y = π|a - 1|`. -/
theorem figureEightFactor_eq_sin (a : ℝ) (N i : ℕ) :
    figureEightFactor a N i =
      2 * sin (i * (π * a / N) + π * |a - 1|) * (2 * sin (i * (π * a / N) - π * |a - 1|)) := by
  rw [figureEightFactor_eq]
  have h := Real.cos_sub_cos (2 * (π * |a - 1|)) (2 * (i * (π * a / N)))
  rw [show (2 * (π * |a - 1|) + 2 * (i * (π * a / N))) / 2 = i * (π * a / N) + π * |a - 1| by ring,
    show (2 * (π * |a - 1|) - 2 * (i * (π * a / N))) / 2 = -(i * (π * a / N) - π * |a - 1|) by ring,
    Real.sin_neg] at h
  linear_combination 2 * h

/-- For an irrational `a` the distance from `N / a` to the nearest integer is positive and at
most `1`, and it is at most the distance from `N / a` to every integer. -/
theorem abs_div_sub_round_pos {a : ℝ} (ha : Irrational a) {N : ℕ} (hN : N ≠ 0) :
    0 < |(N : ℝ) / a - round ((N : ℝ) / a)| := by
  rw [abs_pos, sub_ne_zero]
  have h : Irrational ((N : ℝ) / a) := by
    rw [div_eq_mul_inv]
    exact ha.inv.natCast_mul hN
  exact h.ne_int _

/-- **The growth of the largest term.**  For `|a - 1| ≤ 1/10`, and `a = 1` or `a` irrational with
`log ‖N/a‖ / N → 0`, the largest partial product `P` of Habiro's sum satisfies
`(πa / N) log |P| → Λ(θ + y) + Λ(θ - y)`, with `y = π|a - 1|` and `θ = figureEightAngle a`. -/
theorem tendsto_log_abs_figureEightProd {a : ℝ} (ha : |a - 1| ≤ 1 / 10)
    (h : a = 1 ∨ (Irrational a ∧
      Tendsto (fun N : ℕ => Real.log |(N : ℝ) / a - round ((N : ℝ) / a)| / N) atTop (𝓝 0))) :
    Tendsto (fun N : ℕ => π * a / N * Real.log |figureEightProd a N (figureEightIndex a N)|)
      atTop (𝓝 (lobachevsky (figureEightAngle a + π * |a - 1|) +
        lobachevsky (figureEightAngle a - π * |a - 1|))) := by
  have hpi := Real.pi_pos
  obtain ⟨hy0, hy1⟩ := pi_mul_abs_sub_one_mem ha
  obtain ⟨hθ1, -⟩ := figureEightAngle_mem ha
  have hθ3 := figureEightAngle_lt ha
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  have ha0 : 0 < a := by linarith
  set y := π * |a - 1| with hy
  set θ := figureEightAngle a with hθ
  have hc : 0 < π * a := by positivity
  -- the distance of the sample points to the zero `t = y` of the second sine
  obtain ⟨δ, hδ0, hδ1, hδ, hdist⟩ : ∃ δ : ℕ → ℝ, (∀ᶠ N in atTop, 0 < δ N) ∧
      (∀ᶠ N in atTop, δ N ≤ 1) ∧ Tendsto (fun N : ℕ => Real.log (δ N) / N) atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop, ∀ i : ℕ, π * a / N * δ N ≤ |-y + (i + 1) * (π * a / N)| := by
    rcases h with rfl | ⟨hirr, hlim⟩
    · refine ⟨fun _ => 1, Eventually.of_forall fun _ => one_pos,
        Eventually.of_forall fun _ => le_rfl, by simp, Eventually.of_forall fun N i => ?_⟩
      have hy' : y = 0 := by simp [hy]
      rw [hy', neg_zero, zero_add, mul_one]
      have h1 : (0 : ℝ) ≤ π * 1 / N := by positivity
      rw [abs_of_nonneg (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    · refine ⟨fun N => |(N : ℝ) / a - round ((N : ℝ) / a)|, ?_, ?_, hlim, ?_⟩
      · exact (eventually_ne_atTop 0).mono fun N hN => abs_div_sub_round_pos hirr hN
      · exact Eventually.of_forall fun N => (abs_sub_round _).trans (by norm_num)
      · refine (eventually_ne_atTop 0).mono fun N hN i => ?_
        have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
        have hη : 0 < π * a / N := by positivity
        -- the point is `η` times the distance of `N / a` to an integer
        have key : ∃ z : ℤ, |-y + (i + 1) * (π * a / N)| = π * a / N * |(N : ℝ) / a - z| := by
          rcases le_total 1 a with h1 | h1
          · refine ⟨(N : ℤ) - (i + 1), ?_⟩
            rw [hy, abs_of_nonneg (by linarith : 0 ≤ a - 1), ← abs_of_pos hη, ← abs_mul,
              abs_of_pos hη]
            congr 1
            push_cast
            field_simp
            ring
          · refine ⟨(N : ℤ) + (i + 1), ?_⟩
            rw [hy, abs_of_nonpos (by linarith : a - 1 ≤ 0), ← abs_of_pos hη, ← abs_mul,
              abs_of_pos hη, ← abs_neg]
            congr 1
            push_cast
            field_simp
            ring
        obtain ⟨z, hz⟩ := key
        rw [hz]
        exact mul_le_mul_of_nonneg_left (round_le _ z) hη.le
  -- the two Riemann sums
  have hA := tendsto_sum_log_abs_two_mul_sin (c := π * a) (u := y) (v := π - θ + y) hc
    (by linarith) (by linarith) (by linarith) (by linarith) (δ := fun _ => 1)
    (Eventually.of_forall fun _ => one_pos) (Eventually.of_forall fun _ => le_rfl) (by simp)
    (Eventually.of_forall fun N i => by
      have h1 : (0 : ℝ) ≤ π * a / N := by positivity
      rw [mul_one, abs_of_nonneg (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) i])
  have hB := tendsto_sum_log_abs_two_mul_sin (c := π * a) (u := -y) (v := π - θ - y) hc
    (by linarith) (by linarith) (by linarith) (by linarith) hδ0 hδ1 hδ hdist
  have hAB := hA.add hB
  have hlim : lobachevsky y - lobachevsky (π - θ + y) +
      (lobachevsky (-y) - lobachevsky (π - θ - y)) =
      lobachevsky (θ + y) + lobachevsky (θ - y) := by
    rw [show π - θ + y = -(θ - y) + π by ring, show π - θ - y = -(θ + y) + π by ring,
      lobachevsky_add_pi, lobachevsky_add_pi, lobachevsky_neg, lobachevsky_neg, lobachevsky_neg]
    ring
  rw [hlim] at hAB
  refine hAB.congr' ?_
  filter_upwards [eventually_ne_atTop 0, hδ0, hdist] with N hN hδN hdN
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hη : 0 < π * a / N := by positivity
  rw [show π - θ + y - y = π - θ by ring, show π - θ - y - -y = π - θ by ring, ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1
  rw [figureEightProd, Finset.abs_prod]
  have hmem : ∀ i ∈ Finset.range (figureEightIndex a N),
      ((i : ℝ) + 1) * (π * a / N) ≤ π - θ := by
    intro i hi
    have h1 : i + 1 ≤ ⌊(π - θ) / (π * a / N)⌋₊ := Finset.mem_range.1 hi
    rw [Nat.le_floor_iff (div_nonneg (by linarith) hη.le), le_div_iff₀ hη] at h1
    exact_mod_cast h1
  have hsin1 : ∀ i ∈ Finset.range (figureEightIndex a N),
      sin (((i : ℝ) + 1) * (π * a / N) + y) ≠ 0 := by
    intro i hi
    have h1 := hmem i hi
    have h2 : 0 < ((i : ℝ) + 1) * (π * a / N) := by positivity
    exact (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hsin2 : ∀ i ∈ Finset.range (figureEightIndex a N),
      sin (((i : ℝ) + 1) * (π * a / N) - y) ≠ 0 := by
    intro i hi
    have h1 := hmem i hi
    have h2 : 0 < ((i : ℝ) + 1) * (π * a / N) := by positivity
    have h3 := hdN i
    have h4 : 0 < π * a / N * δ N := by positivity
    intro h0
    rw [sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)] at h0
    rw [show -y + ((i : ℝ) + 1) * (π * a / N) = ((i : ℝ) + 1) * (π * a / N) - y by ring, h0,
      abs_zero] at h3
    linarith
  have hfac : ∀ i ∈ Finset.range (figureEightIndex a N),
      |figureEightFactor a N (i + 1)| =
        |2 * sin (((i : ℝ) + 1) * (π * a / N) + y)| *
          |2 * sin (((i : ℝ) + 1) * (π * a / N) - y)| := by
    intro i _
    rw [figureEightFactor_eq_sin, abs_mul]
    push_cast
    rfl
  rw [Real.log_prod]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [hfac i hi, Real.log_mul (abs_ne_zero.2 (mul_ne_zero two_ne_zero (hsin1 i hi)))
      (abs_ne_zero.2 (mul_ne_zero two_ne_zero (hsin2 i hi)))]
    rw [add_comm y, neg_add_eq_sub]
  · intro i hi
    rw [hfac i hi]
    exact mul_ne_zero (abs_ne_zero.2 (mul_ne_zero two_ne_zero (hsin1 i hi)))
      (abs_ne_zero.2 (mul_ne_zero two_ne_zero (hsin2 i hi)))

end VolumeConjecture
