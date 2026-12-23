import Canon.Lemmas.VolumeConjecture.FigureEightGrowth
import Canon.Lemmas.VolumeConjecture.OddRootSine

/-!
# The squares of the coloured Jones values of the figure-eight knot at `e^{4πi/r}`

For odd `r = 2m + 1` put `h = 2π/r`. The `i`-th coloured Jones polynomial of the figure-eight knot
at `q = e^{2ih·i/i}`, that is at `q = e^{4πi/r}`, is `figureEightSum (2i/r) i`, and multiplied by
`sin (ih) / sin h` it is the value that is not divided by that of the unknot. The sum over
`1 ≤ i ≤ m` of the squares of these values grows like `exp (6 Λ(π/3) r / (2π))`: each partial
product of Habiro's sum is a ratio of quantum factorials, bounded by `Λ ≤ Λ(π/6)`, and at `i = m`
the largest one attains the bound.

## Main results

* `VolumeConjecture.tendsto_log_sum_sq_figureEightSum`.
-/

open Real Filter Topology

namespace Hyperbolic

/-- The Lobachevsky function is bounded by its value at `π/6`. -/
theorem abs_lobachevsky_le_pi_div_six (x : ℝ) : |lobachevsky x| ≤ lobachevsky (π / 6) := by
  have hpi := pi_pos
  obtain ⟨y, ⟨hy0, hy1⟩, hy⟩ := Function.Periodic.exists_mem_Ico₀
    (f := lobachevsky) lobachevsky_add_pi hpi x
  rw [hy]
  rcases le_or_gt y (π / 2) with h | h
  · rw [abs_of_nonneg (lobachevsky_nonneg hy0 h)]
    exact lobachevsky_le_pi_div_six hy0 h
  · have e := lobachevsky_pi_sub y
    rw [abs_of_nonpos (by linarith [lobachevsky_nonneg (show 0 ≤ π - y by linarith) (by linarith)])]
    linarith [lobachevsky_le_pi_div_six (show 0 ≤ π - y by linarith) (by linarith)]

end Hyperbolic

namespace VolumeConjecture

open Hyperbolic

/-- A factor of Habiro's sum at `e^{4πi/r}` as a product of two sines. -/
theorem abs_figureEightFactor_two_mul_div {r i l : ℕ} (hi : i ≠ 0) :
    |figureEightFactor (2 * i / r) i l| =
      |2 * sin (((i : ℝ) + l) * (2 * π / r))| * |2 * sin (((i : ℝ) - l) * (2 * π / r))| := by
  have hi' : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hi
  have e1 : 2 * π * (2 * (i : ℝ) / r) = 2 * (i * (2 * π / r)) := by ring
  have e2 : 2 * π * (2 * (i : ℝ) / r) * l / i = 2 * (l * (2 * π / r)) := by
    field_simp
  rw [figureEightFactor, e2, e1, ← mul_sub, cos_sub_cos, ← abs_mul]
  rw [show (2 * ((i : ℝ) * (2 * π / r)) + 2 * (l * (2 * π / r))) / 2 =
      ((i : ℝ) + l) * (2 * π / r) by ring,
    show (2 * ((i : ℝ) * (2 * π / r)) - 2 * (l * (2 * π / r))) / 2 =
      ((i : ℝ) - l) * (2 * π / r) by ring, ← abs_neg]
  congr 1
  ring

/-- A partial product of Habiro's sum at `e^{4πi/r}` is a ratio of quantum factorials. -/
theorem figureEightProd_ne_zero_and_log_abs {r i : ℕ} (hr : Odd r) :
    ∀ k : ℕ, k < i → i + k < r → figureEightProd (2 * i / r) i k ≠ 0 ∧
      log |figureEightProd (2 * i / r) i k| =
        oddRootLogFactorial r (i + k) - oddRootLogFactorial r i +
          (oddRootLogFactorial r (i - 1) - oddRootLogFactorial r (i - 1 - k))
  | 0, _, _ => by simp [figureEightProd]
  | k + 1, hk, hik => by
    obtain ⟨hne, hlog⟩ := figureEightProd_ne_zero_and_log_abs (i := i) hr k (by omega) (by omega)
    obtain ⟨j, hj⟩ : ∃ j, i - 1 - k = j + 1 := ⟨i - 1 - (k + 1), by omega⟩
    have hj' : i - 1 - (k + 1) = j := by omega
    have hfac := abs_figureEightFactor_two_mul_div (r := r) (l := k + 1) (show i ≠ 0 by omega)
    have e1 : (i : ℝ) + ((k + 1 : ℕ) : ℝ) = ((i + k : ℕ) : ℝ) + 1 := by push_cast; ring
    have e2 : (i : ℝ) - ((k + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by
      rw [show i = j + 1 + (k + 1) by omega]; push_cast; ring
    rw [e1, e2] at hfac
    have s1 := sin_natCast_mul_two_pi_div_ne_zero hr (j := i + k + 1) (by omega) (by omega)
    have s2 := sin_natCast_mul_two_pi_div_ne_zero hr (j := j + 1) (by omega) (by omega)
    push_cast at s1 s2 hfac
    have hf : figureEightFactor (2 * i / r) i (k + 1) ≠ 0 := fun h0 => by
      rw [h0, abs_zero, zero_eq_mul] at hfac
      rcases hfac with h | h <;> simp_all
    have hP : figureEightProd (2 * i / r) i (k + 1) =
        figureEightProd (2 * i / r) i k * figureEightFactor (2 * i / r) i (k + 1) :=
      Finset.prod_range_succ _ _
    refine ⟨hP ▸ mul_ne_zero hne hf, ?_⟩
    rw [hP, abs_mul, log_mul (abs_ne_zero.2 hne) (abs_ne_zero.2 hf), hlog, hfac,
      log_mul (by simpa using s1) (by simpa using s2), hj', hj]
    rw [show i + (k + 1) = i + k + 1 by omega]
    simp only [oddRootLogFactorial, Finset.sum_range_succ]
    push_cast
    ring

/-- The logarithm of a partial product of Habiro's sum at `e^{4πi/r}` follows four values of the
Lobachevsky function, up to `128 log r`. -/
theorem abs_log_abs_figureEightProd_sub_le {r i k : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) (hk : k < i)
    (hik : i + k < r) :
    |log |figureEightProd (2 * i / r) i k| - r / (2 * π) *
        (lobachevsky (i * (2 * π / r)) - lobachevsky ((i + k : ℕ) * (2 * π / r)) +
          (lobachevsky ((i - 1 - k : ℕ) * (2 * π / r)) -
            lobachevsky ((i - 1 : ℕ) * (2 * π / r))))| ≤ 128 * log r := by
  rw [(figureEightProd_ne_zero_and_log_abs hr k hk hik).2]
  have h1 := abs_le.1 (abs_oddRootLogFactorial_add_le hr hr3 hik)
  have h2 := abs_le.1 (abs_oddRootLogFactorial_add_le (n := i) hr hr3 (by omega))
  have h3 := abs_le.1 (abs_oddRootLogFactorial_add_le (n := i - 1) hr hr3 (by omega))
  have h4 := abs_le.1 (abs_oddRootLogFactorial_add_le (n := i - 1 - k) hr hr3 (by omega))
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- Every partial product of Habiro's sum at `e^{4πi/r}`, `i ≤ (r - 1)/2`, is at most
`exp ((r/π) Λ(π/6) + 136 log r)`. -/
theorem abs_figureEightProd_two_mul_div_le {r i k : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) (hk : k < i)
    (hi : 2 * i < r) :
    |figureEightProd (2 * i / r) i k| ≤
      exp (r / π * lobachevsky (π / 6) + 136 * log r) := by
  have hpi := pi_pos
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr3
  have hne := (figureEightProd_ne_zero_and_log_abs hr k hk (by omega)).1
  rw [← log_le_iff_le_exp (abs_pos.2 hne)]
  have hest := (abs_le.1 (abs_log_abs_figureEightProd_sub_le hr hr3 hk (show i + k < r by omega))).2
  have hh : 0 ≤ 2 * π / (r : ℝ) := by positivity
  have hirh : ((i - 1 : ℕ) : ℝ) * (2 * π / r) < 2 * π := by
    have : ((i - 1 : ℕ) : ℝ) < r := by exact_mod_cast (show i - 1 < r by omega)
    rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
    nlinarith
  have hstep := lobachevsky_add_sub_le
    (show 0 ≤ ((i - 1 : ℕ) : ℝ) * (2 * π / r) by positivity) hirh hh
    fun y hy => lobachevsky_le_log_div hr3 hy
  rw [show ((i - 1 : ℕ) : ℝ) * (2 * π / r) + 2 * π / r = i * (2 * π / r) by
    rw [Nat.cast_sub (by omega : 1 ≤ i)]; push_cast; ring] at hstep
  have b1 := abs_le.1 (abs_lobachevsky_le_pi_div_six (((i + k : ℕ) : ℝ) * (2 * π / r)))
  have b2 := abs_le.1 (abs_lobachevsky_le_pi_div_six (((i - 1 - k : ℕ) : ℝ) * (2 * π / r)))
  have hmul : r / (2 * π) *
      (lobachevsky (i * (2 * π / r)) - lobachevsky ((i + k : ℕ) * (2 * π / r)) +
        (lobachevsky ((i - 1 - k : ℕ) * (2 * π / r)) -
          lobachevsky ((i - 1 : ℕ) * (2 * π / r)))) ≤
      r / (2 * π) * (2 * lobachevsky (π / 6) + 2 * (19 * log r / r)) :=
    mul_le_mul_of_nonneg_left (by linarith [b1.1, b2.2]) (by positivity)
  have e : r / (2 * π) * (2 * lobachevsky (π / 6) + 2 * (19 * log r / r)) =
      r / π * lobachevsky (π / 6) + 19 / π * log r := by
    field_simp
  have hlog : 0 ≤ log (r : ℝ) := log_natCast_nonneg r
  have h19 : 19 / π * log r ≤ 8 * log r :=
    mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ hpi]; linarith [pi_gt_three]) hlog
  linarith

/-- The largest partial product of Habiro's sum at `i = m`, `r = 2m + 1`, attains the bound:
`(2π/r) log |P| → 3 Λ(π/3)`. -/
theorem tendsto_log_abs_figureEightProd_middle :
    Tendsto (fun m : ℕ => 2 * π / ((2 * m + 1 : ℕ) : ℝ) *
      log |figureEightProd (2 * m / ((2 * m + 1 : ℕ) : ℝ)) m
        (figureEightIndex (2 * m / ((2 * m + 1 : ℕ) : ℝ)) m)|)
      atTop (𝓝 (3 * lobachevsky (π / 3))) := by
  have hpi := pi_pos
  set R : ℕ → ℝ := fun m => ((2 * m + 1 : ℕ) : ℝ) with hR
  set a : ℕ → ℝ := fun m => 2 * m / R m with ha
  set k : ℕ → ℕ := fun m => figureEightIndex (a m) m with hk
  set θ : ℕ → ℝ := fun m => figureEightAngle (a m) with hθ
  have hR0 : ∀ m, 0 < R m := fun m => by positivity
  have hh : Tendsto (fun m => 2 * π / R m) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 * π)).comp
      (tendsto_atTop_mono (fun m => show m ≤ 2 * m + 1 by omega) tendsto_id)
  have habs : ∀ m, |a m - 1| = 1 / R m := fun m => by
    have : a m - 1 = -(1 / R m) := by
      simp only [ha, hR]; field_simp; push_cast; ring
    rw [this, abs_neg, abs_of_pos (one_div_pos.2 (hR0 m))]
  have hθlim : Tendsto θ atTop (𝓝 (π / 6)) := by
    have h1 : Tendsto (fun m => cos (2 * (π * |a m - 1|)) - 1 / 2) atTop (𝓝 (1 / 2)) := by
      have := ((continuous_cos.tendsto 0).comp hh).sub_const (1 / 2)
      rw [cos_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at this
      refine this.congr fun m => ?_
      simp only [Function.comp_apply, habs]
      ring_nf
    have h2 := ((continuous_arccos.tendsto (1 / 2)).comp h1).div_const 2
    have h3 : arccos (1 / 2) / 2 = π / 6 := by
      rw [← cos_pi_div_three, arccos_cos (by positivity) (by linarith)]
      ring
    rw [h3] at h2
    exact h2
  have hkh : Tendsto (fun m => (k m : ℝ) * (2 * π / R m)) atTop (𝓝 (5 * π / 6)) := by
    have hx : Tendsto (fun m => π - θ m) atTop (𝓝 (5 * π / 6)) := by
      simpa [show π - π / 6 = 5 * π / 6 by ring] using hθlim.const_sub π
    have hstep : ∀ᶠ m : ℕ in atTop, π * a m / m = 2 * π / R m := by
      filter_upwards [eventually_gt_atTop 0] with m hm
      simp only [ha]
      have : (m : ℝ) ≠ 0 := by positivity
      field_simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun m => π - θ m - 2 * π / R m) atTop _ by simpa using hx.sub hh) hx ?_ ?_
    · filter_upwards [hstep] with m hm
      have h1 := Nat.lt_floor_add_one ((π - θ m) / (2 * π / R m))
      rw [div_lt_iff₀ (by have := hR0 m; positivity)] at h1
      simp only [hk, figureEightIndex, hm]
      linarith
    · filter_upwards [hstep] with m hm
      have hθm : 0 ≤ π - θ m := by
        have := arccos_le_pi (cos (2 * (π * |a m - 1|)) - 1 / 2)
        simp only [hθ, figureEightAngle]
        linarith
      have h1 := Nat.floor_le (div_nonneg hθm
        (show 0 ≤ 2 * π / R m by have := hR0 m; positivity))
      rw [le_div_iff₀ (by have := hR0 m; positivity)] at h1
      simpa only [hk, figureEightIndex, hm] using h1
  have hmh : Tendsto (fun m : ℕ => (m : ℝ) * (2 * π / R m)) atTop (𝓝 π) := by
    have : Tendsto (fun m => π - (2 * π / R m) / 2) atTop (𝓝 π) := by
      simpa using (hh.div_const 2).const_sub π
    refine this.congr fun m => ?_
    simp only [hR]; field_simp; push_cast; ring
  have hkm : ∀ᶠ m : ℕ in atTop, k m + 1 < m := by
    have h1 : Tendsto (fun m : ℕ => ((k m : ℝ) + 1 - m) * (2 * π / R m)) atTop
        (𝓝 (5 * π / 6 + 0 - π)) := by
      refine ((hkh.add hh).sub hmh).congr fun m => ?_
      ring
    filter_upwards [(tendsto_order.1 h1).2 0 (by linarith)] with m hm
    have hpos : 0 < 2 * π / R m := by have := hR0 m; positivity
    have : ((k m : ℝ) + 1 - m) < 0 := by
      by_contra hc
      exact absurd hm (not_lt.2 (mul_nonneg (not_lt.1 hc) hpos.le))
    have : ((k m + 1 : ℕ) : ℝ) < m := by push_cast; linarith
    exact_mod_cast this
  have hΛ := lobachevsky_continuous
  have hmain : Tendsto (fun m : ℕ => lobachevsky ((m : ℝ) * (2 * π / R m)) -
      lobachevsky ((m + k m : ℕ) * (2 * π / R m)) +
      (lobachevsky ((m - 1 - k m : ℕ) * (2 * π / R m)) -
        lobachevsky ((m - 1 : ℕ) * (2 * π / R m)))) atTop (𝓝 (3 * lobachevsky (π / 3))) := by
    have t1 := (hΛ.tendsto π).comp hmh
    have t2 : Tendsto (fun m => lobachevsky ((m + k m : ℕ) * (2 * π / R m))) atTop
        (𝓝 (lobachevsky (π + 5 * π / 6))) := by
      refine ((hΛ.tendsto _).comp (hmh.add hkh)).congr fun m => ?_
      simp [add_mul]
    have t3 : Tendsto (fun m => lobachevsky ((m - 1 - k m : ℕ) * (2 * π / R m))) atTop
        (𝓝 (lobachevsky (π - 0 - 5 * π / 6))) := by
      refine ((hΛ.tendsto _).comp ((hmh.sub hh).sub hkh)).congr' ?_
      filter_upwards [hkm] with m hm
      simp only [Function.comp_apply]
      rw [Nat.cast_sub (show k m ≤ m - 1 by omega), Nat.cast_sub (show 1 ≤ m by omega)]
      push_cast
      ring_nf
    have t4 : Tendsto (fun m => lobachevsky ((m - 1 : ℕ) * (2 * π / R m))) atTop
        (𝓝 (lobachevsky (π - 0))) := by
      refine ((hΛ.tendsto _).comp (hmh.sub hh)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      simp only [Function.comp_apply]
      rw [Nat.cast_sub hm]
      push_cast
      ring_nf
    have := (t1.sub t2).add (t3.sub t4)
    rw [sub_zero, show π + 5 * π / 6 = -(π / 6) + π + π by ring, lobachevsky_add_pi,
      lobachevsky_add_pi, lobachevsky_neg, show π - 5 * π / 6 = π / 6 by ring, lobachevsky_pi,
      lobachevsky_pi_div_six] at this
    rw [show (0 : ℝ) - -(3 / 2 * lobachevsky (π / 3)) + (3 / 2 * lobachevsky (π / 3) - 0) =
      3 * lobachevsky (π / 3) by ring] at this
    exact this
  have herr : Tendsto (fun m : ℕ => 2 * π * 128 * (log (R m) / R m)) atTop (𝓝 0) := by
    have := tendsto_log_two_mul_add_one_div.const_mul (2 * π * 128)
    rw [mul_zero] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto _ atTop _ by simpa using hmain.sub herr)
    (show Tendsto _ atTop _ by simpa using hmain.add herr) ?_ ?_ <;>
  · filter_upwards [hkm] with m hm
    have h := abs_log_abs_figureEightProd_sub_le (r := 2 * m + 1) (i := m) (k := k m) ⟨m, rfl⟩
      (by omega) (by omega) (by omega)
    change abs (_ - R m / (2 * π) * (lobachevsky ((m : ℝ) * (2 * π / R m)) - _ + (_ - _))) ≤
      128 * log (R m) at h
    obtain ⟨l1, l2⟩ := abs_le.1 h
    have hp : 0 ≤ 2 * π / R m := by have := hR0 m; positivity
    have c1 := mul_le_mul_of_nonneg_left l1 hp
    have c2 := mul_le_mul_of_nonneg_left l2 hp
    have e : ∀ X, 2 * π / R m * (R m / (2 * π) * X) = X := fun X => by
      have := (hR0 m).ne'
      field_simp
    rw [mul_sub, e] at c1 c2
    have e2 : 2 * π / R m * (128 * log (R m)) = 2 * π * 128 * (log (R m) / R m) := by ring
    rw [mul_neg, e2] at c1
    rw [e2] at c2
    simp only [ha, hk, hR, Nat.cast_add] at c1 c2 ⊢
    linarith

/-- **The growth of the squared coloured Jones values of the figure-eight knot.** With
`r = 2m + 1`, `(2π/r) log ∑_{i=1}^m ((sin (2πi/r) / sin (2π/r)) J_i)²` tends to `6 Λ(π/3)`,
where `J_i = figureEightSum (2i/r) i` is the value at `q = e^{4πi/r}`. -/
theorem tendsto_log_sum_sq_figureEightSum :
    Tendsto (fun m : ℕ => 2 * π / ((2 * m + 1 : ℕ) : ℝ) *
      log (∑ i ∈ Finset.Icc 1 m,
        (sin (i * (2 * π / ((2 * m + 1 : ℕ) : ℝ))) / sin (2 * π / ((2 * m + 1 : ℕ) : ℝ)) *
          figureEightSum (2 * i / ((2 * m + 1 : ℕ) : ℝ)) i) ^ 2))
      atTop (𝓝 (6 * lobachevsky (π / 3))) := by
  have hpi := pi_pos
  have hΛ3 : 0 < lobachevsky (π / 3) := by linarith [lobachevsky_pi_div_three_bounds.1]
  set R : ℕ → ℝ := fun m => ((2 * m + 1 : ℕ) : ℝ) with hR
  set P : ℕ → ℝ := fun m => |figureEightProd (2 * m / R m) m
    (figureEightIndex (2 * m / R m) m)| with hP
  have hmid := tendsto_log_abs_figureEightProd_middle
  have hR0 : ∀ m, 0 < R m := fun m => by positivity
  have hP4 : ∀ᶠ m : ℕ in atTop, 4 ≤ P m := by
    have hinf : Tendsto (fun m : ℕ => R m / (2 * π)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun m => show m ≤ 2 * m + 1 by omega) tendsto_id)).atTop_div_const
        (by positivity)
    have hlogP : Tendsto (fun m => log (P m)) atTop atTop := by
      refine (hinf.atTop_mul_pos (show 0 < 3 * lobachevsky (π / 3) by positivity) hmid).congr'
        (Eventually.of_forall fun m => ?_)
      have := (hR0 m).ne'
      simp only [hP, hR] at *
      field_simp
    filter_upwards [hlogP.eventually_ge_atTop (log 4 + 1)] with m hm
    by_contra hlt
    rcases (abs_nonneg (figureEightProd (2 * m / R m) m
      (figureEightIndex (2 * m / R m) m))).eq_or_lt with h0 | h0
    · simp only [hP, ← h0, log_zero] at hm
      linarith [log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]
    · linarith [log_le_log h0 (not_le.1 hlt).le]
  -- the two comparisons
  have hcmp : ∀ᶠ m : ℕ in atTop,
      2 * (2 * π / R m * log (P m)) - 2 * π * 4 * (log (R m) / R m) ≤
        2 * π / R m * log (∑ i ∈ Finset.Icc 1 m,
          (sin (i * (2 * π / R m)) / sin (2 * π / R m) *
            figureEightSum (2 * i / R m) i) ^ 2) ∧
      2 * π / R m * log (∑ i ∈ Finset.Icc 1 m,
          (sin (i * (2 * π / R m)) / sin (2 * π / R m) *
            figureEightSum (2 * i / R m) i) ^ 2) ≤
        6 * lobachevsky (π / 3) + 2 * π * 277 * (log (R m) / R m) := by
    filter_upwards [hP4, eventually_ge_atTop 30] with m hP4 hm
    set r := 2 * m + 1 with hr
    have hRr : R m = (r : ℝ) := rfl
    have hr5 : (5 : ℝ) ≤ r := by exact_mod_cast (show 5 ≤ r by omega)
    set h : ℝ := 2 * π / R m with hh
    have hh0 : 0 < h := by have := hR0 m; positivity
    have hh2 : h ≤ π / 2 := by rw [hh, hRr, div_le_iff₀ (by linarith)]; nlinarith
    have hsin : 4 / R m ≤ sin h := by
      have := mul_le_sin hh0.le hh2
      have e : 2 / π * h = 4 / R m := by rw [hh]; field_simp; ring
      linarith
    have hsin0 : 0 < sin h := lt_of_lt_of_le (by have := hR0 m; positivity) hsin
    have hw : ∀ i : ℕ, |sin (i * h) / sin h| ≤ R m := by
      intro i
      rw [abs_div, abs_of_pos hsin0, div_le_iff₀ hsin0]
      have h1 : 4 ≤ R m * sin h := by
        have := mul_le_mul_of_nonneg_left hsin (hR0 m).le
        rwa [mul_div_cancel₀ _ (hR0 m).ne'] at this
      linarith [abs_sin_le_one (i * h)]
    set E := exp ((r : ℝ) / π * lobachevsky (π / 6) + 136 * log r) with hE
    have hS : ∀ i ∈ Finset.Icc 1 m, |figureEightSum (2 * i / R m) i| ≤ R m * E := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ E fun k hk => ?_).trans ?_
      · exact abs_figureEightProd_two_mul_div_le ⟨m, rfl⟩ (by omega) (Finset.mem_range.1 hk)
          (by omega)
      · rw [Finset.card_range, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
        simp only [hR]
        exact_mod_cast (show i ≤ 2 * m + 1 by omega)
    set s := ∑ i ∈ Finset.Icc 1 m,
      (sin (i * h) / sin h * figureEightSum (2 * i / R m) i) ^ 2 with hs
    have hup : s ≤ R m * (R m * (R m * E)) ^ 2 := by
      refine (Finset.sum_le_card_nsmul _ _ ((R m * (R m * E)) ^ 2) fun i hi => ?_).trans ?_
      · rw [← sq_abs, abs_mul]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul (hw i) (hS i hi) (abs_nonneg _) (hR0 m).le) 2
      · rw [Nat.card_Icc, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        simp only [hR]
        exact_mod_cast (show m + 1 - 1 ≤ 2 * m + 1 by omega)
    -- the middle colour
    have ha : |2 * (m : ℝ) / R m - 1| ≤ 1 / 10 := by
      have : 2 * (m : ℝ) / R m - 1 = -(1 / R m) := by
        simp only [hR]; field_simp; push_cast; ring
      rw [this, abs_neg, abs_of_pos (one_div_pos.2 (hR0 m))]
      refine one_div_le_one_div_of_le (by norm_num) ?_
      simp only [hR]
      exact_mod_cast (show 10 ≤ 2 * m + 1 by omega)
    have hSm : P m / 2 ≤ |figureEightSum (2 * m / R m) m| := by
      have := (figureEightSum_bounds ha (show 27 ≤ m by omega)).1
      simp only [hP] at hP4 ⊢
      linarith
    have hwm : 1 / R m ≤ |sin (m * h) / sin h| := by
      have e : (m : ℝ) * h = π - h / 2 := by
        rw [hh]; simp only [hR]; field_simp; push_cast; ring
      rw [e, sin_pi_sub, abs_div, abs_of_pos hsin0,
        abs_of_pos (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)), le_div_iff₀ hsin0]
      have := mul_le_sin (show 0 ≤ h / 2 by linarith) (by linarith)
      have e2 : 2 / π * (h / 2) = 2 / R m := by rw [hh]; field_simp
      have h3 : 1 / R m * sin h ≤ 1 / R m :=
        mul_le_of_le_one_right (one_div_nonneg.2 (hR0 m).le) (sin_le_one h)
      have h4 : 1 / R m ≤ 2 / R m := div_le_div_of_nonneg_right one_le_two (hR0 m).le
      linarith
    have hlow : (1 / R m * (P m / 2)) ^ 2 ≤ s := by
      refine le_trans ?_ (Finset.single_le_sum (fun i _ => sq_nonneg _)
        (Finset.mem_Icc.2 ⟨show 1 ≤ m by omega, le_rfl⟩))
      rw [← sq_abs (sin (m * h) / sin h * _), abs_mul]
      exact pow_le_pow_left₀ (by have := hR0 m; positivity)
        (mul_le_mul hwm hSm (by positivity) (abs_nonneg _)) 2
    have hPpos : 0 < P m := by linarith
    have hlow0 : 0 < (1 / R m * (P m / 2)) ^ 2 := by have := hR0 m; positivity
    have hR5 : 2 ≤ R m := by rw [hRr]; linarith
    have hl2 : log 2 ≤ log (R m) := log_le_log two_pos hR5
    constructor
    · have := log_le_log hlow0 hlow
      rw [log_pow, log_mul (one_div_pos.2 (hR0 m)).ne' (by positivity),
        log_div hPpos.ne' two_ne_zero, one_div, log_inv] at this
      push_cast at this
      have h5 : 2 * log (P m) - 4 * log (R m) ≤ log s := by linarith
      have := mul_le_mul_of_nonneg_left h5 hh0.le
      have e : h * (2 * log (P m) - 4 * log (R m)) =
          2 * (h * log (P m)) - 2 * π * 4 * (log (R m) / R m) := by rw [hh]; ring
      linarith
    · have := log_le_log (hlow0.trans_le hlow) hup
      rw [log_mul (hR0 m).ne' (by positivity), log_pow,
        log_mul (hR0 m).ne' (by have := hR0 m; positivity),
        log_mul (hR0 m).ne' (exp_pos _).ne'] at this
      simp only [log_exp, ← hRr, lobachevsky_pi_div_six] at this
      push_cast at this
      have := mul_le_mul_of_nonneg_left this hh0.le
      refine this.trans (le_of_eq ?_)
      rw [hh]
      field_simp
      ring
  have hz := tendsto_log_two_mul_add_one_div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun m => 2 * (2 * π / R m * log (P m)) - 2 * π * 4 * (log (R m) / R m))
    (h := fun m => 6 * lobachevsky (π / 3) + 2 * π * 277 * (log (R m) / R m))
    ?_ ?_ (hcmp.mono fun m hm => hm.1) (hcmp.mono fun m hm => hm.2)
  · have := (hmid.const_mul 2).sub (hz.const_mul (2 * π * 4))
    rw [show (2 : ℝ) * (3 * lobachevsky (π / 3)) = 6 * lobachevsky (π / 3) by ring, mul_zero,
      sub_zero] at this
    exact this
  · have := (hz.const_mul (2 * π * 277)).const_add (6 * lobachevsky (π / 3))
    rw [mul_zero, add_zero] at this
    exact this

end VolumeConjecture
