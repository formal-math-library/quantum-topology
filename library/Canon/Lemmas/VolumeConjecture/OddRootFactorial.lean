import Canon.Lemmas.Hyperbolic.Lobachevsky.Concavity
import Canon.Lemmas.VolumeConjecture.LogSinRiemann

/-!
# Quantum factorials at `e^{2πi/r}` for odd `r`, with a logarithmic error

For odd `r` and `n < r` the logarithm of `|{n}!| = ∏ |2 sin (2πk/r)|`, `1 ≤ k ≤ n`, is
`-(r/2π) Λ(2πn/r)` up to a constant times `log r`, uniformly in `n`.

* `Hyperbolic.lobachevsky_add_sub_le`: the modulus of continuity of `Λ`.
* `VolumeConjecture.abs_log_abs_two_mul_sin_odd_le`: the sizes of the single factors.
* `VolumeConjecture.abs_oddRootLogFactorial_add_le`: the estimate.
-/

open Real MeasureTheory

namespace Hyperbolic

/-- Over a step of length `h` the function `Λ` drops by at most `h log 2`. -/
theorem neg_mul_log_two_le_lobachevsky_add_sub (x : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    -(h * log 2) ≤ lobachevsky (x + h) - lobachevsky x := by
  have hle : ∀ t, log |2 * sin t| ≤ log 2 := fun t => by
    rcases eq_or_ne (sin t) 0 with h0 | h0
    · simp [h0, log_nonneg one_le_two]
    · refine log_le_log (by positivity) ?_
      rw [abs_mul, abs_two]
      linarith [abs_sin_le_one t]
  have h1 := intervalIntegral.integral_mono_on (show x ≤ x + h by linarith)
    (intervalIntegrable_log_abs_two_mul_sin x (x + h)) intervalIntegrable_const
    (g := fun _ => log 2) fun t _ => hle t
  rw [integral_log_abs_two_mul_sin_eq_sub, intervalIntegral.integral_const, smul_eq_mul] at h1
  linarith

/-- Over a step of length `h` the function `Λ` rises by at most twice its bound on
`[0, h]`. -/
theorem lobachevsky_add_sub_le {x h E : ℝ} (hx : 0 ≤ x) (hx' : x < 2 * π) (hh : 0 ≤ h)
    (hE : ∀ y ∈ Set.Icc 0 h, lobachevsky y ≤ E) :
    lobachevsky (x + h) - lobachevsky x ≤ 2 * E := by
  have hE0 : 0 ≤ E := by simpa [lobachevsky_zero] using hE 0 ⟨le_rfl, hh⟩
  wlog hlt : x < π generalizing x with H
  · have h1 := H (x := x - π) (by linarith) (by linarith [pi_pos]) (by linarith)
    have e1 := lobachevsky_add_pi (x - π + h)
    have e2 := lobachevsky_add_pi (x - π)
    rw [show x - π + h + π = x + h by ring] at e1
    rw [sub_add_cancel] at e2
    linarith
  rcases le_or_gt (x + h) π with h1 | h1
  · have h2 := lobachevsky_add_le hx hh h1
    linarith [hE h ⟨hh, le_rfl⟩]
  · have e1 := lobachevsky_add_pi (x + h - π)
    rw [sub_add_cancel] at e1
    have e2 := lobachevsky_pi_sub x
    linarith [hE (x + h - π) ⟨by linarith, by linarith⟩, hE (π - x) ⟨by linarith, by linarith⟩]

/-- `Λ y ≤ 19 log r / r` for `0 ≤ y ≤ 2π/r` and `r ≥ 3`. -/
theorem lobachevsky_le_log_div {r : ℕ} (hr : 3 ≤ r) {y : ℝ} (hy : y ∈ Set.Icc 0 (2 * π / r)) :
    lobachevsky y ≤ 19 * log r / r := by
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hpi := pi_pos
  have hlog : 1 ≤ log (r : ℝ) := by
    rw [le_log_iff_exp_le (by linarith)]
    linarith [exp_one_lt_d9]
  rcases le_or_gt r 11 with h | h
  · have h11 : (r : ℝ) ≤ 11 := by exact_mod_cast h
    have hy' : y ≤ π := hy.2.trans (by rw [div_le_iff₀ (by linarith)]; nlinarith)
    have h6 : lobachevsky y ≤ lobachevsky (π / 6) := by
      rcases le_or_gt y (π / 2) with h2 | h2
      · exact lobachevsky_le_pi_div_six hy.1 h2
      · have e := lobachevsky_pi_sub y
        linarith [lobachevsky_nonneg (show 0 ≤ π - y by linarith) (by linarith),
          lobachevsky_nonneg (show 0 ≤ π / 6 by linarith) (by linarith)]
    rw [le_div_iff₀ (by linarith)]
    nlinarith [lobachevsky_pi_div_six_lt]
  · have h12 : (12 : ℝ) ≤ r := by exact_mod_cast h
    set h := 2 * π / (r : ℝ) with hh
    have hh0 : 0 < h := by positivity
    have hh6 : h ≤ π / 6 := by rw [hh, div_le_iff₀ (by linarith)]; nlinarith
    have hh1 : h ≤ 1 := by linarith [pi_lt_d2]
    refine (monotoneOn_lobachevsky ⟨hy.1, hy.2.trans hh6⟩ ⟨hh0.le, hh6⟩ hy.2).trans ?_
    refine ((lobachevsky_bounds hh0 hh1).2).trans ?_
    have hl : log (2 * h) = log (4 * π) - log r := by
      rw [← log_div (by positivity) (by linarith), hh]
      ring_nf
    have h4 : 0 ≤ log (4 * π) := log_nonneg (by linarith [pi_gt_d2])
    have hp3 : h ^ 3 ≤ h := pow_le_of_le_one hh0.le hh1 (by norm_num)
    have hp5 : h ^ 5 ≤ h := pow_le_of_le_one hh0.le hh1 (by norm_num)
    have hp7 : h ^ 7 ≤ h := pow_le_of_le_one hh0.le hh1 (by norm_num)
    have e : 19 * log r / r = 19 / (2 * π) * (h * log r) := by
      rw [hh]; field_simp
    have h19 : 3 ≤ 19 / (2 * π) := by
      rw [le_div_iff₀ (by positivity)]; linarith [pi_lt_d2]
    rw [hl, e]
    nlinarith [mul_le_mul_of_nonneg_right h19 (show 0 ≤ h * log r by positivity),
      mul_le_mul_of_nonneg_left hlog hh0.le, mul_nonneg hh0.le h4]

end Hyperbolic

namespace VolumeConjecture

open Hyperbolic

/-- `log |2 sin (2πk/r)|` for `0 < k < r`, `r` odd, is at most `log r` in absolute value. -/
theorem abs_log_abs_two_mul_sin_odd_le {r k : ℕ} (hr : Odd r) (hk : 0 < k) (hkr : k < r) :
    abs (log |2 * sin ((k : ℝ) * (2 * π / r))|) ≤ log r := by
  obtain ⟨m, rfl⟩ := hr
  wlog hkm : k ≤ m generalizing k with H
  · have h := H (k := 2 * m + 1 - k) (by omega) (by omega) (by omega)
    rw [Nat.cast_sub hkr.le, sub_mul, mul_div_cancel₀ _ (by positivity), Real.sin_two_pi_sub,
      mul_neg, abs_neg] at h
    exact h
  set r := 2 * m + 1 with hr
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast (show 3 ≤ 2 * m + 1 by omega)
  have hpi := pi_pos
  set p := (k : ℝ) * (2 * π / r) with hp
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk2 : 2 * (k : ℝ) + 1 ≤ r := by exact_mod_cast (show 2 * k + 1 ≤ 2 * m + 1 by omega)
  have hlo : π / r ≤ p := by
    rw [hp, div_le_iff₀ (by linarith)]
    field_simp
    nlinarith
  have hhi : p ≤ π - π / r := by
    rw [hp, le_sub_iff_add_le]
    field_simp
    nlinarith
  have hs : 2 / (r : ℝ) ≤ sin p := by
    have h0 : 0 ≤ π / r := by positivity
    have h2 : π / r ≤ π / 2 := by rw [div_le_div_iff₀ (by linarith) two_pos]; nlinarith
    have h1 : sin (π / r) ≤ sin p := by
      rcases le_or_gt p (π / 2) with h | h
      · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) h hlo
      · rw [← sin_pi_sub p]
        exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have h3 : 2 / π * (π / r) = 2 / r := by field_simp
    linarith [mul_le_sin h0 h2]
  have hsp : 0 < sin p := lt_of_lt_of_le (by positivity) hs
  rw [abs_of_pos (show 0 < 2 * sin p by positivity), abs_le]
  have hlr : log 2 ≤ log (r : ℝ) := log_le_log two_pos (by linarith)
  have u : log (2 * sin p) ≤ log 2 := log_le_log (by positivity) (by linarith [sin_le_one p])
  have l : log (4 / (r : ℝ)) ≤ log (2 * sin p) :=
    log_le_log (by positivity) (by rw [show 4 / (r : ℝ) = 2 * (2 / r) by ring]; linarith)
  rw [log_div (by norm_num) (by linarith)] at l
  constructor <;> linarith [log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]

/-- `∑ log |2 sin (2πk/r)|` over `1 ≤ k ≤ n`, the logarithm of `|{n}!|` at `e^{2πi/r}` as long as
`n < r`. -/
noncomputable def oddRootLogFactorial (r n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, log |2 * sin (((i : ℝ) + 1) * (2 * π / r))|

/-- On a translate by `π` of an interval where `log |2 sin|` is monotone it is monotone. -/
theorem monotoneOn_log_abs_two_mul_sin_translate {a b : ℝ} (ha : π < a) (hb : b ≤ 3 * π / 2) :
    MonotoneOn (fun t : ℝ => log |2 * sin t|) (Set.Icc a b) := by
  intro x hx y hy hxy
  have h := monotoneOn_log_abs_two_mul_sin (a := x - π) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    (b := y - π) ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith)
  simpa [sin_sub_pi] using h

/-- On a translate by `π` of an interval where `log |2 sin|` is antitone it is antitone. -/
theorem antitoneOn_log_abs_two_mul_sin_translate {a b : ℝ} (ha : 3 * π / 2 ≤ a)
    (hb : b < 2 * π) : AntitoneOn (fun t : ℝ => log |2 * sin t|) (Set.Icc a b) := by
  intro x hx y hy hxy
  have h := antitoneOn_log_abs_two_mul_sin (a := x - π) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    (b := y - π) ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith)
  simpa [sin_sub_pi] using h

/-- **Quantum factorials at `e^{2πi/r}`**: for odd `r ≥ 3` and `n < r`,
`|log |{n}!| + (r/2π) Λ(2πn/r)| ≤ 32 log r`. -/
theorem abs_oddRootLogFactorial_add_le {r n : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) (hn : n < r) :
    |oddRootLogFactorial r n + r / (2 * π) * lobachevsky ((n : ℝ) * (2 * π / r))| ≤
      32 * log r := by
  obtain ⟨m, hm⟩ := hr
  have hpi := pi_pos
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr3
  set h : ℝ := 2 * π / r with hh
  have hh0 : 0 < h := by positivity
  have hrh : (r : ℝ) * h = 2 * π := by rw [hh]; field_simp
  have hlog : 1 ≤ log (r : ℝ) := by
    rw [le_log_iff_exp_le (by linarith)]
    linarith [exp_one_lt_d9]
  set B : ℝ := log r with hB
  set ω : ℝ := 2 * (19 * log r / r) with hω
  have hω0 : 0 ≤ ω := by positivity
  have hhω : h * log 2 ≤ ω := by
    rw [hω, hh]
    field_simp
    nlinarith [log_two_lt_d9, log_pos one_lt_two, pi_lt_d2]
  have hstep : ∀ i : ℕ, i < n →
      |lobachevsky (0 + i * h) - lobachevsky (0 + ((i : ℝ) + 1) * h)| ≤ ω := by
    intro i hi
    have hi' : (i : ℝ) < r := by exact_mod_cast hi.trans hn
    have hx : (i : ℝ) * h < 2 * π := hrh ▸ mul_lt_mul_of_pos_right hi' hh0
    have u := lobachevsky_add_sub_le (show 0 ≤ (i : ℝ) * h by positivity) hx hh0.le
      fun y hy => lobachevsky_le_log_div hr3 hy
    have l := neg_mul_log_two_le_lobachevsky_add_sub ((i : ℝ) * h) hh0.le
    rw [zero_add, zero_add, add_one_mul, abs_le]
    constructor <;> linarith
  have hb : ∀ i : ℕ, i < n → abs (log |2 * sin (0 + ((i : ℝ) + 1) * h)|) ≤ B := fun i hi => by
    have := abs_log_abs_two_mul_sin_odd_le (r := r) ⟨m, hm⟩ (Nat.succ_pos i)
      (show i + 1 < r by omega)
    push_cast at this
    rwa [zero_add]
  have hB0 : 0 ≤ B := by linarith
  -- the four blocks
  set t₁ := min n (m / 2) with ht₁
  set t₂ := min n m with ht₂
  set t₃ := min n ((6 * m + 3) / 4) with ht₃
  have key : ∀ s t : ℕ, s ≤ t → t ≤ n →
      (s < t → AntitoneOn (fun x : ℝ => log |2 * sin x|) (Set.Icc (((s : ℝ) + 1) * h) (t * h)) ∨
        MonotoneOn (fun x : ℝ => log |2 * sin x|) (Set.Icc (((s : ℝ) + 1) * h) (t * h))) →
      abs (h * ∑ i ∈ Finset.Ico s t, log |2 * sin (((i : ℝ) + 1) * h)| -
        (lobachevsky (s * h) - lobachevsky (t * h))) ≤ h * B + ω := by
    intro s t hst htn hmono
    have := abs_mul_sum_Ico_log_abs_two_mul_sin_sub_le (u := 0) (B := B) (ω := ω) hh0 hst
      (by simpa only [zero_add] using hmono)
      (fun i hi => hb i (lt_of_lt_of_le (Finset.mem_Ico.1 hi).2 htn))
      (fun hlt => hstep s (lt_of_lt_of_le hlt htn)) hB0 hω0
    simpa only [zero_add] using this
  have hc : ∀ a b : ℕ, a ≤ b → (a : ℝ) * h ≤ b * h := fun a b hab =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hh0.le
  have hrm : (r : ℝ) = 2 * m + 1 := by rw [hm]; push_cast; ring
  have h1 := key 0 t₁ (Nat.zero_le _) (min_le_left _ _) fun _ => Or.inr
    (monotoneOn_log_abs_two_mul_sin.mono (Set.Icc_subset_Ioc (by push_cast; linarith) (by
      have : 4 * (t₁ : ℝ) ≤ r := by exact_mod_cast (show 4 * t₁ ≤ r by omega)
      nlinarith)))
  have h2 := key t₁ t₂ (by omega) (min_le_left _ _) fun hlt => Or.inl
    (antitoneOn_log_abs_two_mul_sin.mono (Set.Icc_subset_Ico (by
      have : (r : ℝ) ≤ 4 * ((t₁ : ℝ) + 1) := by exact_mod_cast (show r ≤ 4 * (t₁ + 1) by omega)
      nlinarith) (by
      have : 2 * (t₂ : ℝ) + 1 ≤ r := by exact_mod_cast (show 2 * t₂ + 1 ≤ r by omega)
      nlinarith)))
  have h3 := key t₂ t₃ (by omega) (min_le_left _ _) fun hlt => Or.inr
    (monotoneOn_log_abs_two_mul_sin_translate (by
      have : (r : ℝ) + 1 ≤ 2 * ((t₂ : ℝ) + 1) := by
        exact_mod_cast (show r + 1 ≤ 2 * (t₂ + 1) by omega)
      nlinarith) (by
      have : 4 * (t₃ : ℝ) ≤ 3 * r := by exact_mod_cast (show 4 * t₃ ≤ 3 * r by omega)
      nlinarith))
  have h4 := key t₃ n (min_le_left _ _) le_rfl fun hlt => Or.inl
    (antitoneOn_log_abs_two_mul_sin_translate (by
      have : 3 * (r : ℝ) ≤ 4 * ((t₃ : ℝ) + 1) := by
        exact_mod_cast (show 3 * r ≤ 4 * (t₃ + 1) by omega)
      nlinarith) (by
      have : (n : ℝ) + 1 ≤ r := by exact_mod_cast hn
      nlinarith))
  have hsum : oddRootLogFactorial r n =
      ∑ i ∈ Finset.Ico 0 t₁, log |2 * sin (((i : ℝ) + 1) * h)| +
      ∑ i ∈ Finset.Ico t₁ t₂, log |2 * sin (((i : ℝ) + 1) * h)| +
      ∑ i ∈ Finset.Ico t₂ t₃, log |2 * sin (((i : ℝ) + 1) * h)| +
      ∑ i ∈ Finset.Ico t₃ n, log |2 * sin (((i : ℝ) + 1) * h)| := by
    rw [Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by omega),
      Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by omega),
      Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by omega), ← Finset.range_eq_Ico]
    rfl
  simp only [Nat.cast_zero, zero_mul, lobachevsky_zero, zero_sub] at h1
  have hmain : |h * (oddRootLogFactorial r n + r / (2 * π) * lobachevsky ((n : ℝ) * h))| ≤
      4 * (h * B + ω) := by
    have e : h * (r / (2 * π) * lobachevsky ((n : ℝ) * h)) = lobachevsky ((n : ℝ) * h) := by
      rw [hh]; field_simp
    rw [mul_add, e, hsum]
    rw [abs_le] at h1 h2 h3 h4 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  rw [abs_mul, abs_of_pos hh0] at hmain
  have hωB : ω ≤ 7 * (h * B) := by
    rw [hω, hB, hh]
    field_simp
    nlinarith [pi_gt_d2]
  nlinarith [hmain, hωB]

end VolumeConjecture
