import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Lobachevsky
import Canon.Other.Proofs.QuantumInvariant.HabiroRing
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# The modulus of a q-Pochhammer symbol at a root of unity

At `q = exp (2π i / N)` the logarithm of `|(q)_m|` is `-N Λ (π m / N) / π` up to `log N + 4`,
uniformly in `m < N`.

## Main results

* `Canon.lobachevsky_le_mul_one_sub_log`
* `Canon.abs_log_norm_qPochhammer_add_le`
-/

noncomputable section

open Finset Real MeasureTheory

namespace Canon

/-- A linear lower bound of the chord `|2 sin t|` bounds Lobachevsky's function from above. -/
theorem lobachevsky_le_mul_one_sub_log {c θ : ℝ} (hc : 0 < c) (hθ : 0 < θ)
    (h : ∀ t ∈ Set.Ioo 0 θ, c * t ≤ |2 * sin t|) :
    lobachevsky θ ≤ θ * (1 - log (c * θ)) := by
  have hI : ∫ t in (0 : ℝ)..θ, (log c + log t) ≤ ∫ t in (0 : ℝ)..θ, log |2 * sin t| := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hθ.le
      (intervalIntegrable_const.add intervalIntegral.intervalIntegrable_log')
      (intervalIntegrable_log_abs_two_mul_sin 0 θ) fun t ht => ?_
    rw [← log_mul hc.ne' ht.1.ne']
    exact log_le_log (mul_pos hc ht.1) (h t ht)
  rw [intervalIntegral.integral_add intervalIntegrable_const
      intervalIntegral.intervalIntegrable_log', intervalIntegral.integral_const, integral_log] at hI
  simp only [sub_zero, smul_eq_mul, zero_mul, add_zero] at hI
  rw [log_mul hc.ne' hθ.ne', lobachevsky]
  linarith

/-- The length of the chord to a point of the unit circle. -/
theorem norm_one_sub_exp_two_pi_mul (x : ℝ) :
    ‖1 - Complex.exp (2 * π * Complex.I * x)‖ = |2 * sin (π * x)| := by
  rw [norm_sub_rev, show 2 * (π : ℂ) * Complex.I * x = Complex.I * ((2 * π * x : ℝ) : ℂ) by
    push_cast; ring, Complex.norm_exp_I_mul_ofReal_sub_one, norm_eq_abs]
  ring_nf

variable {N : ℕ}

/-- The factor number `j` of the q-Pochhammer symbol at `exp (2π i / N)`. -/
theorem norm_one_sub_root_pow (N j : ℕ) :
    ‖1 - Complex.exp (2 * π * Complex.I / N) ^ j‖ = |2 * sin (π * ((j : ℝ) / N))| := by
  rw [← norm_one_sub_exp_two_pi_mul, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

/-- On a cell the mean of `log |2 sin|` is one of its values. -/
theorem exists_log_two_sin_eq_mean {j : ℕ} (hj : j < N) :
    ∃ c ∈ Set.Ioo ((j : ℝ) / N) ((j + 1 : ℕ) / N),
      -(N * (lobachevsky (π * ((j + 1 : ℕ) / N)) - lobachevsky (π * (j / N))) / π) =
        log |2 * sin (π * c)| := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hlt : (j : ℝ) / N < (j + 1 : ℕ) / N :=
    div_lt_div_of_pos_right (by push_cast; linarith) hN
  have hle : ((j + 1 : ℕ) : ℝ) / N ≤ 1 :=
    (div_le_one hN).2 (Nat.cast_le.2 hj)
  have hder : ∀ x ∈ Set.Ioo ((j : ℝ) / N) ((j + 1 : ℕ) / N),
      HasDerivAt (fun x => -(lobachevsky (π * x) / π)) (log |2 * sin (π * x)|) x := by
    intro x hx
    have h0 : 0 < x := lt_of_le_of_lt (by positivity) hx.1
    have hs : sin (π * x) ≠ 0 :=
      (sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos, hx.2])).ne'
    refine ((((hasDerivAt_lobachevsky_of_sin_ne_zero hs).comp x
      ((hasDerivAt_id x).const_mul π)).div_const π).neg).congr_deriv ?_
    simp
    field_simp
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (fun x => -(lobachevsky (π * x) / π))
    (fun x => log |2 * sin (π * x)|) hlt
    ((continuous_lobachevsky.comp
      (continuous_const.mul continuous_id)).div_const π).neg.continuousOn hder
  refine ⟨c, hc, ?_⟩
  rw [he]
  push_cast
  field_simp
  ring

/-- `log |2 sin π x|` is monotone up to `1/2` and antitone after it, and at most `log 2`. -/
theorem log_two_sin_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1) :
    (y ≤ 1 / 2 → log |2 * sin (π * x)| ≤ log |2 * sin (π * y)|) ∧
      (1 / 2 ≤ x → log |2 * sin (π * y)| ≤ log |2 * sin (π * x)|) := by
  have h1 : 0 < sin (π * x) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
  have h2 : 0 < sin (π * y) :=
    sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (hx.trans_le hxy)) (by nlinarith [pi_pos])
  rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
  refine ⟨fun h => log_le_log (by linarith) ?_, fun h => log_le_log (by linarith) ?_⟩
  · linarith [sin_le_sin_of_le_of_le_pi_div_two (x := π * x) (y := π * y)
      (by nlinarith [pi_pos]) (by nlinarith [pi_pos]) (by nlinarith [pi_pos])]
  · rw [← sin_pi_sub (π * y), ← sin_pi_sub (π * x)]
    linarith [sin_le_sin_of_le_of_le_pi_div_two (x := π - π * y) (y := π - π * x)
      (by nlinarith [pi_pos]) (by nlinarith [pi_pos]) (by nlinarith [pi_pos])]

/-- The bound `log |2 sin| ≤ log 2`. -/
theorem log_abs_two_mul_sin_le_log_two (t : ℝ) : log |2 * sin t| ≤ log 2 := by
  rcases eq_or_ne (sin t) 0 with h | h
  · simp [h, (log_pos one_lt_two).le]
  · exact log_le_log (abs_pos.2 (mul_ne_zero two_ne_zero h))
      (by rw [abs_mul, abs_two]; linarith [abs_sin_le_one t])

/-- At `q = exp (2π i / N)` the logarithm of `|(q)_m|` is `-N Λ (π m / N) / π` up to
`log N + 4`. -/
theorem abs_log_norm_qPochhammer_add_le {N m : ℕ} (hN : 6 ≤ N) (hm : m < N) :
    |log ‖qPochhammer (Complex.exp (2 * π * Complex.I / N)) m‖ +
        N * lobachevsky (π * (m / N)) / π| ≤ log N + 4 := by
  set q := Complex.exp (2 * π * Complex.I / N)
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hq : IsPrimitiveRoot q N := Complex.isPrimitiveRoot_exp N (by omega)
  set g : ℕ → ℝ := fun j => log |2 * sin (π * ((j : ℝ) / N))|
  set G : ℕ → ℝ := fun m => log ‖qPochhammer q m‖ + N * lobachevsky (π * (m / N)) / π with hG
  have hne : ∀ j, j < N → qPochhammer q j ≠ 0 := fun j hj =>
    prod_ne_zero_iff.2 fun r hr => sub_ne_zero.2
      (hq.pow_ne_one_of_pos_of_lt r.succ_ne_zero (by have := mem_range.1 hr; omega)).symm
  have hstep : ∀ j, j + 1 < N → ∃ c ∈ Set.Ioo ((j : ℝ) / N) ((j + 1 : ℕ) / N),
      G (j + 1) = G j + (g (j + 1) - log |2 * sin (π * c)|) := by
    intro j hj
    obtain ⟨c, hc, he⟩ := exists_log_two_sin_eq_mean (j := j) (N := N) (by omega)
    refine ⟨c, hc, ?_⟩
    have hj1 : (1 - q ^ (j + 1)) ≠ 0 := sub_ne_zero.2
      (hq.pow_ne_one_of_pos_of_lt j.succ_ne_zero hj).symm
    have hprod : qPochhammer q (j + 1) = qPochhammer q j * (1 - q ^ (j + 1)) := prod_range_succ _ _
    simp only [hG, g, hprod, norm_mul]
    rw [log_mul (norm_ne_zero_iff.2 (hne j (by omega))) (norm_ne_zero_iff.2 hj1),
      norm_one_sub_root_pow, ← he]
    ring
  have hG0 : G 0 = 0 := by simp [hG, qPochhammer, lobachevsky]
  have hI1 : lobachevsky (π * ((1 : ℕ) / N)) ≤ π / N * (1 + log N) := by
    have hθ : 0 < π / N := by positivity
    have h := lobachevsky_le_mul_one_sub_log (c := 4 / π) (by positivity) hθ fun t ht => ?_
    · rw [Nat.cast_one, ← mul_div_assoc, mul_one]
      refine h.trans (mul_le_mul_of_nonneg_left ?_ hθ.le)
      rw [show 4 / π * (π / N) = 4 / N by field_simp, log_div four_ne_zero hN'.ne']
      linarith [log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]
    have hN6 : (6 : ℝ) ≤ N := Nat.ofNat_le_cast.2 hN
    have ht' : t ≤ π / 2 := ht.2.le.trans (div_le_div_of_nonneg_left pi_pos.le two_pos (by
        linarith))
    have := mul_le_sin ht.1.le ht'
    rw [show 4 / π * t = 2 * (2 / π * t) by ring]
    exact le_trans (by linarith) (le_abs_self _)
  set I₁ := -(N * lobachevsky (π * ((1 : ℕ) / N)) / π) with hI₁
  have hI1' : -(1 + log N) ≤ I₁ := by
    rw [hI₁, neg_le_neg_iff, div_le_iff₀ pi_pos]
    calc (N : ℝ) * lobachevsky (π * ((1 : ℕ) / N)) ≤ N * (π / N * (1 + log N)) :=
          mul_le_mul_of_nonneg_left hI1 hN'.le
      _ = (1 + log N) * π := by field_simp
  have hlog2 : log 2 ≤ 1 := (log_le_sub_one_of_pos two_pos).trans (by norm_num)
  have hlow : ∀ j : ℕ, 2 * j ≤ N → 0 ≤ G j ∧ (1 ≤ j → G j ≤ g j - I₁) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨hG0.ge, by omega⟩
    | succ j ih =>
      intro hj
      obtain ⟨c, hc, hGs⟩ := hstep j (by omega)
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hhalf : ((j + 1 : ℕ) : ℝ) / N ≤ 1 / 2 := by
        rw [div_le_iff₀ hN']
        have : ((2 * (j + 1) : ℕ) : ℝ) ≤ N := Nat.cast_le.2 hj
        push_cast at this ⊢
        linarith
      have hc0 : 0 < c := lt_of_le_of_lt (by positivity) hc.1
      have hm1 := (log_two_sin_mono hc0 hc.2.le (by linarith)).1 hhalf
      refine ⟨by rw [hGs]; linarith, fun _ => ?_⟩
      rcases j.eq_zero_or_pos with rfl | hj0
      · have : G (0 + 1) = g (0 + 1) - I₁ := by
          simp only [hG, g, I₁, zero_add, qPochhammer, prod_range_one]
          rw [norm_one_sub_root_pow]
          ring
        exact this.le
      · have := (log_two_sin_mono (x := (j : ℝ) / N) (y := c) (by positivity) hc.1.le
          (by linarith [hc.2])).1 (by linarith [hc.2])
        rw [hGs]
        linarith [h2 hj0]
  set m₀ := N / 2
  have hm₀ : G m₀ ≤ log N + 2 := by
    have := (hlow m₀ (by omega)).2 (by omega)
    linarith [log_abs_two_mul_sin_le_log_two (π * ((m₀ : ℝ) / N))]
  have hmid : G (m₀ + 1) ≤ log N + 3 := by
    obtain ⟨c, hc, hGs⟩ := hstep m₀ (by omega)
    have ha : (1 / 6 : ℝ) ≤ (m₀ : ℝ) / N := by
      rw [le_div_iff₀ hN']
      have : ((N : ℕ) : ℝ) ≤ (6 * m₀ : ℕ) := Nat.cast_le.2 (by omega)
      push_cast at this
      linarith
    have hb : ((m₀ + 1 : ℕ) : ℝ) / N ≤ 5 / 6 := by
      rw [div_le_iff₀ hN']
      have : ((6 * (m₀ + 1) : ℕ) : ℝ) ≤ (5 * N : ℕ) := Nat.cast_le.2 (by omega)
      push_cast at this ⊢
      linarith
    have hs : 1 / 2 ≤ sin (π * c) := by
      rcases le_or_gt c (1 / 2) with h | h
      · rw [← sin_pi_div_six]
        exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by nlinarith [pi_pos])
          (by nlinarith [pi_pos, hc.1])
      · rw [← sin_pi_div_six, ← sin_pi_sub (π * c)]
        exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by nlinarith [pi_pos])
          (by nlinarith [pi_pos, hc.2])
    have hgc : 0 ≤ log |2 * sin (π * c)| := log_nonneg (by rw [abs_of_pos] <;> linarith)
    rw [hGs]
    linarith [log_abs_two_mul_sin_le_log_two (π * (((m₀ + 1 : ℕ) : ℝ) / N))]
  have hdec : ∀ j, m₀ + 1 ≤ j → j + 1 < N → G (j + 1) ≤ G j := by
    intro j hj hjN
    obtain ⟨c, hc, hGs⟩ := hstep j hjN
    have hhalf : (1 / 2 : ℝ) ≤ (j : ℝ) / N := by
      rw [le_div_iff₀ hN']
      have : ((N : ℕ) : ℝ) ≤ (2 * j : ℕ) := Nat.cast_le.2 (by omega)
      push_cast at this
      linarith
    have hy : ((j + 1 : ℕ) : ℝ) / N < 1 := (div_lt_one hN').2 (Nat.cast_lt.2 hjN)
    have := (log_two_sin_mono (lt_of_le_of_lt (by positivity) hc.1) hc.2.le hy).2
      (hhalf.trans hc.1.le)
    rw [hGs]
    linarith
  have hlast : G (N - 1) = log N + I₁ := by
    obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have hp : qPochhammer q (N - 1) = (N : ℂ) := by
      subst hM
      rw [qPochhammer, Nat.add_sub_cancel, hq.prod_one_sub_pow_eq_order, Nat.cast_succ]
    simp only [hG, hp, Complex.norm_natCast, I₁]
    rw [show π * (((N - 1 : ℕ) : ℝ) / N) = π - π * ((1 : ℕ) / N) by
      rw [Nat.cast_sub (by omega)]; field_simp, lobachevsky_pi_sub]
    ring
  show |G m| ≤ _
  have hlogN : 0 ≤ log N := log_natCast_nonneg N
  rcases Nat.lt_or_ge m (m₀ + 1) with h | h
  · obtain ⟨h1, h2⟩ := hlow m (by omega)
    rcases m.eq_zero_or_pos with rfl | hm0
    · rw [hG0, abs_zero]; linarith
    · rw [abs_of_nonneg h1]
      linarith [h2 hm0, log_abs_two_mul_sin_le_log_two (π * ((m : ℝ) / N))]
  · have hup : ∀ j, m₀ + 1 ≤ j → j < N → G j ≤ log N + 3 := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => hmid
      | succ j hj ih => exact fun hjN => (hdec j hj hjN).trans (ih (by omega))
    have hdown : ∀ d j, m₀ + 1 ≤ j → j + d = N - 1 → G (N - 1) ≤ G j := by
      intro d
      induction d with
      | zero => intro j _ e; rw [← e, add_zero]
      | succ d ih =>
        exact fun j hj e => (ih (j + 1) (by omega) (by omega)).trans (hdec j hj (by omega))
    refine abs_le.2 ⟨?_, (hup m h hm).trans (by linarith)⟩
    linarith [hdown (N - 1 - m) m h (by omega)]

end Canon

end
