/-
The descendant series of the figure-eight knot as Laurent series with rational coefficients.
-/
import Canon.Lemmas.KnotResurgence.FigureEightDescendantOne
import Canon.Lemmas.StatementNotions.StateIntegral.RationalSeries

/-!
# The descendant series of the figure-eight knot as Laurent series

Both series of Garoufalidis, Gu and Mariño for the figure-eight knot are Laurent series in `q` with
rational coefficients, which converge on the punctured unit disc.

## Main results

* `StatementNotions.StateIntegral.exists_hasSum_gZero`
* `StatementNotions.StateIntegral.exists_hasSum_gOne`
-/

open FigureEightDescendant

noncomputable section

namespace StatementNotions.StateIntegral

/-- On the unit disc `F` is a power series with non-negative rational coefficients. -/
def HasPositiveSeries (F : ℂ → ℂ) : Prop :=
  ∃ f : PowerSeries ℚ, HasSeries f F ∧ ∀ n, 0 ≤ PowerSeries.coeff n f

variable {F G : ℂ → ℂ}

theorem HasPositiveSeries.add (hF : HasPositiveSeries F) (hG : HasPositiveSeries G) :
    HasPositiveSeries fun q => F q + G q := by
  obtain ⟨f, hf, hf0⟩ := hF
  obtain ⟨g, hg, hg0⟩ := hG
  exact ⟨f + g, hf.add hg, fun n => by simpa using add_nonneg (hf0 n) (hg0 n)⟩

theorem HasPositiveSeries.mul (hF : HasPositiveSeries F) (hG : HasPositiveSeries G) :
    HasPositiveSeries fun q => F q * G q := by
  obtain ⟨f, hf, hf0⟩ := hF
  obtain ⟨g, hg, hg0⟩ := hG
  exact ⟨f * g, hf.mul hg, fun n => by
    rw [PowerSeries.coeff_mul]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hf0 _) (hg0 _)⟩

theorem hasPositiveSeries_const {c : ℚ} (hc : 0 ≤ c) : HasPositiveSeries fun _ => (c : ℂ) :=
  ⟨_, hasSeries_const c, fun n => by
    rw [PowerSeries.coeff_C]
    split_ifs
    exacts [hc, le_rfl]⟩

theorem hasPositiveSeries_geometric (k : ℕ) : HasPositiveSeries fun q => (1 - q ^ (k + 1))⁻¹ :=
  ⟨_, hasSeries_geometric k, fun n => by
    rw [PowerSeries.coeff_mk]
    split_ifs <;> norm_num⟩

/-- A power of the variable. -/
theorem hasPositiveSeries_pow (k : ℕ) : HasPositiveSeries fun q => q ^ k :=
  ⟨PowerSeries.X ^ k, fun q _ => by
    refine (hasSum_ite_eq k (q ^ k)).congr_fun fun n => ?_
    rw [PowerSeries.coeff_X_pow]
    split_ifs with h
    · simp [h]
    · simp, fun n => by
    rw [PowerSeries.coeff_X_pow]
    split_ifs <;> norm_num⟩

/-- The reciprocal of the square of a finite product. -/
theorem hasPositiveSeries_pochhammer (n : ℕ) :
    HasPositiveSeries fun q => ((∏ i ∈ Finset.range n, (1 - q ^ (i + 1))) ^ 2)⁻¹ := by
  induction n with
  | zero => simpa using hasPositiveSeries_const zero_le_one
  | succ n ih =>
    convert ((hasPositiveSeries_geometric n).mul (hasPositiveSeries_geometric n)).mul ih using 2
      with q
    rw [Finset.prod_range_succ, mul_pow, mul_inv, mul_comm, sq (1 - q ^ (n + 1)), mul_inv]

/-- The finite sum in the second series. -/
theorem hasPositiveSeries_bracket (n : ℕ) : HasPositiveSeries fun q =>
    ∑ j ∈ Finset.range n, (1 + q ^ (j + 1)) / (1 - q ^ (j + 1)) := by
  induction n with
  | zero => simpa using hasPositiveSeries_const le_rfl
  | succ n ih =>
    have h1 : HasPositiveSeries fun _ => (1 : ℂ) := by
      simpa using hasPositiveSeries_const zero_le_one
    convert ih.add ((h1.add (hasPositiveSeries_pow (n + 1))).mul (hasPositiveSeries_geometric n))
      using 2 with q
    rw [Finset.sum_range_succ, div_eq_mul_inv]

/-- The exponents of the terms, made non-negative. -/
def termExponent (m : ℤ) (n : ℕ) : ℕ :=
  (((n * (n + 1) / 2 : ℕ) : ℤ) + m * n + m ^ 2).toNat

theorem coe_termExponent (m : ℤ) (n : ℕ) :
    (termExponent m n : ℤ) = ((n * (n + 1) / 2 : ℕ) : ℤ) + m * n + m ^ 2 ∧
      (n : ℤ) ^ 2 ≤ 4 * termExponent m n := by
  have h : (2 * ((n * (n + 1) / 2 : ℕ) : ℤ)) = n * (n + 1) := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
  have h0 : 0 ≤ ((n * (n + 1) / 2 : ℕ) : ℤ) + m * n + m ^ 2 := by nlinarith [sq_nonneg (n + 2 * m)]
  rw [termExponent, Int.toNat_of_nonneg h0]
  exact ⟨rfl, by nlinarith [sq_nonneg (n + 2 * m)]⟩

theorem finite_termExponent_le (m : ℤ) (N : ℕ) : {k | termExponent m k ≤ N}.Finite := by
  refine (Set.finite_Iic (4 * N)).subset fun k hk => ?_
  have h := (coe_termExponent m k).2
  have h1 : (termExponent m k : ℤ) ≤ N := by exact_mod_cast hk
  have h2 : (k : ℤ) ≤ 4 * N := by nlinarith [sq_nonneg ((k : ℤ) - 1)]
  exact_mod_cast h2

/-- A term, its sign and a power of `q` split off. -/
theorem term_eq {q : ℂ} (hq : q ≠ 0) (m : ℤ) (n : ℕ) :
    term q m n = q ^ (-((m.natAbs ^ 2 : ℕ) : ℤ)) * ((((-1) ^ n : ℚ) : ℂ) * q ^ termExponent m n *
      ((∏ i ∈ Finset.range n, (1 - q ^ (i + 1))) ^ 2)⁻¹) := by
  have h : ((n * (n + 1) / 2 : ℕ) : ℤ) + m * n = -((m.natAbs ^ 2 : ℕ) : ℤ) + termExponent m n := by
    rw [(coe_termExponent m n).1]
    push_cast
    rw [sq_abs]
    ring
  rw [term, h, zpow_add₀ hq, zpow_natCast]
  push_cast
  ring

/-- A series of such terms with factors that have non-negative coefficients. -/
theorem exists_hasSeries_terms {H : ℕ → ℂ → ℂ} (hH : ∀ n, HasPositiveSeries (H n)) (m : ℤ)
    (hs : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → Summable fun n => ‖term q m n‖ * ‖H n q‖) :
    ∃ (f : PowerSeries ℚ) (F : ℂ → ℂ), HasSeries f F ∧ ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 →
      ∑' n, term q m n * H n q = q ^ (-((m.natAbs ^ 2 : ℕ) : ℤ)) * F q := by
  choose a ha ha0 using fun n => (hasPositiveSeries_pochhammer n).mul (hH n)
  obtain ⟨f, hf⟩ := exists_hasSeries_tsum ha ha0 (fun n => (-1) ^ n) (finite_termExponent_le m)
    fun r hr hr1 => by
      rcases hr.eq_or_lt with rfl | hr0
      · refine summable_of_hasFiniteSupport ((finite_termExponent_le m 0).subset fun k hk => ?_)
        by_contra hne
        refine hk ?_
        have : termExponent m k ≠ 0 := fun h => hne (by simp [h])
        simp [this]
      · have hr0' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
        have h := (hs r hr0' (by rwa [Complex.norm_real, Real.norm_of_nonneg hr])).mul_left
          ‖(r : ℂ) ^ ((m.natAbs ^ 2 : ℕ) : ℤ)‖
        refine h.congr fun n => ?_
        rw [term_eq hr0', ← norm_mul, ← norm_mul, zpow_neg, ← mul_assoc, ← mul_assoc,
          mul_inv_cancel₀ (zpow_ne_zero _ hr0'), one_mul, mul_assoc]
  refine ⟨f, _, hf, fun q hq hq' => ?_⟩
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [term_eq hq]
  ring

/-- **The first series** is a Laurent series with rational coefficients. -/
theorem exists_hasSum_gZero (m : ℤ) : ∃ f : ℕ → ℚ, ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 →
    HasSum (fun n : ℕ => (f n : ℂ) * q ^ (n + -((m.natAbs ^ 2 : ℕ) : ℤ))) (gZero q m) := by
  obtain ⟨f, F, hf, hF⟩ := exists_hasSeries_terms (H := fun _ _ => ((1 : ℚ) : ℂ))
    (fun _ => hasPositiveSeries_const zero_le_one) m fun q hq hq' => by
      simpa using summable_term hq hq' m
  refine ⟨fun n => PowerSeries.coeff n f, fun q hq hq' => ?_⟩
  have h := hf.hasSum_zpow (-((m.natAbs ^ 2 : ℕ) : ℤ)) hq hq'
  rw [← hF q hq hq'] at h
  simpa [gZero] using h

/-- The Eisenstein series is a power series with rational coefficients. -/
theorem exists_hasSeries_eisensteinOne : ∃ f : PowerSeries ℚ, HasSeries f eisensteinOne := by
  obtain ⟨f, hf⟩ := exists_hasSeries_tsum (fun n => hasSeries_geometric n)
    (fun k n => by rw [PowerSeries.coeff_mk]; split_ifs <;> norm_num) (fun _ => 1)
    (e := fun n => n + 1) (fun N => (Set.finite_Iic N).subset fun k hk => by
      simp only [Set.mem_ofPred_eq, Set.mem_Iic] at hk ⊢; omega) fun r hr hr1 => by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        (((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hr hr1)).mul_right (1 - r)⁻¹)
      have h1 : r ^ (k + 1) ≤ r := pow_le_of_le_one hr hr1.le k.succ_ne_zero
      rw [Rat.cast_one, one_mul, norm_mul, norm_inv, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      gcongr
  refine ⟨PowerSeries.C 1 + PowerSeries.C (-4) * f, fun q hq => ?_⟩
  have h := ((hasSeries_const 1).add ((hasSeries_const (-4)).mul hf)) q hq
  convert h using 1
  simp only [eisensteinOne]
  push_cast
  simp only [one_mul, div_eq_mul_inv]
  ring

/-- The terms of the finite sums are absolutely summable. -/
theorem summable_term_mul_sum {q : ℂ} (hq : q ≠ 0) (hq' : ‖q‖ < 1) (m : ℤ) :
    Summable fun n => ‖term q m n‖ *
      ‖∑ j ∈ Finset.range n, (1 + q ^ (j + 1)) / (1 - q ^ (j + 1))‖ := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((summable_term_mul_bracket hq hq' m).add ((summable_term hq hq' m).mul_right
      ‖eisensteinOne q‖))
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h := norm_sub_le (bracket q n) (eisensteinOne q)
  rw [show bracket q n - eisensteinOne q =
    2 * ∑ j ∈ Finset.range n, (1 + q ^ (j + 1)) / (1 - q ^ (j + 1)) by rw [bracket]; ring,
    norm_mul, Complex.norm_two] at h
  linarith [norm_nonneg (∑ j ∈ Finset.range n, (1 + q ^ (j + 1)) / (1 - q ^ (j + 1)))]

/-- **The second series** is a Laurent series with rational coefficients. -/
theorem exists_hasSum_gOne (m : ℤ) : ∃ f : ℕ → ℚ, ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 →
    HasSum (fun n : ℕ => (f n : ℂ) * q ^ (n + -((m.natAbs ^ 2 : ℕ) : ℤ))) (gOne q m) := by
  obtain ⟨f, F, hf, hF⟩ := exists_hasSeries_terms (H := fun _ _ => ((1 : ℚ) : ℂ))
    (fun _ => hasPositiveSeries_const zero_le_one) m fun q hq hq' => by
      simpa using summable_term hq hq' m
  obtain ⟨g, G, hg, hG⟩ := exists_hasSeries_terms hasPositiveSeries_bracket m
    fun q hq hq' => summable_term_mul_sum hq hq' m
  obtain ⟨e, he⟩ := exists_hasSeries_eisensteinOne
  obtain ⟨k, hk⟩ : ∃ k, HasSeries k _ :=
    ⟨_, (((hasSeries_const (2 * m)).add he).mul hf).add ((hasSeries_const 2).mul hg)⟩
  refine ⟨fun n => PowerSeries.coeff n k, fun q hq hq' => ?_⟩
  convert hk.hasSum_zpow (-((m.natAbs ^ 2 : ℕ) : ℤ)) hq hq' using 1
  have h1 := hF q hq hq'
  have h2 := hG q hq hq'
  simp only [Rat.cast_one, mul_one] at h1
  have h3 : ∑' n, term q m n * bracket q n = eisensteinOne q * ∑' n, term q m n +
      2 * ∑' n, term q m n * ∑ j ∈ Finset.range n, (1 + q ^ (j + 1)) / (1 - q ^ (j + 1)) := by
    have s1 : Summable fun n => eisensteinOne q * term q m n :=
      (summable_term hq hq' m).of_norm.mul_left _
    have s0 : Summable fun n => ‖term q m n *
        ∑ j ∈ Finset.range n, (1 + q ^ (j + 1)) / (1 - q ^ (j + 1))‖ :=
      (summable_term_mul_sum hq hq' m).congr fun n => (norm_mul _ _).symm
    have s2 : Summable fun n => 2 * (term q m n *
        ∑ j ∈ Finset.range n, (1 + q ^ (j + 1)) / (1 - q ^ (j + 1))) := s0.of_norm.mul_left 2
    rw [← tsum_mul_left, ← tsum_mul_left, ← s1.tsum_add s2]
    refine tsum_congr fun n => ?_
    rw [bracket]
    ring
  rw [gOne_eq hq hq', h3, h2, gZero, h1]
  push_cast
  ring

end StatementNotions.StateIntegral

end
