import Canon.NumberTheory.Diophantine.IrrationalityMeasure
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber

namespace IrrationalityMeasureSanity

open Real

/-- For `1 ≤ μ`, the only rational `r` with `|r| < r.den ^ (-μ)` is `0`. -/
theorem eq_zero_of_abs_lt_den_rpow_neg {μ : ℝ} (hμ : 1 ≤ μ) {r : ℚ}
    (hr : |(0 : ℝ) - r| < (r.den : ℝ) ^ (-μ)) : r = 0 := by
  have hd : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
  have hd0 : (0 : ℝ) < r.den := by linarith
  have h1 : (r.den : ℝ) ^ (-μ) ≤ (r.den : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hd (by linarith)
  rw [Real.rpow_neg_one, zero_sub, abs_neg] at *
  have h2 : |(r : ℝ)| * r.den < 1 := by
    calc |(r : ℝ)| * r.den < (r.den : ℝ)⁻¹ * r.den :=
          mul_lt_mul_of_pos_right (lt_of_lt_of_le hr h1) hd0
      _ = 1 := inv_mul_cancel₀ hd0.ne'
  have h3 : (r : ℝ) * r.den = r.num := by exact_mod_cast Rat.mul_den_eq_num r
  have h4 : |(r.num : ℝ)| < 1 := by
    rw [← h3, abs_mul, abs_of_pos hd0]; exact h2
  have h5 : r.num = 0 := by
    have : |r.num| < 1 := by exact_mod_cast h4
    have := abs_lt.mp this
    omega
  exact Rat.num_eq_zero.mp h5

/-- For `μ < 1`, the rationals `1/(n+2)` solve `|r| < r.den ^ (-μ)`. -/
theorem infinite_abs_lt_den_rpow_neg {μ : ℝ} (hμ : μ < 1) :
    {r : ℚ | |(0 : ℝ) - r| < (r.den : ℝ) ^ (-μ)}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n + 2 : ℕ) : ℚ)⁻¹) ?_ ?_
  · intro m n h
    simpa using h
  · intro n
    have hden : (((n + 2 : ℕ) : ℚ)⁻¹).den = n + 2 :=
      Rat.inv_natCast_den_of_pos (by omega)
    simp only [Set.mem_ofPred_eq, hden]
    have hb : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by push_cast; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have key : ((n + 2 : ℕ) : ℝ) ^ (-1 : ℝ) < ((n + 2 : ℕ) : ℝ) ^ (-μ) :=
      Real.rpow_lt_rpow_of_exponent_lt hb (by linarith)
    rw [Real.rpow_neg_one] at key
    have hpos : (0 : ℝ) < ((((n + 2 : ℕ) : ℚ)⁻¹ : ℚ) : ℝ) := by
      exact_mod_cast (show (0 : ℚ) < ((n + 2 : ℕ) : ℚ)⁻¹ by positivity)
    rw [zero_sub, abs_neg, abs_of_pos hpos]
    push_cast at key ⊢
    exact key

/-- A Liouville number has, for every real `μ`, infinitely many rational solutions of
`|x - r| < r.den ^ (-μ)`. -/
theorem infinite_of_liouville {x : ℝ} (hx : Liouville x) (μ : ℝ) :
    {r : ℚ | |x - r| < (r.den : ℝ) ^ (-μ)}.Infinite := by
  have key : ∀ n : ℕ, μ ≤ n → ∃ r : ℚ, |x - r| < (r.den : ℝ) ^ (-μ) ∧ |x - r| < (1 / 2) ^ n := by
    intro n hn
    obtain ⟨a, b, hb, -, hab⟩ := hx n
    have hb0 : 0 < b := by omega
    have hcast : (((a : ℚ) / b : ℚ) : ℝ) = (a : ℝ) / b := by
      rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
    refine ⟨(a : ℚ) / b, ?_, ?_⟩ <;> rw [hcast]
    · have hqb : ((((a : ℚ) / b).den : ℕ) : ℤ) ≤ b := by
        rw [Rat.intCast_div_eq_divInt]
        exact Int.le_of_dvd hb0 (Rat.den_dvd a b)
      have hq0 : 0 < ((a : ℚ) / b).den := ((a : ℚ) / b).pos
      generalize ((a : ℚ) / b).den = q at hqb hq0 ⊢
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq0
      have hqb' : (q : ℝ) ≤ b := by exact_mod_cast hqb
      calc |x - a / b| < 1 / (b : ℝ) ^ n := hab
        _ ≤ 1 / (q : ℝ) ^ n := by gcongr
        _ = (q : ℝ) ^ (-(n : ℝ)) := by
          rw [Real.rpow_neg (Nat.cast_nonneg q), Real.rpow_natCast, one_div]
        _ ≤ (q : ℝ) ^ (-μ) := Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
    · have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
      calc |x - a / b| < 1 / (b : ℝ) ^ n := hab
        _ ≤ 1 / (2 : ℝ) ^ n := by gcongr
        _ = (1 / 2) ^ n := by rw [one_div_pow]
  intro hfin
  obtain ⟨r₀, hr₀, -⟩ := key ⌈μ⌉₊ (Nat.le_ceil μ)
  obtain ⟨r₁, hr₁, hmin⟩ := Set.exists_min_image _ (fun r : ℚ => |x - r|) hfin ⟨r₀, hr₀⟩
  have hd : 0 < |x - r₁| := abs_pos.mpr (sub_ne_zero.mpr (hx.irrational.ne_rat r₁))
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hd (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨r, hr, hlt⟩ := key (N + ⌈μ⌉₊)
    (by push_cast; linarith [Nat.le_ceil μ, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  have hle : ((1 : ℝ) / 2) ^ (N + ⌈μ⌉₊) ≤ (1 / 2) ^ N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hm := hmin r hr
  linarith

/-- Dirichlet: every irrational `ξ` has irrationality measure at least `2`. -/
theorem two_le_irrationalityExponent {ξ : ℝ} (hξ : Irrational ξ) :
    (2 : EReal) ≤ irrationalityExponent ξ := by
  refine le_iSup₂_of_le (f := fun (μ : ℝ) (_ : {r : ℚ | |ξ - r| < (r.den : ℝ) ^ (-μ)}.Infinite) =>
    (μ : EReal)) 2 ?_ (by norm_cast)
  refine (infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hξ).mono fun r hr => ?_
  simp only [Set.mem_ofPred_eq] at hr ⊢
  rwa [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two, ← one_div]

/-- The degenerate rational case: `μ(0) = 1`. -/
theorem irrationalityExponent_zero : irrationalityExponent 0 = 1 := by
  apply le_antisymm
  · refine iSup₂_le fun μ hμ => ?_
    by_contra h
    have h1 : 1 ≤ μ := by
      have : (1 : EReal) < μ := not_le.mp h
      exact_mod_cast this.le
    exact hμ ((Set.finite_singleton (0 : ℚ)).subset fun r hr =>
      eq_zero_of_abs_lt_den_rpow_neg h1 hr)
  · refine le_of_forall_lt fun c hc => ?_
    obtain ⟨x, hcx, hx1⟩ := EReal.lt_iff_exists_real_btwn.mp hc
    have hx : x < 1 := by exact_mod_cast hx1
    exact lt_of_lt_of_le hcx (le_iSup₂_of_le (f := fun (μ : ℝ)
      (_ : {r : ℚ | |(0 : ℝ) - r| < (r.den : ℝ) ^ (-μ)}.Infinite) => (μ : EReal))
      x (infinite_abs_lt_den_rpow_neg hx) le_rfl)

/-- Liouville's constant `∑ 10^{-k!}` has irrationality measure `∞`. -/
theorem irrationalityExponent_liouvilleNumber : irrationalityExponent (liouvilleNumber 10) = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  have hL : Liouville (liouvilleNumber 10) := liouville_liouvilleNumber (by norm_num)
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (lt_add_one y)) ?_
  exact le_iSup₂_of_le (f := fun (μ : ℝ)
    (_ : {r : ℚ | |liouvilleNumber 10 - r| < (r.den : ℝ) ^ (-μ)}.Infinite) => (μ : EReal))
    (y + 1) (infinite_of_liouville hL (y + 1)) le_rfl

end IrrationalityMeasureSanity
