/-
Tests for `Real.HasFiniteIrrationalityMeasure`.
-/
import Canon.NumberTheory.IrrationalityMeasure
import Canon.Lemmas.NumberTheory.SparseBinary
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Tests for irrational numbers of finite irrationality measure

* Examples: `√2`, the golden ratio, every irrational algebraic number (Liouville's theorem), and
  `∑ 2 ^ (-3 ^ n)`, whose irrationality measure is three.
* Non-examples: rational numbers, Liouville numbers, Liouville's constants.
* Link with Mathlib: the notion holds exactly for the irrational numbers that fail
  `LiouvilleWith p` for some exponent `p`, that is, for the irrational numbers that are not
  Liouville numbers.
* The usual definition: for some exponent `μ` the inequality `|a - p / q| < q ^ (-μ)` has only
  finitely many solutions.
* Properties: the exponent of an admissible bound is at least `2` (Dirichlet); invariance under
  `a ↦ -a`, `a ↦ a + r` and `a ↦ a * r` for rational `r` (`r ≠ 0` in the last case);
  `log ‖N / a‖ / N → 0`, where `‖x‖` is the distance from `x` to the nearest integer.
-/

namespace Real

open Filter Topology _root_.Polynomial

/-- The lower bound alone forces irrationality. -/
theorem irrational_of_forall_le_abs_sub_div {a : ℝ}
    (h : ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧
      ∀ (p : ℤ) (q : ℕ), 1 ≤ q → C * (q : ℝ) ^ (-μ) ≤ |a - p / q|) : Irrational a := by
  obtain ⟨C, μ, hC, -, h⟩ := h
  rintro ⟨r, rfl⟩
  have h1 := h r.num r.den r.pos
  have h2 : ((r : ℚ) : ℝ) - r.num / r.den = 0 := by
    rw [sub_eq_zero]; exact_mod_cast (Rat.num_div_den r).symm
  rw [h2, abs_zero] at h1
  have h3 : 0 < C * (r.den : ℝ) ^ (-μ) :=
    mul_pos hC (Real.rpow_pos_of_pos (by exact_mod_cast r.pos) _)
  linarith

theorem hasFiniteIrrationalityMeasure_iff_forall_le_abs_sub_div {a : ℝ} :
    HasFiniteIrrationalityMeasure a ↔ ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧
      ∀ (p : ℤ) (q : ℕ), 1 ≤ q → C * (q : ℝ) ^ (-μ) ≤ |a - p / q| :=
  ⟨fun h => h.2, fun h => ⟨irrational_of_forall_le_abs_sub_div h, h⟩⟩

theorem HasFiniteIrrationalityMeasure.irrational {a : ℝ} (h : HasFiniteIrrationalityMeasure a) :
    Irrational a := h.1

theorem not_hasFiniteIrrationalityMeasure_ratCast (r : ℚ) :
    ¬ HasFiniteIrrationalityMeasure (r : ℝ) := fun h => h.1 ⟨r, rfl⟩

theorem not_hasFiniteIrrationalityMeasure_zero : ¬ HasFiniteIrrationalityMeasure 0 := by
  simpa using not_hasFiniteIrrationalityMeasure_ratCast 0

theorem not_hasFiniteIrrationalityMeasure_one : ¬ HasFiniteIrrationalityMeasure 1 := by
  simpa using not_hasFiniteIrrationalityMeasure_ratCast 1

theorem HasFiniteIrrationalityMeasure.exists_not_liouvilleWith {a : ℝ}
    (h : HasFiniteIrrationalityMeasure a) : ∃ p, ¬ LiouvilleWith p a := by
  obtain ⟨-, C, μ, hC, hμ, h⟩ := h
  refine ⟨μ + 1, fun hL => ?_⟩
  obtain ⟨C', hC', hfreq⟩ := hL.exists_pos
  have hev : ∀ᶠ n : ℕ in atTop, C' / C < n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (C' / C))
  obtain ⟨n, hn, hn1, m, -, hlt⟩ := (hev.and_frequently hfreq).exists
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have h1 := h m n hn1
  have h2 : C * (n : ℝ) ^ (-μ) < C' / (n : ℝ) ^ (μ + 1) := lt_of_le_of_lt h1 hlt
  rw [Real.rpow_add hn0, Real.rpow_one, Real.rpow_neg hn0.le] at h2
  have hpow : 0 < (n : ℝ) ^ μ := Real.rpow_pos_of_pos hn0 _
  rw [lt_div_iff₀ (mul_pos hpow hn0)] at h2
  have h3 : C * ((n : ℝ) ^ μ)⁻¹ * ((n : ℝ) ^ μ * n) = C * n := by
    field_simp
  rw [h3] at h2
  rw [div_lt_iff₀ hC] at hn
  linarith

theorem hasFiniteIrrationalityMeasure_of_not_liouvilleWith {a p : ℝ} (ha : Irrational a)
    (hp : ¬ LiouvilleWith p a) : HasFiniteIrrationalityMeasure a := by
  have hp' : ¬ LiouvilleWith (max p 1) a := fun h => hp (h.mono (le_max_left _ _))
  set μ := max p 1 with hμ
  have hμ1 : 1 ≤ μ := le_max_right _ _
  have hall : ∀ᶠ n : ℕ in atTop, ∀ m : ℤ, 1 / (n : ℝ) ^ μ ≤ |a - m / n| := by
    have := fun C => not_frequently.1 (not_exists.1 hp' C)
    refine (this 1).mono fun n hn m => ?_
    by_contra hlt
    exact hn ⟨m, fun h => ha ⟨(m : ℚ) / n, by rw [h]; push_cast; rfl⟩, not_le.1 hlt⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hall
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ k ≤ N, ∀ m : ℤ, ε ≤ dist a (m / k) :=
    (ha.eventually_forall_le_dist_cast_div_of_denom_le N).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hε, hε0⟩ := (hsmall.and self_mem_nhdsWithin).exists
  have hε0' : 0 < ε := hε0
  refine ⟨ha, min ε 1, μ, lt_min hε0' one_pos, by linarith, fun m q hq => ?_⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hle1 : (q : ℝ) ^ (-μ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq1 (by linarith)
  have hpos : 0 < (q : ℝ) ^ (-μ) := Real.rpow_pos_of_pos hq0 _
  rcases le_or_gt N q with hNq | hNq
  · calc min ε 1 * (q : ℝ) ^ (-μ) ≤ 1 * (q : ℝ) ^ (-μ) := by gcongr; exact min_le_right _ _
      _ = 1 / (q : ℝ) ^ μ := by rw [one_mul, Real.rpow_neg hq0.le, one_div]
      _ ≤ |a - m / q| := hN q hNq m
  · calc min ε 1 * (q : ℝ) ^ (-μ) ≤ ε * 1 := by gcongr; exact min_le_left _ _
      _ = ε := mul_one _
      _ ≤ dist a (m / q) := hε q hNq.le m
      _ = |a - m / q| := Real.dist_eq _ _

/-- Link with Mathlib: the irrational numbers of finite irrationality measure are the irrational
numbers that fail Mathlib's Liouville condition `LiouvilleWith p` for some exponent `p`. -/
theorem hasFiniteIrrationalityMeasure_iff_not_liouvilleWith {a : ℝ} :
    HasFiniteIrrationalityMeasure a ↔ Irrational a ∧ ∃ p, ¬ LiouvilleWith p a :=
  ⟨fun h => ⟨h.1, h.exists_not_liouvilleWith⟩,
    fun ⟨ha, _, hp⟩ => hasFiniteIrrationalityMeasure_of_not_liouvilleWith ha hp⟩

/-- `√2` is irrational of finite irrationality measure, with `C = 1 / 4` and `μ = 2`. -/
theorem hasFiniteIrrationalityMeasure_sqrt_two : HasFiniteIrrationalityMeasure (√2) := by
  refine ⟨irrational_sqrt_two, 1 / 4, 2, by norm_num, by norm_num, fun p q hq => ?_⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hs2 : √2 ≤ 3 / 2 := by nlinarith
  rw [Real.rpow_neg hq0.le, Real.rpow_two]
  -- the integer `2 q ^ 2 - p ^ 2` is nonzero
  have hne : (2 * (q : ℤ) ^ 2 - p ^ 2 : ℤ) ≠ 0 := by
    intro h0
    have h2 : ((p : ℝ) / q) ^ 2 = 2 := by
      have : (p : ℝ) ^ 2 = 2 * (q : ℝ) ^ 2 := by
        have := congrArg (fun z : ℤ => (z : ℝ)) h0
        push_cast at this; linarith
      rw [div_pow, this]; field_simp
    have h3 : √2 = |(p : ℝ) / q| := by
      rw [← Real.sqrt_sq_eq_abs, h2]
    have : ¬ Irrational (|(p : ℝ) / q|) := by
      rcases abs_choice ((p : ℝ) / q) with h | h <;> rw [h]
      · exact fun hi => hi ⟨(p : ℚ) / q, by push_cast; rfl⟩
      · exact fun hi => hi ⟨-((p : ℚ) / q), by push_cast; rfl⟩
    exact this (h3 ▸ irrational_sqrt_two)
  have h1 : (1 : ℝ) ≤ |2 * (q : ℝ) ^ 2 - (p : ℝ) ^ 2| := by
    have : (1 : ℤ) ≤ |2 * (q : ℤ) ^ 2 - p ^ 2| := Int.one_le_abs hne
    exact_mod_cast this
  -- factor `2 - (p/q)^2`
  have hfac : |√2 - p / q| * |√2 + p / q| = |2 * (q : ℝ) ^ 2 - (p : ℝ) ^ 2| / (q : ℝ) ^ 2 := by
    rw [← abs_mul]
    have : (√2 - p / q) * (√2 + p / q) = (2 * (q : ℝ) ^ 2 - (p : ℝ) ^ 2) / (q : ℝ) ^ 2 := by
      field_simp
      nlinarith
    rw [this, abs_div, abs_of_pos (pow_pos hq0 2)]
  by_cases hbig : 1 ≤ |√2 - p / q|
  · calc 1 / 4 * ((q : ℝ) ^ 2)⁻¹ ≤ 1 / 4 * 1 := by
          gcongr
          exact inv_le_one_of_one_le₀ (by nlinarith [show (1 : ℝ) ≤ q by exact_mod_cast hq])
      _ ≤ 1 := by norm_num
      _ ≤ _ := hbig
  · rw [not_le] at hbig
    have hsum : |√2 + p / q| ≤ 4 := by
      have : √2 + p / q = 2 * √2 - (√2 - p / q) := by ring
      rw [this]
      calc |2 * √2 - (√2 - p / q)| ≤ |2 * √2| + |√2 - p / q| := abs_sub _ _
        _ ≤ 3 + 1 := by
          gcongr
          · rw [abs_of_nonneg (by positivity)]; linarith
        _ = 4 := by norm_num
    have hq2 : 0 < (q : ℝ) ^ 2 := pow_pos hq0 2
    have h4 : 1 / (q : ℝ) ^ 2 ≤ |√2 - p / q| * 4 := by
      calc 1 / (q : ℝ) ^ 2 ≤ |2 * (q : ℝ) ^ 2 - (p : ℝ) ^ 2| / (q : ℝ) ^ 2 := by gcongr
        _ = |√2 - p / q| * |√2 + p / q| := hfac.symm
        _ ≤ |√2 - p / q| * 4 := by gcongr
    rw [one_div] at h4
    linarith

/-- Liouville's theorem on Diophantine approximation: an irrational algebraic number is
irrational of finite irrationality measure. -/
theorem hasFiniteIrrationalityMeasure_of_isAlgebraic {a : ℝ} (ha : Irrational a)
    (halg : IsAlgebraic ℤ a) : HasFiniteIrrationalityMeasure a := by
  obtain ⟨f, f0, hf⟩ := halg
  have hf' : eval a (map (algebraMap ℤ ℝ) f) = 0 := by
    rwa [aeval_def, eval₂_eq_eval_map] at hf
  obtain ⟨A, hA, h⟩ := Liouville.exists_pos_real_of_irrational_root ha f0 hf'
  refine ⟨ha, 1 / A, max (f.natDegree : ℝ) 1, by positivity,
    lt_of_lt_of_le one_pos (le_max_right _ _), fun p q hq => ?_⟩
  obtain ⟨b, rfl⟩ : ∃ b, q = b + 1 := ⟨q - 1, by omega⟩
  have hb := h p b
  have hq0 : (0 : ℝ) < (b + 1 : ℕ) := by positivity
  have hq1 : (1 : ℝ) ≤ (b + 1 : ℕ) := by exact_mod_cast hq
  push_cast at hq0 hq1 ⊢
  have hpow : ((b : ℝ) + 1) ^ f.natDegree ≤ ((b : ℝ) + 1) ^ max (f.natDegree : ℝ) 1 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (le_max_left _ _)
  have hpos : 0 < ((b : ℝ) + 1) ^ max (f.natDegree : ℝ) 1 := Real.rpow_pos_of_pos hq0 _
  rw [Real.rpow_neg hq0.le, one_div, ← mul_inv, inv_le_iff_one_le_mul₀ (by positivity)]
  calc (1 : ℝ) ≤ ((b : ℝ) + 1) ^ f.natDegree * (|a - p / (b + 1)| * A) := hb
    _ ≤ ((b : ℝ) + 1) ^ max (f.natDegree : ℝ) 1 * (|a - p / (b + 1)| * A) := by gcongr
    _ = |a - p / (b + 1)| * (A * ((b : ℝ) + 1) ^ max (f.natDegree : ℝ) 1) := by ring

/-- The golden ratio is irrational of finite irrationality measure. -/
theorem hasFiniteIrrationalityMeasure_goldenRatio : HasFiniteIrrationalityMeasure goldenRatio := by
  refine hasFiniteIrrationalityMeasure_of_isAlgebraic goldenRatio_irrational
    ⟨X ^ 2 - X - 1, ?_, ?_⟩
  · intro h
    have := congrArg (fun g : ℤ[X] => g.coeff 2) h
    simp [coeff_X, coeff_one] at this
  · simp [goldenRatio_sq]

/-- **Measure three**: the number `∑ 2 ^ (-3 ^ n)` is of finite irrationality measure, with the
exponent `3` and with no smaller one. -/
theorem hasFiniteIrrationalityMeasure_sparseBinary :
    HasFiniteIrrationalityMeasure (∑' n : ℕ, (1 / 2 : ℝ) ^ 3 ^ n) ∧
      IsLeast {μ : ℝ | ∃ C > 0, ∀ (p : ℤ) (q : ℕ), 1 ≤ q →
        C * (q : ℝ) ^ (-μ) ≤ |∑' n : ℕ, (1 / 2 : ℝ) ^ 3 ^ n - p / q|} 3 :=
  have h := FurtherNotions.sparseBinary.le_abs_sub
  ⟨⟨FurtherNotions.sparseBinary.irrational, 1 / 16, 3, by norm_num, by norm_num, h⟩,
    ⟨1 / 16, by norm_num, h⟩, fun _ ⟨_, hC, hb⟩ => FurtherNotions.sparseBinary.three_le hC hb⟩

/-- No Liouville number is of finite irrationality measure. -/
theorem not_hasFiniteIrrationalityMeasure_of_liouville {a : ℝ} (h : Liouville a) :
    ¬ HasFiniteIrrationalityMeasure a := fun hf =>
  let ⟨p, hp⟩ := (hasFiniteIrrationalityMeasure_iff_not_liouvilleWith.1 hf).2
  hp (h.liouvilleWith p)

/-- Liouville's constants `∑ 1 / m ^ i!` are irrational but not of finite irrationality
measure. -/
theorem not_hasFiniteIrrationalityMeasure_liouvilleNumber {m : ℕ} (hm : 2 ≤ m) :
    Irrational (liouvilleNumber m) ∧ ¬ HasFiniteIrrationalityMeasure (liouvilleNumber m) :=
  ⟨(liouville_liouvilleNumber hm).irrational,
    not_hasFiniteIrrationalityMeasure_of_liouville (liouville_liouvilleNumber hm)⟩

theorem hasFiniteIrrationalityMeasure_neg_iff {a : ℝ} :
    HasFiniteIrrationalityMeasure (-a) ↔ HasFiniteIrrationalityMeasure a := by
  simp only [hasFiniteIrrationalityMeasure_iff_not_liouvilleWith, irrational_neg_iff,
    LiouvilleWith.neg_iff]

theorem hasFiniteIrrationalityMeasure_add_ratCast_iff {a : ℝ} (r : ℚ) :
    HasFiniteIrrationalityMeasure (a + r) ↔ HasFiniteIrrationalityMeasure a := by
  simp only [hasFiniteIrrationalityMeasure_iff_not_liouvilleWith, irrational_add_ratCast_iff,
    LiouvilleWith.add_rat_iff]

theorem hasFiniteIrrationalityMeasure_mul_ratCast_iff {a : ℝ} {r : ℚ} (hr : r ≠ 0) :
    HasFiniteIrrationalityMeasure (a * r) ↔ HasFiniteIrrationalityMeasure a := by
  simp only [hasFiniteIrrationalityMeasure_iff_not_liouvilleWith, irrational_mul_ratCast_iff,
    LiouvilleWith.mul_rat_iff hr, hr, ne_eq, not_false_eq_true, true_and]

/-- By Dirichlet's approximation theorem the exponent `μ` of any admissible bound is at least
`2`, for every real number. -/
theorem two_le_of_forall_le_abs_sub_div {a C μ : ℝ} (hC : 0 < C)
    (h : ∀ (p : ℤ) (q : ℕ), 1 ≤ q → C * (q : ℝ) ^ (-μ) ≤ |a - p / q|) : 2 ≤ μ := by
  by_contra hμ
  rw [not_le] at hμ
  -- the exponent `e = max (μ - 1) 0` is less than `1`
  set e := max (μ - 1) 0 with he
  have he1 : e < 1 := max_lt (by linarith) one_pos
  have he0 : 0 ≤ e := le_max_right _ _
  have key : ∀ n : ℕ, 0 < n → C * n ≤ (n : ℝ) ^ e := by
    intro n hn
    obtain ⟨q, hq, hqn⟩ := Real.exists_rat_abs_sub_le_and_den_le a hn
    have hd0 : (0 : ℝ) < q.den := by exact_mod_cast q.pos
    have hd1 : (1 : ℝ) ≤ q.den := by exact_mod_cast q.pos
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := h q.num q.den q.pos
    have h2 : (q : ℝ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
    rw [← h2] at h1
    have h3 : C * (q.den : ℝ) ^ (-μ) ≤ 1 / ((n + 1) * q.den) := h1.trans hq
    rw [le_div_iff₀ (by positivity)] at h3
    have h4 : C * (q.den : ℝ) ^ (-μ) * ((n + 1) * q.den) =
        C * (n + 1) * ((q.den : ℝ) ^ (-μ) * q.den) := by ring
    have h5 : (q.den : ℝ) ^ (-μ) * q.den = ((q.den : ℝ) ^ (μ - 1))⁻¹ := by
      rw [← Real.rpow_neg hd0.le]
      conv_lhs => rw [← Real.rpow_one (q.den : ℝ)]
      rw [← Real.rpow_mul hd0.le, ← Real.rpow_add hd0]
      congr 1; ring
    rw [h4, h5, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hd0 _)] at h3
    calc C * n ≤ C * (n + 1) := by gcongr; linarith
      _ ≤ (q.den : ℝ) ^ (μ - 1) := h3
      _ ≤ (q.den : ℝ) ^ e := Real.rpow_le_rpow_of_exponent_le hd1 (le_max_left _ _)
      _ ≤ (n : ℝ) ^ e := Real.rpow_le_rpow hd0.le (by exact_mod_cast hqn) he0
  -- but `n ^ (1 - e)` is unbounded
  have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - e)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, hn1⟩ := ((htend.eventually (eventually_gt_atTop (1 / C))).and
    (eventually_gt_atTop 0)).exists
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have h6 := key n hn1
  have h7 : (n : ℝ) ^ (1 - e) * (n : ℝ) ^ e = n := by
    rw [← Real.rpow_add hn0]; simp
  have hpe : 0 < (n : ℝ) ^ e := Real.rpow_pos_of_pos hn0 _
  have h8 : 1 / C * (n : ℝ) ^ e < (n : ℝ) ^ (1 - e) * (n : ℝ) ^ e := by gcongr
  rw [h7, one_div, inv_mul_lt_iff₀ hC] at h8
  linarith

/-- The exponent of every bound that witnesses finite irrationality measure is at least `2`:
no irrational number is approximated worse than to order `q ^ (-2)`. -/
theorem HasFiniteIrrationalityMeasure.two_le_exponent {a C μ : ℝ}
    (_h : HasFiniteIrrationalityMeasure a) (hC : 0 < C)
    (hb : ∀ (p : ℤ) (q : ℕ), 1 ≤ q → C * (q : ℝ) ^ (-μ) ≤ |a - p / q|) : 2 ≤ μ :=
  two_le_of_forall_le_abs_sub_div hC hb

/-- Equivalent form: the bound with an exponent `μ ≥ 2`, irrationality being automatic. -/
theorem hasFiniteIrrationalityMeasure_iff_exists_two_le {a : ℝ} :
    HasFiniteIrrationalityMeasure a ↔ ∃ C μ : ℝ, 0 < C ∧ 2 ≤ μ ∧
      ∀ (p : ℤ) (q : ℕ), 1 ≤ q → C * (q : ℝ) ^ (-μ) ≤ |a - p / q| := by
  constructor
  · rintro ⟨-, C, μ, hC, -, hb⟩
    exact ⟨C, μ, hC, two_le_of_forall_le_abs_sub_div hC hb, hb⟩
  · rintro ⟨C, μ, hC, hμ, hb⟩
    exact hasFiniteIrrationalityMeasure_iff_forall_le_abs_sub_div.2
      ⟨C, μ, hC, by linarith, hb⟩

theorem tendsto_log_mul_add_one_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ => Real.log (c * N + 1) / N) atTop (𝓝 0) := by
  have hy : Tendsto (fun N : ℕ => c * (N : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have h1 := ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hy).const_mul c
  rw [mul_zero] at h1
  refine h1.congr fun N => ?_
  simp only [Function.comp_apply, pow_one, one_mul, add_neg_cancel_right]
  rcases eq_or_ne (N : ℝ) 0 with h0 | h0
  · simp [h0]
  · field_simp

theorem HasFiniteIrrationalityMeasure.tendsto_log_abs_sub_round {a : ℝ}
    (h : HasFiniteIrrationalityMeasure a) :
    Tendsto (fun N : ℕ => Real.log |(N : ℝ) / a - round ((N : ℝ) / a)| / N) atTop (𝓝 0) := by
  obtain ⟨hirr, C, μ, hC, hμ, hb⟩ := h
  have ha0 : a ≠ 0 := hirr.ne_zero
  have hc : 0 < 1 / |a| := by positivity
  set c := 1 / |a| with hcdef
  set B := min c (c * C) with hBdef
  have hB : 0 < B := lt_min hc (mul_pos hc hC)
  -- the lower bound for the distance to the nearest integer
  have key : ∀ N : ℕ, 1 ≤ N →
      B * (c * N + 1) ^ (-μ) ≤ |(N : ℝ) / a - round ((N : ℝ) / a)| := by
    intro N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hbase : (1 : ℝ) ≤ c * N + 1 := by nlinarith
    have hle1 : (c * N + 1) ^ (-μ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hbase (by linarith)
    have hpos : 0 < (c * N + 1) ^ (-μ) := Real.rpow_pos_of_pos (by linarith) _
    set m := round ((N : ℝ) / a) with hm
    have hxabs : |(N : ℝ) / a| = c * N := by
      rw [abs_div, Nat.abs_cast, hcdef]; ring
    rcases eq_or_ne m 0 with h0 | h0
    · rw [h0, Int.cast_zero, sub_zero, hxabs]
      calc B * (c * N + 1) ^ (-μ) ≤ c * 1 := by
            gcongr
            exact min_le_left _ _
        _ ≤ c * N := by gcongr
    · have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast h0
      have hnat : 1 ≤ m.natAbs := Int.natAbs_pos.2 h0
      have hnat1 : (1 : ℝ) ≤ (m.natAbs : ℝ) := by exact_mod_cast hnat
      have hnat0 : (0 : ℝ) < (m.natAbs : ℝ) := by linarith
      have hcast : ((m.natAbs : ℕ) : ℝ) = |(m : ℝ)| := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      have h1 := hb (N * m.sign) m.natAbs hnat
      have hfrac : (((N * m.sign : ℤ) : ℝ)) / (m.natAbs : ℝ) = (N : ℝ) / m := by
        have hs : ((m.sign : ℤ) : ℝ) * (m.natAbs : ℝ) = m := by
          rw [hcast]
          exact_mod_cast Int.sign_mul_abs m
        have hs2 : ((m.sign : ℤ) : ℝ) * ((m.sign : ℤ) : ℝ) = 1 := by
          have : m.sign * m.sign = 1 := by
            rcases lt_or_gt_of_ne h0 with hlt | hgt
            · rw [Int.sign_eq_neg_one_of_neg hlt]; norm_num
            · rw [Int.sign_eq_one_of_pos hgt]; norm_num
          exact_mod_cast this
        rw [div_eq_div_iff hnat0.ne' hm0]
        push_cast
        calc (N : ℝ) * (m.sign : ℝ) * (m : ℝ)
            = (N : ℝ) * (m.sign : ℝ) * ((m.sign : ℝ) * (m.natAbs : ℝ)) := by rw [hs]
          _ = (N : ℝ) * ((m.sign : ℝ) * (m.sign : ℝ)) * (m.natAbs : ℝ) := by ring
          _ = (N : ℝ) * (m.natAbs : ℝ) := by rw [hs2, mul_one]
      rw [hfrac] at h1
      -- `|N / a - m| = |m| * c * |a - N / m|`
      have hrew : |(N : ℝ) / a - m| = (m.natAbs : ℝ) * c * |a - (N : ℝ) / m| := by
        have : (N : ℝ) / a - m = -((m : ℝ) / a * (a - (N : ℝ) / m)) := by
          field_simp
          ring
        rw [this, abs_neg, abs_mul, abs_div, hcast, hcdef]
        ring
      -- `|m| ≤ c * N + 1`
      have hmle : (m.natAbs : ℝ) ≤ c * N + 1 := by
        rw [hcast]
        have hr : |(N : ℝ) / a - m| ≤ 1 / 2 := abs_sub_round _
        have : |(m : ℝ)| ≤ |(N : ℝ) / a| + |(N : ℝ) / a - m| := by
          have := abs_sub_abs_le_abs_sub (m : ℝ) ((N : ℝ) / a)
          rw [abs_sub_comm] at this
          linarith
        rw [hxabs] at this
        linarith
      rw [hrew]
      calc B * (c * N + 1) ^ (-μ) ≤ c * C * (m.natAbs : ℝ) ^ (-μ) :=
            mul_le_mul (min_le_right _ _)
              (Real.rpow_le_rpow_of_nonpos hnat0 hmle (by linarith)) hpos.le
              (mul_pos hc hC).le
        _ = 1 * c * (C * (m.natAbs : ℝ) ^ (-μ)) := by ring
        _ ≤ (m.natAbs : ℝ) * c * |a - (N : ℝ) / m| := by gcongr
  -- squeeze between `(log B - μ log (c N + 1)) / N` and `0`
  have hlow : Tendsto (fun N : ℕ => (Real.log B - μ * Real.log (c * N + 1)) / N) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => Real.log B / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have h2 := (tendsto_log_mul_add_one_div hc).const_mul μ
    have h3 := h1.sub h2
    rw [mul_zero, sub_zero] at h3
    refine h3.congr fun N => ?_
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hbase : (0 : ℝ) < c * N + 1 := by positivity
    have hk := key N hN
    have hlog : Real.log B - μ * Real.log (c * N + 1) ≤
        Real.log |(N : ℝ) / a - round ((N : ℝ) / a)| := by
      have : Real.log (B * (c * N + 1) ^ (-μ)) = Real.log B - μ * Real.log (c * N + 1) := by
        rw [Real.log_mul hB.ne' (Real.rpow_pos_of_pos hbase _).ne', Real.log_rpow hbase]
        ring
      rw [← this]
      exact Real.log_le_log (mul_pos hB (Real.rpow_pos_of_pos hbase _)) hk
    gcongr
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hr : |(N : ℝ) / a - round ((N : ℝ) / a)| ≤ 1 / 2 := abs_sub_round _
    exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (abs_nonneg _) (by linarith)) hN0.le

/-- **Link with Mathlib's Liouville numbers**: the irrational numbers of finite irrationality
measure are exactly the irrational numbers that are not Liouville numbers. -/
theorem hasFiniteIrrationalityMeasure_iff_not_liouville {a : ℝ} :
    HasFiniteIrrationalityMeasure a ↔ Irrational a ∧ ¬ Liouville a := by
  rw [hasFiniteIrrationalityMeasure_iff_not_liouvilleWith, ← forall_liouvilleWith_iff,
    not_forall]

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_forall_le_of_finite {ι : Type*} {S : Set ι} (hS : S.Finite) (f : ι → ℝ)
    (hf : ∀ x ∈ S, 0 < f x) : ∃ ε > 0, ∀ x ∈ S, ε ≤ f x := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert b s hb hs ih =>
    obtain ⟨ε, hε, h⟩ := ih fun x hx => hf x (Set.mem_insert_of_mem _ hx)
    refine ⟨min ε (f b), lt_min hε (hf _ (Set.mem_insert _ _)), ?_⟩
    rintro x (rfl | hx)
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h x hx)

/-- **The usual definition of a finite irrationality measure**: an irrational number `a` has the
property exactly when, for some exponent `μ`, the inequality `|a - p / q| < q ^ (-μ)` has only
finitely many solutions in integers `p` and `q ≥ 1`, that is, when the infimum of these
exponents, the irrationality measure of `a`, is finite. -/
theorem hasFiniteIrrationalityMeasure_iff_exists_finite {a : ℝ} :
    HasFiniteIrrationalityMeasure a ↔ Irrational a ∧
      ∃ μ : ℝ, {x : ℤ × ℕ | 1 ≤ x.2 ∧ |a - x.1 / x.2| < (x.2 : ℝ) ^ (-μ)}.Finite := by
  constructor
  · rintro ⟨ha, C, μ, hC, hμ, h⟩
    refine ⟨ha, μ + 1, ?_⟩
    refine ((Set.finite_Icc (-⌈(|a| + 1) / C⌉) ⌈(|a| + 1) / C⌉).prod
      (Set.finite_Iio ⌈1 / C⌉₊)).subset ?_
    rintro ⟨p, q⟩ ⟨hq, hlt⟩
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have h1 := h p q hq
    have hpow : 0 < (q : ℝ) ^ (-μ) := Real.rpow_pos_of_pos hq0 _
    have h2 : (q : ℝ) ^ (-(μ + 1)) = (q : ℝ) ^ (-μ) / q := by
      rw [neg_add, Real.rpow_add hq0, Real.rpow_neg_one, div_eq_mul_inv]
    simp only at hlt h1
    rw [h2] at hlt
    have h3 : C * (q : ℝ) ^ (-μ) < (q : ℝ) ^ (-μ) / q := lt_of_le_of_lt h1 hlt
    have h4 : C * q < 1 := by
      rw [lt_div_iff₀ hq0] at h3
      have : C * q * (q : ℝ) ^ (-μ) < 1 * (q : ℝ) ^ (-μ) := by linarith
      exact lt_of_mul_lt_mul_right this hpow.le
    have hqC : (q : ℝ) < 1 / C := by rw [lt_div_iff₀ hC]; linarith
    have hle1 : (q : ℝ) ^ (-μ) / q ≤ 1 := by
      rw [div_le_one hq0]
      exact (Real.rpow_le_one_of_one_le_of_nonpos hq1 (by linarith)).trans hq1
    have h5 : |(p : ℝ) / q| < |a| + 1 := by
      have := abs_sub_abs_le_abs_sub ((p : ℝ) / q) a
      rw [abs_sub_comm] at this
      linarith
    have h6 : |(p : ℝ)| < (|a| + 1) / C := by
      rw [abs_div, Nat.abs_cast, div_lt_iff₀ hq0] at h5
      calc |(p : ℝ)| < (|a| + 1) * q := h5
        _ ≤ (|a| + 1) * (1 / C) := by gcongr
        _ = (|a| + 1) / C := by ring
    refine ⟨Set.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · have : -((|a| + 1) / C) < (p : ℝ) := (abs_lt.mp h6).1
      have h7 := Int.le_ceil ((|a| + 1) / C)
      exact_mod_cast (by linarith : (-(⌈(|a| + 1) / C⌉ : ℝ)) ≤ (p : ℝ))
    · have : (p : ℝ) < (|a| + 1) / C := (abs_lt.mp h6).2
      have h7 := Int.le_ceil ((|a| + 1) / C)
      exact_mod_cast (by linarith : (p : ℝ) ≤ (⌈(|a| + 1) / C⌉ : ℝ))
    · exact Set.mem_Iio.mpr (Nat.lt_ceil.mpr hqC)
  · rintro ⟨ha, μ, hS⟩
    have hne : ∀ (p : ℤ) (q : ℕ), 0 < |a - p / q| := fun p q =>
      abs_pos.mpr fun h => ha ⟨(p : ℚ) / q, by rw [sub_eq_zero.mp h]; push_cast; rfl⟩
    obtain ⟨ε, hε, hmin⟩ := exists_pos_forall_le_of_finite hS
      (fun x : ℤ × ℕ => |a - x.1 / x.2|) fun x _ => hne x.1 x.2
    refine ⟨ha, min ε 1, max μ 1, lt_min hε one_pos, lt_of_lt_of_le one_pos (le_max_right _ _),
      fun p q hq => ?_⟩
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hpos : 0 < (q : ℝ) ^ (-max μ 1) := Real.rpow_pos_of_pos hq0 _
    have hle1 : (q : ℝ) ^ (-max μ 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hq1
        (neg_nonpos.mpr (le_trans zero_le_one (le_max_right _ _)))
    by_cases hmem : |a - p / q| < (q : ℝ) ^ (-μ)
    · calc min ε 1 * (q : ℝ) ^ (-max μ 1) ≤ ε * 1 := by gcongr; exact min_le_left _ _
        _ = ε := mul_one _
        _ ≤ |a - p / q| := hmin (p, q) ⟨hq, hmem⟩
    · calc min ε 1 * (q : ℝ) ^ (-max μ 1) ≤ 1 * (q : ℝ) ^ (-max μ 1) := by
            gcongr; exact min_le_right _ _
        _ = (q : ℝ) ^ (-max μ 1) := one_mul _
        _ ≤ (q : ℝ) ^ (-μ) :=
            Real.rpow_le_rpow_of_exponent_le hq1 (neg_le_neg (le_max_left _ _))
        _ ≤ |a - p / q| := not_lt.mp hmem

end Real
