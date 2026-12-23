/-
The exponential growth of quantum 6j-symbols with colours in Costantino's hyperbolic range.
-/
import Canon.Lemmas.QuantumGroup.SixJ.LeadingCoefficient

/-!
# The growth of `|ev_n|` in the hyperbolic range

Let the half-integer colours `b n i` grow like `n θ i`, where for each of the four triads the sum
of the `|θ i - 1/2|` is below `1/2`.  Then Racah's sum vanishes at `exp (πi/n)` to first order and
`(2π/n) log |ev_n|` tends to twice the greatest value of the Lobachevsky sum plus twice the
Lobachevsky terms of the four triads.

## Main results

* `QuantumGroup.tendsto_log_sixJLeadingAbs_of_isGreatest`.
-/

open Filter Topology Real
open VolumeConjecture

noncomputable section

namespace QuantumGroup

/-- A triad of `θ`s with the angles of a vertex outside the ball. -/
def IsHyperidealTriad (a b c : ℝ) : Prop := |a - 1 / 2| + |b - 1 / 2| + |c - 1 / 2| < 1 / 2

/-- In a hyperideal triad the sum lies between `1` and `2` and the three excesses between `0` and
`1`. -/
theorem IsHyperidealTriad.bounds {a b c : ℝ} (h : IsHyperidealTriad a b c) :
    1 < a + b + c ∧ a + b + c < 2 ∧ (0 < a + b - c ∧ a + b - c < 1) ∧
      (0 < a + c - b ∧ a + c - b < 1) ∧ (0 < b + c - a ∧ b + c - a < 1) := by
  have h₁ := le_abs_self (a - 1 / 2); have h₂ := neg_abs_le (a - 1 / 2)
  have h₃ := le_abs_self (b - 1 / 2); have h₄ := neg_abs_le (b - 1 / 2)
  have h₅ := le_abs_self (c - 1 / 2); have h₆ := neg_abs_le (c - 1 / 2)
  unfold IsHyperidealTriad at h
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- `(π/n) log (sin (π/n)/n)` tends to zero. -/
theorem tendsto_log_sin_pi_div_div :
    Tendsto (fun n : ℕ => π / n * log (sin (π / n) / n)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => π / n * (2 * log n)) atTop (𝓝 0) := by
    have := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop).const_mul (2 * π)
    simp only [mul_zero, Function.comp_def, pow_one, one_mul, add_zero] at this
    exact this.congr fun n => by ring
  refine squeeze_zero_norm' ?_ hlog
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 2 / (n : ℝ) ≤ sin (π / n) := by
    have := Real.mul_le_sin (show 0 ≤ π / (n : ℝ) by positivity)
      (div_le_div_of_nonneg_left Real.pi_pos.le two_pos hn')
    rwa [show 2 / π * (π / n) = 2 / (n : ℝ) by field_simp] at this
  have h0 : 0 < sin (π / n) := lt_of_lt_of_le (by positivity) h1
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ π / (n : ℝ) by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Real.log_div h0.ne' (by positivity), abs_le]
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_div two_ne_zero (by positivity)] at h2
  have h3 := Real.log_nonpos h0.le (Real.sin_le_one (π / n))
  have h4 := Real.log_natCast_nonneg n
  have h5 := Real.log_nonneg (one_le_two (α := ℝ))
  constructor <;> linarith

/-- `π/n` times `logSinFactorial n (k n)` follows `-Λ` along `k n/n`. -/
theorem tendsto_mul_logSinFactorial {k : ℕ → ℕ} {x : ℝ} (hx : x < 2)
    (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => π / n * logSinFactorial n (k n)) atTop
      (𝓝 (-Hyperbolic.lobachevsky (π * x))) := by
  have hle : ∀ᶠ n in atTop, k n ≤ 2 * n := by
    filter_upwards [(tendsto_order.1 hk).2 2 hx, eventually_gt_atTop 0] with n h hn
    rw [div_lt_iff₀ (by exact_mod_cast hn)] at h
    exact_mod_cast h.le
  have h0 : Tendsto (fun n : ℕ => π / n * logSinFactorial n (k n) +
      Hyperbolic.lobachevsky (k n * (π / n))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_abs_logSinFactorial_sub_le (half_pos hε), hle] with n h h'
    rw [dist_zero_right, Real.norm_eq_abs]
    linarith [h _ h']
  have h1 := (Hyperbolic.FigureEightLongitude.continuous_lobachevsky.tendsto (π * x)).comp
    (hk.const_mul π)
  have := h0.sub h1
  rw [zero_sub] at this
  exact this.congr fun n => by
    simp only [Function.comp_apply]
    rw [show π * ((k n : ℝ) / n) = k n * (π / n) by ring]
    ring

/-- A natural number equal to `x` is the floor of `x`. -/
theorem cast_floor_of_eq_natCast {x : ℚ} {m : ℕ} (h : x = m) : ((⌊x⌋₊ : ℕ) : ℚ) = x := by
  rw [h, Nat.floor_natCast]

/-- The three excesses and the sum of an admissible triple of spins are natural numbers. -/
theorem IsAdmissibleSpinTriple.cast_floor_excess {b₀ b₁ b₂ : ℚ}
    (h : IsAdmissibleSpinTriple b₀ b₁ b₂) :
    ((⌊b₀ + b₁ - b₂⌋₊ : ℕ) : ℚ) = b₀ + b₁ - b₂ ∧ ((⌊b₀ + b₂ - b₁⌋₊ : ℕ) : ℚ) = b₀ + b₂ - b₁ ∧
      ((⌊b₁ + b₂ - b₀⌋₊ : ℕ) : ℚ) = b₁ + b₂ - b₀ ∧
      ((⌊b₀ + b₁ + b₂⌋₊ : ℕ) : ℚ) = b₀ + b₁ + b₂ := by
  obtain ⟨⟨n₀, n₁, n₂, h0, h1, h2⟩, c2, c1, c0, m, hm⟩ := h
  have l2 : (n₂ : ℚ) ≤ m := by linarith
  have l1 : (n₁ : ℚ) ≤ m := by linarith
  have l0 : (n₀ : ℚ) ≤ m := by linarith
  refine ⟨cast_floor_of_eq_natCast (m := m - n₂) ?_, cast_floor_of_eq_natCast (m := m - n₁) ?_,
    cast_floor_of_eq_natCast (m := m - n₀) ?_, cast_floor_of_eq_natCast (m := m) hm⟩ <;>
  · rw [Nat.cast_sub (by assumption_mod_cast)]
    linarith

/-- The order and lowest coefficient of the square of a triangle coefficient in the hyperbolic
range. -/
theorem tendsto_log_sqrt_triangleSq {β₀ β₁ β₂ : ℕ → ℚ} {a b c : ℝ}
    (hadm : ∀ n, 2 ≤ n → IsAdmissibleSpinTriple (β₀ n) (β₁ n) (β₂ n))
    (ha : Tendsto (fun n : ℕ => (β₀ n : ℝ) / n) atTop (𝓝 a))
    (hb : Tendsto (fun n : ℕ => (β₁ n : ℝ) / n) atTop (𝓝 b))
    (hc : Tendsto (fun n : ℕ => (β₂ n : ℝ) / n) atTop (𝓝 c)) (h : IsHyperidealTriad a b c) :
    (∀ᶠ n : ℕ in atTop, meromorphicOrderAt (triangleSqFunction (β₀ n) (β₁ n) (β₂ n))
        (Complex.exp (π * Complex.I / n)) = -1 ∧ 0 < √‖meromorphicTrailingCoeffAt
      (triangleSqFunction (β₀ n) (β₁ n) (β₂ n)) (Complex.exp (π * Complex.I / n))‖) ∧
    Tendsto (fun n : ℕ => 2 * π / n * log √‖meromorphicTrailingCoeffAt
      (triangleSqFunction (β₀ n) (β₁ n) (β₂ n)) (Complex.exp (π * Complex.I / n))‖) atTop
      (𝓝 (2 * quantumSixjVolumeTerm (π * a) (π * b) (π * c))) := by
  obtain ⟨hs1, hs2, ⟨hx0, hx1⟩, ⟨hy0, hy1⟩, hw0, hw1⟩ := h.bounds
  set x : ℕ → ℕ := fun n => ⌊β₀ n + β₁ n - β₂ n⌋₊ with hx
  set y : ℕ → ℕ := fun n => ⌊β₀ n + β₂ n - β₁ n⌋₊ with hy
  set w : ℕ → ℕ := fun n => ⌊β₁ n + β₂ n - β₀ n⌋₊ with hw
  set k : ℕ → ℕ := fun n => ⌊β₀ n + β₁ n + β₂ n⌋₊ with hk
  have hlim : ∀ (f : ℕ → ℕ) (g : ℕ → ℚ) (l : ℝ), (∀ n, 2 ≤ n → (f n : ℚ) = g n) →
      Tendsto (fun n : ℕ => (g n : ℝ) / n) atTop (𝓝 l) →
      Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 l) := fun f g l hfg hg =>
    hg.congr' ((eventually_ge_atTop 2).mono fun n hn => by
      dsimp only
      rw [show (f n : ℝ) = ((f n : ℚ) : ℝ) by push_cast; rfl, hfg n hn])
  have lx : Tendsto (fun n : ℕ => (x n : ℝ) / n) atTop (𝓝 (a + b - c)) :=
    hlim x _ _ (fun n hn => (hadm n hn).cast_floor_excess.1)
      (((ha.add hb).sub hc).congr fun n => by push_cast; ring)
  have ly : Tendsto (fun n : ℕ => (y n : ℝ) / n) atTop (𝓝 (a + c - b)) :=
    hlim y _ _ (fun n hn => (hadm n hn).cast_floor_excess.2.1)
      (((ha.add hc).sub hb).congr fun n => by push_cast; ring)
  have lw : Tendsto (fun n : ℕ => (w n : ℝ) / n) atTop (𝓝 (b + c - a)) :=
    hlim w _ _ (fun n hn => (hadm n hn).cast_floor_excess.2.2.1)
      (((hb.add hc).sub ha).congr fun n => by push_cast; ring)
  have lk : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 (a + b + c)) :=
    hlim k _ _ (fun n hn => (hadm n hn).cast_floor_excess.2.2.2)
      (((ha.add hb).add hc).congr fun n => by push_cast; ring)
  have lk' : Tendsto (fun n : ℕ => ((k n + 1 : ℕ) : ℝ) / n) atTop (𝓝 (a + b + c)) := by
    have := lk.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at this
    exact this.congr fun n => by push_cast; ring
  have hlt : ∀ (f : ℕ → ℕ) (l : ℝ), l < 1 → Tendsto (fun n => (f n : ℝ) / n) atTop (𝓝 l) →
      ∀ᶠ n in atTop, f n < n := fun f l hl hf => by
    filter_upwards [(tendsto_order.1 hf).2 1 hl, eventually_gt_atTop 0] with n h hn
    rw [div_lt_one (by exact_mod_cast hn)] at h
    exact_mod_cast h
  have key : ∀ᶠ n : ℕ in atTop, (meromorphicOrderAt (triangleSqFunction (β₀ n) (β₁ n) (β₂ n))
      (Complex.exp (π * Complex.I / n)) = -1 ∧ ‖meromorphicTrailingCoeffAt
      (triangleSqFunction (β₀ n) (β₁ n) (β₂ n)) (Complex.exp (π * Complex.I / n))‖ =
        sin (π / n) / n * exp (logSinFactorial n (x n) + logSinFactorial n (y n) +
          logSinFactorial n (w n) - logSinFactorial n (k n + 1))) ∧
      0 < sin (π / n) / n := by
    filter_upwards [eventually_ge_atTop 2, hlt x _ hx1 lx, hlt y _ hy1 ly, hlt w _ hw1 lw,
      (tendsto_order.1 lk').1 1 hs1, (tendsto_order.1 lk').2 2 hs2]
      with n hn h1 h2 h3 h4 h5
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [lt_div_iff₀ hn', one_mul] at h4
    rw [div_lt_iff₀ hn'] at h5
    refine ⟨norm_trailingCoeff_triangle hn h1 h2 h3 (by exact_mod_cast h4.le)
      (by exact_mod_cast h5) ?_ fun t ht => ?_, ?_⟩
    · obtain ⟨e1, e2, e3, e4⟩ := (hadm n hn).cast_floor_excess
      have : (x n : ℚ) + y n + w n = k n := by simp only [hx, hy, hw, hk, e1, e2, e3, e4]; ring
      exact_mod_cast this
    · rw [triangleSqFunction, dif_neg ht, spinTriangleCoefficient, cpow_half_sq]
    · have h := sin_pi_div_nat_pos (n := n) Nat.one_pos hn
      rw [Nat.cast_one, one_mul] at h
      positivity
  refine ⟨key.mono fun n ⟨⟨o, h1⟩, h2⟩ => ⟨o, by rw [h1]; positivity⟩, ?_⟩
  have L := ((((tendsto_mul_logSinFactorial (by linarith) lx).add
    (tendsto_mul_logSinFactorial (by linarith) ly)).add
    (tendsto_mul_logSinFactorial (by linarith) lw)).sub
    (tendsto_mul_logSinFactorial hs2 lk')).add tendsto_log_sin_pi_div_div
  rw [show 2 * quantumSixjVolumeTerm (π * a) (π * b) (π * c) =
      -Hyperbolic.lobachevsky (π * (a + b - c)) + -Hyperbolic.lobachevsky (π * (a + c - b)) +
        -Hyperbolic.lobachevsky (π * (b + c - a)) - -Hyperbolic.lobachevsky (π * (a + b + c)) +
          0 by
    have e : ∀ u, lobachevsky u = Hyperbolic.lobachevsky u := fun u => rfl
    simp only [quantumSixjVolumeTerm, e, mul_add, mul_sub]
    ring]
  refine L.congr' (key.mono fun n ⟨⟨_, h1⟩, h2⟩ => ?_)
  dsimp only
  rw [h1, Real.log_sqrt (by positivity), Real.log_mul h2.ne' (exp_ne_zero _), Real.log_exp]
  ring

/-- **The growth of `|ev_n|` in the hyperbolic range**, in terms of the greatest value `M` of the
Lobachevsky sum on the summation interval. -/
theorem tendsto_log_sixJLeadingAbs_of_isGreatest {θ : Fin 6 → ℝ}
    (h012 : IsHyperidealTriad (θ 0) (θ 1) (θ 2)) (h045 : IsHyperidealTriad (θ 0) (θ 4) (θ 5))
    (h315 : IsHyperidealTriad (θ 3) (θ 1) (θ 5)) (h342 : IsHyperidealTriad (θ 3) (θ 4) (θ 2))
    {b : ℕ → Fin 6 → ℚ} (hadm : ∀ n, 2 ≤ n → IsAdmissibleSpinTuple (b n))
    (hlim : ∀ i, Tendsto (fun n : ℕ => (b n i : ℝ) / n) atTop (𝓝 (θ i)))
    {τ : Fin 4 → ℝ} (hτ : τ = ![θ 0 + θ 1 + θ 2, θ 0 + θ 4 + θ 5, θ 1 + θ 3 + θ 5,
      θ 2 + θ 3 + θ 4])
    {σ : Fin 3 → ℝ} (hσ : σ = ![θ 0 + θ 1 + θ 3 + θ 4, θ 0 + θ 2 + θ 3 + θ 5,
      θ 1 + θ 2 + θ 4 + θ 5])
    {M : ℝ} (hM : IsGreatest
      ((fun x => quantumSixjExponent (fun j => π * τ j) (fun i => π * σ i) (π * x)) ''
        {x | x ≤ 2 ∧ (∀ j, τ j ≤ x) ∧ ∀ i, x ≤ σ i}) M) :
    (∀ᶠ n : ℕ in atTop,
      meromorphicOrderAt (racahSumFunction (b n)) (Complex.exp (π * Complex.I / n)) = 1) ∧
    Tendsto (fun n : ℕ => 2 * π / n * log (sixJLeadingAbs n (b n))) atTop
      (𝓝 (2 * M + 2 * (quantumSixjVolumeTerm (π * θ 0) (π * θ 1) (π * θ 2) +
        quantumSixjVolumeTerm (π * θ 0) (π * θ 4) (π * θ 5) +
        quantumSixjVolumeTerm (π * θ 3) (π * θ 1) (π * θ 5) +
        quantumSixjVolumeTerm (π * θ 3) (π * θ 4) (π * θ 2)))) := by
  set m : ℕ → Fin 6 → ℕ := fun n i => ⌊2 * b n i⌋₊ with hm
  set T : ℕ → Fin 4 → ℕ := fun n =>
    racahFaceSum (m n 0) (m n 1) (m n 2) (m n 3) (m n 4) (m n 5) with hT
  set Q : ℕ → Fin 3 → ℕ := fun n =>
    racahQuadSum (m n 0) (m n 1) (m n 2) (m n 3) (m n 4) (m n 5) with hQ
  -- the half sums are exact
  have hexact : ∀ n, 2 ≤ n →
      (∀ a, (T n a : ℝ) = ![(b n 0 : ℝ) + b n 1 + b n 2, (b n 0 : ℝ) + b n 4 + b n 5,
        (b n 1 : ℝ) + b n 3 + b n 5, (b n 2 : ℝ) + b n 3 + b n 4] a) ∧
      (∀ i, (Q n i : ℝ) = ![(b n 0 : ℝ) + b n 1 + b n 3 + b n 4,
        (b n 0 : ℝ) + b n 2 + b n 3 + b n 5, (b n 1 : ℝ) + b n 2 + b n 4 + b n 5] i) ∧
      T n 0 + T n 1 + T n 2 + T n 3 = Q n 0 + Q n 1 + Q n 2 := fun n hn => by
    obtain ⟨⟨⟨n₀, n₁, n₂, e0, e1, e2⟩, -, -, -, p, hp⟩, ⟨⟨n₀', n₄, n₅, -, e4, e5⟩, -, -, -, q, hq⟩,
      ⟨⟨n₃, -, -, e3, -, -⟩, -, -, -, r, hr⟩, ⟨-, -, -, -, u, hu⟩⟩ := hadm n hn
    have f : ∀ {i : Fin 6} {k : ℕ}, 2 * b n i = k → m n i = k := fun h => by
      simp only [hm, h, Nat.floor_natCast]
    have hp' : n₀ + n₁ + n₂ = 2 * p := by
      exact_mod_cast (show (n₀ : ℚ) + n₁ + n₂ = 2 * p by linarith)
    have hq' : n₀ + n₄ + n₅ = 2 * q := by
      exact_mod_cast (show (n₀ : ℚ) + n₄ + n₅ = 2 * q by linarith)
    have hr' : n₃ + n₁ + n₅ = 2 * r := by
      exact_mod_cast (show (n₃ : ℚ) + n₁ + n₅ = 2 * r by linarith)
    have hu' : n₃ + n₄ + n₂ = 2 * u := by
      exact_mod_cast (show (n₃ : ℚ) + n₄ + n₂ = 2 * u by linarith)
    have ev : ∀ (k : ℕ) (s : ℚ), k % 2 = 0 → (k : ℚ) = 2 * s →
        (((k / 2 : ℕ) : ℝ)) = (s : ℝ) := fun k s he hks => by
      obtain ⟨e, rfl⟩ : ∃ e, k = 2 * e := ⟨k / 2, by omega⟩
      rw [Nat.mul_div_cancel_left e two_pos]
      have : (e : ℚ) = s := by push_cast at hks; linarith
      rw [← this]
      push_cast
      rfl
    simp only [hT, hQ, racahFaceSum, racahQuadSum, f e0, f e1, f e2, f e3, f e4, f e5,
      Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one,
      Matrix.cons_val, IsEmpty.forall_iff, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, by omega⟩
    · rw [ev _ (b n 0 + b n 1 + b n 2) (by omega) (by push_cast; linarith)]; push_cast; ring
    · rw [ev _ (b n 0 + b n 4 + b n 5) (by omega) (by push_cast; linarith)]; push_cast; ring
    · rw [ev _ (b n 1 + b n 3 + b n 5) (by omega) (by push_cast; linarith)]; push_cast; ring
    · rw [ev _ (b n 2 + b n 3 + b n 4) (by omega) (by push_cast; linarith)]; push_cast; ring
    · rw [ev _ (b n 0 + b n 1 + b n 3 + b n 4) (by omega) (by push_cast; linarith)]
      push_cast; ring
    · rw [ev _ (b n 0 + b n 2 + b n 3 + b n 5) (by omega) (by push_cast; linarith)]
      push_cast; ring
    · rw [ev _ (b n 1 + b n 2 + b n 4 + b n 5) (by omega) (by push_cast; linarith)]
      push_cast; ring
  have l3 : ∀ i j k : Fin 6, Tendsto (fun n : ℕ => ((b n i : ℝ) + b n j + b n k) / n) atTop
      (𝓝 (θ i + θ j + θ k)) := fun i j k =>
    (((hlim i).add (hlim j)).add (hlim k)).congr fun n => by ring
  have l4 : ∀ i j k l : Fin 6, Tendsto (fun n : ℕ => ((b n i : ℝ) + b n j + b n k + b n l) / n)
      atTop (𝓝 (θ i + θ j + θ k + θ l)) := fun i j k l =>
    ((((hlim i).add (hlim j)).add (hlim k)).add (hlim l)).congr fun n => by ring
  have hTlim : ∀ a, Tendsto (fun n : ℕ => (T n a : ℝ) / n) atTop (𝓝 (τ a)) := by
    intro a
    have h2 : ∀ᶠ n : ℕ in atTop, ∀ a, (T n a : ℝ) = _ :=
      (eventually_ge_atTop 2).mono fun n hn => (hexact n hn).1
    subst hτ
    fin_cases a <;>
    · refine Tendsto.congr' (h2.mono fun n h => congrArg (· / (n : ℝ)) (h _).symm) ?_
      simpa using l3 _ _ _
  have hQlim : ∀ i, Tendsto (fun n : ℕ => (Q n i : ℝ) / n) atTop (𝓝 (σ i)) := by
    intro i
    have h2 : ∀ᶠ n : ℕ in atTop, ∀ i, (Q n i : ℝ) = _ :=
      (eventually_ge_atTop 2).mono fun n hn => (hexact n hn).2.1
    subst hσ
    fin_cases i <;>
    · refine Tendsto.congr' (h2.mono fun n h => congrArg (· / (n : ℝ)) (h _).symm) ?_
      simpa using l4 _ _ _ _
  obtain ⟨a1, a2, ⟨a3, a4⟩, ⟨a5, a6⟩, a7, a8⟩ := h012.bounds
  obtain ⟨b1, b2, ⟨b3, b4⟩, ⟨b5, b6⟩, b7, b8⟩ := h045.bounds
  obtain ⟨c1, c2, ⟨c3, c4⟩, ⟨c5, c6⟩, c7, c8⟩ := h315.bounds
  obtain ⟨d1, d2, ⟨d3, d4⟩, ⟨d5, d6⟩, d7, d8⟩ := h342.bounds
  have hτσ : (∀ j, 1 < τ j ∧ τ j < 2) ∧ ∀ i j, τ j < σ i ∧ σ i - τ j < 1 := by
    subst hτ hσ
    refine ⟨fun j => ?_, fun i j => ?_⟩
    · fin_cases j <;> simp <;> constructor <;> linarith
    · fin_cases i <;> fin_cases j <;> simp <;> constructor <;> linarith
  have hev : ∀ᶠ n : ℕ in atTop,
      meromorphicOrderAt (racahSumFunction (b n)) (Complex.exp (π * Complex.I / n)) = 1 ∧
      (‖meromorphicTrailingCoeffAt (racahSumFunction (b n)) (Complex.exp (π * Complex.I / n))‖ =
        n / sin (π / n) * ∑ z ∈ sixjRange n (T n) (Q n),
          exp (sixjTermExponent n (T n) (Q n) z)) ∧
      (sixjRange n (T n) (Q n)).Nonempty ∧ 0 < sin (π / n) ∧ 2 ≤ n := by
    have h1 : ∀ᶠ n in atTop, ∀ a, n < T n a ∧ T n a + 1 < 2 * n := eventually_all.2 fun a => by
      have l : Tendsto (fun n : ℕ => ((T n a + 1 : ℕ) : ℝ) / n) atTop (𝓝 (τ a)) := by
        have := (hTlim a).add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
        rw [add_zero] at this
        exact this.congr fun n => by push_cast; ring
      filter_upwards [(tendsto_order.1 (hTlim a)).1 1 (hτσ.1 a).1,
        (tendsto_order.1 l).2 2 (hτσ.1 a).2, eventually_gt_atTop 0] with n u1 u2 hn
      rw [lt_div_iff₀ (by exact_mod_cast hn), one_mul] at u1
      rw [div_lt_iff₀ (by exact_mod_cast hn)] at u2
      exact ⟨by exact_mod_cast u1, by exact_mod_cast u2⟩
    have h2 : ∀ᶠ n in atTop, ∀ i a, T n a ≤ Q n i ∧ Q n i < n + T n a :=
      eventually_all.2 fun i => eventually_all.2 fun a => by
        have l := (hQlim i).sub (hTlim a)
        filter_upwards [(tendsto_order.1 l).1 0 (by linarith [(hτσ.2 i a).1]),
          (tendsto_order.1 l).2 1 (hτσ.2 i a).2, eventually_gt_atTop 0] with n u1 u2 hn
        rw [← sub_div] at u1 u2
        rw [lt_div_iff₀ (by exact_mod_cast hn), zero_mul, sub_pos] at u1
        rw [div_lt_one (by exact_mod_cast hn), sub_lt_iff_lt_add] at u2
        exact ⟨by exact_mod_cast u1.le, by exact_mod_cast u2⟩
    filter_upwards [h1, h2, eventually_ge_atTop 2] with n g1 g2 hn
    have hne : (sixjRange n (T n) (Q n)).Nonempty := by
      obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (T n) Finset.univ_nonempty
      exact ⟨T n a, mem_sixjRange.2 ⟨(g1 a).2, fun j => ha j (Finset.mem_univ j),
        fun i => (g2 i a).1⟩⟩
    have hsin := sin_pi_div_nat_pos (n := n) Nat.one_pos hn
    rw [Nat.cast_one, one_mul] at hsin
    obtain ⟨o, c⟩ := norm_trailingCoeff_racahSum hn (T := T n) (Q := Q n)
      (s := Finset.Icc (max (max (T n 0) (T n 1)) (max (T n 2) (T n 3)))
        (min (Q n 0) (min (Q n 1) (Q n 2))))
      (fun z => by simp only [Finset.mem_Icc, max_le_iff, le_min_iff, Fin.forall_fin_succ,
        IsEmpty.forall_iff, and_true]; tauto)
      (hexact n hn).2.2 (fun z hz => by
        have := (g1 0).1
        simp only [Finset.mem_Icc, max_le_iff] at hz
        omega)
      (fun a i => (g2 i a).2) hne (f := racahSumFunction (b n))
      (fun t ht => by rw [racahSumFunction, dif_neg ht]; rfl)
    exact ⟨o, c, hne, hsin, hn⟩
  refine ⟨hev.mono fun n h => h.1, ?_⟩
  obtain ⟨P1, L1⟩ := tendsto_log_sqrt_triangleSq (fun n hn => (hadm n hn).1) (hlim 0) (hlim 1)
    (hlim 2) h012
  obtain ⟨P2, L2⟩ := tendsto_log_sqrt_triangleSq (fun n hn => (hadm n hn).2.1) (hlim 0) (hlim 4)
    (hlim 5) h045
  obtain ⟨P3, L3⟩ := tendsto_log_sqrt_triangleSq (fun n hn => (hadm n hn).2.2.1) (hlim 3) (hlim 1)
    (hlim 5) h315
  obtain ⟨P4, L4⟩ := tendsto_log_sqrt_triangleSq (fun n hn => (hadm n hn).2.2.2) (hlim 3) (hlim 4)
    (hlim 2) h342
  have LS := tendsto_log_sum_exp_sixjTermExponent hTlim hQlim
    (fun j => by linarith [(hτσ.1 j).1]) (fun j => (hτσ.1 j).2) (fun i j => (hτσ.2 i j).1)
    (fun i j => (hτσ.2 i j).2) hM
  have L := ((LS.const_mul 2).sub (tendsto_log_sin_pi_div_div.const_mul 2)).add
    (((L1.add L2).add L3).add L4)
  rw [mul_zero, sub_zero, ← mul_add, ← mul_add, ← mul_add] at L
  have L' := L.add ((tendsto_const_div_atTop_nhds_zero_nat (2 * π)).mul_const (Real.log 2))
  rw [zero_mul, add_zero] at L'
  refine L'.congr' ?_
  filter_upwards [hev, P1, P2, P3, P4] with n ⟨ho, hc, hne, hsin, hn⟩ ⟨o1, p1⟩ ⟨o2, p2⟩ ⟨o3, p3⟩
    ⟨o4, p4⟩
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hsum : 0 < ∑ z ∈ sixjRange n (T n) (Q n), exp (sixjTermExponent n (T n) (Q n) z) :=
    Finset.sum_pos (fun z _ => exp_pos _) hne
  rw [sixJLeadingAbs_eq_two_mul (hadm n hn) ho o1 o2 o3 o4]
  simp only [halfRoot, hc]
  rw [Real.log_mul two_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero hn' hsin.ne') hsum.ne')
      (mul_ne_zero (mul_ne_zero (mul_ne_zero p1.ne' p2.ne') p3.ne') p4.ne')),
    Real.log_mul (mul_ne_zero (div_ne_zero hn' hsin.ne') hsum.ne')
      (mul_ne_zero (mul_ne_zero (mul_ne_zero p1.ne' p2.ne') p3.ne') p4.ne'),
    Real.log_mul (div_ne_zero hn' hsin.ne') hsum.ne',
    Real.log_mul (mul_ne_zero (mul_ne_zero p1.ne' p2.ne') p3.ne') p4.ne',
    Real.log_mul (mul_ne_zero p1.ne' p2.ne') p3.ne', Real.log_mul p1.ne' p2.ne',
    ← inv_div (sin (π / n)), Real.log_inv]
  ring

end QuantumGroup
