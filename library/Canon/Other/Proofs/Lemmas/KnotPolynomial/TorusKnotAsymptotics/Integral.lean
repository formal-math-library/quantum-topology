import Canon.Other.Proofs.Lemmas.Analysis.StripShift
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnotAsymptotics.Kernel
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The Gaussian integral of a torus knot sum

The weighted quadratic Gauss sum of the torus knot with parameters `p` and `q` in colour `N` is a
Gaussian integral of the kernel. Moving the line of integration over the poles gives a term that
is periodic in `N` and an integral along the real axis.

## Main results

* `Canon.TorusKnotAsymptotics.four_mul_gaussSum`
* `Canon.TorusKnotAsymptotics.jump_add_period`
-/

noncomputable section

open Complex MeasureTheory Filter Topology Finset

namespace Canon.TorusKnotAsymptotics

variable (p q : ℕ)

/-- The width `π / (2 p q N)` of the Gaussian. -/
def width (N : ℕ) : ℝ := Real.pi / (2 * (p * q : ℕ) * N)

/-- The Gaussian `exp (i z² / (4 ε))`. -/
def gauss (ε : ℝ) (z : ℂ) : ℂ := exp (I * z ^ 2 / (4 * ε))

/-- The numerator `(ω ζ + σ)² sinh (q ω ζ) g (ω ζ)` of the shifted integrand. -/
def numer (σ : ℂ) (N : ℕ) (ζ : ℂ) : ℂ :=
  (omega * ζ + σ) ^ 2 * sinh (q * (omega * ζ)) * gauss (width p q N) (omega * ζ)

/-- The shifted integrand in the coordinate along the Gaussian. -/
def integrand (σ : ℂ) (N : ℕ) (ζ : ℂ) : ℂ := numer p q σ N ζ / denom p q (omega * ζ)

/-- The integral of the shifted integrand along the line at height `y`. -/
def lineIntegral (σ : ℂ) (N : ℕ) (y : ℝ) : ℂ := ∫ x : ℝ, integrand p q σ N (x + y * I)

/-- The contribution of the poles between the real axis and the two shifted lines. -/
def jump (N : ℕ) : ℂ :=
  (lineIntegral p q (Real.pi * I) N (-height) - lineIntegral p q (Real.pi * I) N 0) +
    (lineIntegral p q (-(Real.pi * I)) N 0 - lineIntegral p q (-(Real.pi * I)) N height)

/-- The integral of the kernel against `x exp (-x² / (4 ε))` along the real axis. -/
def axisIntegral (ε : ℝ) : ℂ :=
  ∫ x : ℝ, (x : ℂ) * kernel p q (omega * x) * Real.exp (-(x ^ 2 / (4 * ε)))

/-- The exponent base `p q l + s` of the `i`th term, `l = 2 i - (N - 1)`. -/
def point (N : ℕ) (s : ℝ) (i : ℕ) : ℝ := (p * q : ℕ) * (2 * i - ((N : ℝ) - 1)) + s

/-- The phase `exp (i ε u²)`. -/
def phase (ε u : ℝ) : ℂ := exp (I * ε * u ^ 2)

/-- The Gauss sum of the torus knot weighted by the squares. -/
def gaussSum (N : ℕ) : ℂ :=
  ∑ i ∈ range N,
    ((point p q N (p + q) i : ℂ) ^ 2 * phase (width p q N) (point p q N (p + q) i) -
      (point p q N (p - q) i : ℂ) ^ 2 * phase (width p q N) (point p q N (p - q) i))

/-- The Gauss sum of the torus knot. -/
def balanceSum (N : ℕ) : ℂ :=
  ∑ i ∈ range N, (phase (width p q N) (point p q N (p + q) i) -
    phase (width p q N) (point p q N (p - q) i))

variable {p q}

/-- The width is positive. -/
theorem width_pos (hp : 0 < p) (hq : 0 < q) {N : ℕ} (hN : 0 < N) : 0 < width p q N := by
  unfold width
  positivity

/-- On the line through the origin along the root the Gaussian is real. -/
theorem gauss_omega_mul (ε x : ℝ) : gauss ε (omega * x) = Real.exp (-(x ^ 2 / (4 * ε))) := by
  rw [gauss, mul_pow, omega_sq, ← mul_assoc, I_mul_I, ofReal_exp]
  congr 1
  push_cast
  ring

/-- The modulus of the Gaussian off the axis. -/
theorem norm_gauss_omega_mul (ε x y : ℝ) :
    ‖gauss ε (omega * (x + y * I))‖ = Real.exp (-((x ^ 2 - y ^ 2) / (4 * ε))) := by
  rw [gauss, mul_pow, omega_sq, ← mul_assoc, I_mul_I, norm_exp]
  congr 1
  rw [show -1 * ((x : ℂ) + y * I) ^ 2 / (4 * (ε : ℂ)) =
    (((-(x ^ 2 - y ^ 2) / (4 * ε) : ℝ)) : ℂ) + (((-(2 * x * y) / (4 * ε) : ℝ)) : ℂ) * I by
      push_cast; linear_combination (-(y : ℂ) ^ 2 / (4 * ε)) * (I_mul_I : I * I = -1)]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, zero_mul, sub_zero, add_zero]
  ring

/-- Translating the argument of the Gaussian by `π i` gives an exponential factor. -/
theorem two_sinh_mul_gauss (hp : 0 < p) (hq : 0 < q) {N : ℕ} (hN : 0 < N) (z : ℂ) :
    2 * sinh ((p * q : ℕ) * N * z) * gauss (width p q N) z =
      exp (Real.pi * (p * q : ℕ) * N / 2 * I) *
        (gauss (width p q N) (z - Real.pi * I) - gauss (width p q N) (z + Real.pi * I)) := by
  have h : ∀ s : ℂ, s ^ 2 = 1 → gauss (width p q N) (z - s * (Real.pi * I)) =
      exp (-(Real.pi * (p * q : ℕ) * N / 2 * I)) * exp (s * ((p * q : ℕ) * N * z)) *
        gauss (width p q N) z := fun s hs => by
    rw [gauss, gauss, ← exp_add, ← exp_add]
    congr 1
    have hM : ((p * q : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [width]
    push_cast at hM ⊢
    field_simp
    linear_combination (4 * (p : ℂ) * q * (-2 * s * z * Real.pi + Real.pi ^ 2 * I)) *
      (I_mul_I : I * I = -1) + (4 * (p : ℂ) * q * Real.pi ^ 2 * I ^ 3) * hs
  have hadd := h (-1) (by norm_num)
  have hsub := h 1 (by norm_num)
  rw [one_mul, one_mul] at hsub
  rw [show z - (-1) * (Real.pi * I) = z + Real.pi * I by ring, neg_one_mul] at hadd
  rw [hadd, hsub, exp_neg, sinh]
  field_simp

/-- The integrand on the three lines is continuous. -/
theorem continuous_integrand_line (hp : 0 < p) (hq : 0 < q) (σ : ℂ) (N : ℕ) (y : ℝ)
    (hy : y = 0 ∨ y = height ∨ y = -height) :
    Continuous fun x : ℝ => integrand p q σ N (x + y * I) := by
  have hd := (differentiable_denom (p := p) (q := q)).continuous
  refine Continuous.div (by unfold numer gauss; fun_prop) (hd.comp (by fun_prop)) fun x => ?_
  exact denom_ne_zero_line hp hq x y hy

/-- A bound of the integrand by a Gaussian on the three lines and far out in the strip. -/
theorem exists_norm_integrand_le (hp : 0 < p) (hq : 2 ≤ q) (σ : ℂ) {N : ℕ} (hN : 0 < N) :
    ∃ C, ∀ x y : ℝ, |y| ≤ height →
      (2 + 2 * height ≤ |x| ∨ y = 0 ∨ y = height ∨ y = -height) →
        ‖integrand p q σ N (x + y * I)‖ ≤ C * Real.exp (-(x ^ 2 / (8 * width p q N))) := by
  set ε := width p q N with hε
  have hε0 : 0 < ε := width_pos hp (by omega) hN
  obtain ⟨C, hC0, hC⟩ := exists_norm_denom_inv_le hp hq
  set h := height
  have hh : 0 < h := height_pos
  set a := h + ‖σ‖
  refine ⟨C * (a + 1) ^ 2 * Real.exp (q * h + h ^ 2 / (4 * ε) + 2 * ε * (q + 2) ^ 2),
    fun x y hy hxy => ?_⟩
  have hn : ‖((x : ℂ) + y * I)‖ ≤ |x| + h := (norm_add_le _ _).trans (by simp; linarith)
  have hz : ‖omega * (x + y * I)‖ ≤ |x| + h := by rw [norm_mul, norm_omega, one_mul]; exact hn
  have hp1 : ‖omega * (x + y * I) + σ‖ ^ 2 ≤ (a + 1) ^ 2 * Real.exp (2 * |x|) := by
    have h1 : ‖omega * (x + y * I) + σ‖ ≤ (a + 1) * Real.exp |x| := by
      refine (norm_add_le _ _).trans ?_
      have := Real.add_one_le_exp |x|
      nlinarith [abs_nonneg x, norm_nonneg σ]
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (le_of_eq ?_)
    rw [mul_pow, ← Real.exp_nat_mul]
    norm_num
  have hp2 : ‖sinh ((q : ℂ) * (omega * (x + y * I)))‖ ≤ Real.exp (q * (|x| + h)) := by
    refine (norm_sinh_le _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hz q.cast_nonneg
  have hy2 : y ^ 2 ≤ h ^ 2 := sq_le_sq' (abs_le.1 hy).1 (abs_le.1 hy).2
  rw [integrand, numer, div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_pow,
    norm_gauss_omega_mul, ← hε]
  calc ‖omega * (x + y * I) + σ‖ ^ 2 * ‖sinh ((q : ℂ) * (omega * (x + y * I)))‖ *
        Real.exp (-((x ^ 2 - y ^ 2) / (4 * ε))) * ‖(denom p q (omega * (x + y * I)))⁻¹‖
      ≤ (a + 1) ^ 2 * Real.exp (2 * |x|) * Real.exp (q * (|x| + h)) *
          Real.exp (-((x ^ 2 - y ^ 2) / (4 * ε))) * C :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hp1 hp2 (norm_nonneg _) (by positivity))
          (Real.exp_pos _).le) (hC x y hy hxy) (norm_nonneg _) (by positivity)
    _ = C * (a + 1) ^ 2 *
          Real.exp (2 * |x| + q * (|x| + h) + -((x ^ 2 - y ^ 2) / (4 * ε))) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ C * (a + 1) ^ 2 * Real.exp (q * h + h ^ 2 / (4 * ε) + 2 * ε * (q + 2) ^ 2 +
          -(x ^ 2 / (8 * ε))) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have hx2 : (q + 2 : ℝ) * |x| ≤ 2 * ε * (q + 2) ^ 2 + x ^ 2 / (8 * ε) := by
          rw [← sq_abs x]
          field_simp
          nlinarith [sq_nonneg (|x| - 4 * ε * (q + 2))]
        have hy3 : y ^ 2 / (4 * ε) ≤ h ^ 2 / (4 * ε) := by gcongr
        have e : -((x ^ 2 - y ^ 2) / (4 * ε)) =
            -(x ^ 2 / (8 * ε)) - x ^ 2 / (8 * ε) + y ^ 2 / (4 * ε) := by ring
        linarith
    _ = _ := by rw [Real.exp_add, ← mul_assoc]

/-- The integrand is integrable along the three lines. -/
theorem integrable_integrand_line (hp : 0 < p) (hq : 2 ≤ q) (σ : ℂ) {N : ℕ} (hN : 0 < N) (y : ℝ)
    (hy : y = 0 ∨ y = height ∨ y = -height) :
    Integrable fun x : ℝ => integrand p q σ N (x + y * I) := by
  obtain ⟨C, hC⟩ := exists_norm_integrand_le hp hq σ hN
  have hε := width_pos hp (show 0 < q by omega) hN
  refine Integrable.mono' ((integrable_exp_neg_mul_sq
    (show 0 < 1 / (8 * width p q N) by positivity)).const_mul C)
    (continuous_integrand_line hp (by omega) σ N y hy).aestronglyMeasurable
    (Eventually.of_forall fun x => (hC x y ?_ (Or.inr hy)).trans_eq (by ring_nf))
  rcases hy with rfl | rfl | rfl <;> simp [abs_of_pos height_pos, height_pos.le]

/-- Rectangles widening to a strip between two of the lines give the difference of the two line
integrals. -/
theorem tendsto_rectIntegral_integrand (hp : 0 < p) (hq : 2 ≤ q) (σ : ℂ) {N : ℕ} (hN : 0 < N)
    {a b : ℝ} (ha : a = 0 ∨ a = height ∨ a = -height) (hb : b = 0 ∨ b = height ∨ b = -height) :
    Tendsto (rectIntegral (integrand p q σ N) a b) atTop
      (𝓝 (lineIntegral p q σ N a - lineIntegral p q σ N b)) := by
  obtain ⟨C, hC⟩ := exists_norm_integrand_le hp hq σ hN
  have hε := width_pos hp (show 0 < q by omega) hN
  refine tendsto_rectIntegral (integrable_integrand_line hp hq σ hN a ha)
    (integrable_integrand_line hp hq σ hN b hb)
    (B := fun x => C * Real.exp (-(x ^ 2 / (8 * width p q N)))) ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 + 2 * height)] with x hx y hy
    have hle : ∀ c : ℝ, c = 0 ∨ c = height ∨ c = -height → -height ≤ c ∧ c ≤ height := by
      rintro c (rfl | rfl | rfl) <;> constructor <;> linarith [height_pos]
    have hy' : |y| ≤ height := abs_le.2 ⟨((le_min (hle a ha).1 (hle b hb).1).trans_lt hy.1).le,
      hy.2.trans (max_le (hle a ha).2 (hle b hb).2)⟩
    refine ⟨hC x y hy' (Or.inl (hx.trans (le_abs_self x))), ?_⟩
    have := hC (-x) y hy' (Or.inl (by simpa using hx.trans (le_abs_self x)))
    simpa using this
  · have h2 : Tendsto (fun x : ℝ => -(x ^ 2 / (8 * width p q N))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop two_ne_zero).atTop_div_const (by positivity))
    simpa using (Real.tendsto_exp_atBot.comp h2).const_mul C

/-- At a pole the numerator is periodic in the colour. -/
theorem numer_pole_add_period (hp : 0 < p) (hq : 0 < q) (σ : ℂ) {N : ℕ} (hN : 0 < N) (k : ℤ) :
    numer p q σ (N + 4 * (p * q)) (pole p q k) = numer p q σ N (pole p q k) := by
  have hM : ((p * q : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  have h : ∀ K : ℕ, 0 < K → gauss (width p q K) (omega * pole p q k) =
      exp (((-(k ^ 2 * K) : ℤ) : ℂ) * (Real.pi * I / (2 * (p * q : ℕ)))) := fun K hK => by
    have hK' : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
    have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [gauss, pole, width]
    congr 1
    rw [show omega * (((Real.pi * k / (p * q : ℕ) : ℝ) : ℂ) * omega) =
      ((Real.pi * k / (p * q : ℕ) : ℝ) : ℂ) * omega ^ 2 by ring, omega_sq, mul_pow, I_sq]
    push_cast at hM ⊢
    field_simp
    ring
  rw [numer, numer, h N hN, h _ (by positivity)]
  congr 1
  rw [exp_eq_exp_iff_exists_int]
  refine ⟨-k ^ 2, ?_⟩
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  push_cast at hM ⊢
  field_simp
  ring

/-- The contribution of the poles is periodic in the colour. -/
theorem jump_add_period (hp : 0 < p) (hq : 2 ≤ q) {N : ℕ} (hN : 0 < N) :
    jump p q (N + 4 * (p * q)) = jump p q N := by
  have hq0 : 0 < q := by omega
  set M := p * q with hM
  have hMR : (0 : ℝ) < M := Nat.cast_pos.2 (by positivity)
  have key : ∀ (σ : ℂ) (a b : ℝ) (lo hi : ℤ), a < b → (a = 0 ∨ a = height ∨ a = -height) →
      (b = 0 ∨ b = height ∨ b = -height) → a = lo / (M : ℝ) * height → b = hi / (M : ℝ) * height →
      (q : ℤ) ∣ lo → (q : ℤ) ∣ hi →
      lineIntegral p q σ (N + 4 * M) a - lineIntegral p q σ (N + 4 * M) b =
        lineIntegral p q σ N a - lineIntegral p q σ N b := by
    intro σ a b lo hi hab ha hb hlo hhi hdlo hdhi
    classical
    have hd : Differentiable ℂ fun ζ => denom p q (omega * ζ) :=
      differentiable_denom.comp (by fun_prop)
    have hnum : ∀ K, Differentiable ℂ (numer p q σ K) := fun K => by
      unfold numer gauss; fun_prop
    set S := ((Finset.Ioo lo hi).image (pole p q)).filter fun c => denom p q (omega * c) = 0
    have him : ∀ k ∈ Finset.Ioo lo hi, a < (pole p q k).im ∧ (pole p q k).im < b := fun k hk => by
      rw [Finset.mem_Ioo] at hk
      rw [pole_im, ← hM, hlo, hhi, mul_lt_mul_iff_left₀ height_pos,
        mul_lt_mul_iff_left₀ height_pos, div_lt_div_iff_of_pos_right hMR,
        div_lt_div_iff_of_pos_right hMR]
      exact_mod_cast hk
    refine lineIntegral_sub_eq_of_residues_eq (hnum (N + 4 * M)) (hnum N) hd (S := S) hab.le
      (fun c hc => ?_) (fun ζ h1 h2 hz => ?_) (fun c hc => ?_) (fun c hc => ?_)
      (tendsto_rectIntegral_integrand hp hq σ (by positivity) ha hb)
      (tendsto_rectIntegral_integrand hp hq σ hN ha hb)
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hc).1
      exact him k hk
    · obtain ⟨k, rfl, hk⟩ := exists_pole_of_denom_eq_zero hp hq0 hz
      refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨k, Finset.mem_Ioo.2 ?_, rfl⟩, hz⟩
      rw [pole_im, ← hM, hlo, mul_le_mul_iff_left₀ height_pos,
        div_le_div_iff_of_pos_right hMR] at h1
      rw [pole_im, ← hM, hhi, mul_le_mul_iff_left₀ height_pos,
        div_le_div_iff_of_pos_right hMR] at h2
      have h1' : lo ≤ k := by exact_mod_cast h1
      have h2' : k ≤ hi := by exact_mod_cast h2
      exact ⟨lt_of_le_of_ne h1' fun e => hk (e ▸ hdlo), lt_of_le_of_ne h2' fun e => hk (e ▸ hdhi)⟩
    · have hz := (Finset.mem_filter.1 hc).2
      refine ⟨hz, ?_⟩
      change deriv (denom p q ∘ fun y => omega * id y) c ≠ 0
      rw [((differentiable_denom _).hasDerivAt.comp c ((hasDerivAt_id c).const_mul omega)).deriv]
      simpa [omega_ne_zero] using deriv_denom_ne_zero hp hq0 hz
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hc).1
      exact numer_pole_add_period hp hq0 σ hN k
  have hq' : (q : ℤ) ∣ (M : ℕ) := by exact_mod_cast dvd_mul_left q p
  rw [jump, jump,
    key (Real.pi * I) (-height) 0 (-M) 0 (neg_neg_of_pos height_pos) (Or.inr (Or.inr rfl))
      (Or.inl rfl) (by push_cast; field_simp) (by simp) hq'.neg_right (dvd_zero _),
    key (-(Real.pi * I)) 0 height 0 M height_pos (Or.inl rfl) (Or.inr (Or.inl rfl)) (by simp)
      (by push_cast; field_simp) (dvd_zero _) hq']

/-- The contribution of the poles takes finitely many values. -/
theorem exists_jump_eq (hp : 0 < p) (hq : 2 ≤ q) {N : ℕ} (hN : 0 < N) :
    ∃ r ∈ range (4 * (p * q)), jump p q N = jump p q (r + 1) := by
  have hP : 0 < 4 * (p * q) := by positivity
  refine ⟨(N - 1) % (4 * (p * q)), Finset.mem_range.2 (Nat.mod_lt _ hP), ?_⟩
  have hstep : ∀ j r : ℕ, jump p q (r + 1 + 4 * (p * q) * j) = jump p q (r + 1) := by
    intro j r
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, ← add_assoc, jump_add_period hp hq (by omega), ih]
  conv_lhs => rw [show N = (N - 1) % (4 * (p * q)) + 1 + 4 * (p * q) * ((N - 1) / (4 * (p * q)))
    by have := Nat.mod_add_div (N - 1) (4 * (p * q)); omega]
  exact hstep _ _

/-- The second moment of a complex Gaussian. -/
theorem integral_sq_mul_exp {b : ℝ} (hb : 0 < b) (c : ℂ) :
    (Integrable fun t : ℝ => (t : ℂ) ^ 2 * exp (-b * t ^ 2 + c * t)) ∧
    ∫ t : ℝ, (t : ℂ) ^ 2 * exp (-b * t ^ 2 + c * t) =
      (1 / (2 * b) + c ^ 2 / (4 * b ^ 2)) * exp (c ^ 2 / (4 * b)) *
        ∫ t : ℝ, exp (-(b : ℂ) * t ^ 2) := by
  set E : ℝ → ℂ := fun t => exp (-b * t ^ 2 + c * t) with hE
  have hbre : (-(b : ℂ)).re < 0 := by simpa using hb
  have hint : ∀ c : ℂ, Integrable fun t : ℝ => exp (-b * t ^ 2 + c * t) := fun c => by
    simpa using integrable_cexp_quadratic' hbre c 0
  have hpow : ∀ k : ℕ, k ≤ 2 → Integrable fun t : ℝ => (t : ℂ) ^ k * E t := fun k hk => by
    refine Integrable.mono' (((hint (c.re + 2)).norm.add (hint (c.re - 2)).norm).const_mul 2)
      (by fun_prop) (Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply, hE, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, norm_exp,
      add_re, mul_re, neg_re, neg_im, ofReal_re, ofReal_im, sub_re, re_ofNat, im_ofNat, add_im,
      sub_im, mul_zero, sub_zero, ← ofReal_pow, neg_zero]
    have h1 : |t| ^ k ≤ 2 * (Real.exp (2 * t) + Real.exp (-(2 * t))) := by
      have := Real.add_one_le_exp |t|
      have h2 : Real.exp |t| ^ 2 ≤ Real.exp (2 * t) + Real.exp (-(2 * t)) := by
        rw [← Real.exp_nat_mul]
        rcases le_total 0 t with ht | ht
        · rw [abs_of_nonneg ht]; push_cast; linarith [Real.exp_pos (-(2 * t))]
        · rw [abs_of_nonpos ht]; push_cast; rw [mul_neg]; linarith [Real.exp_pos (2 * t)]
      have h3 : |t| ^ k ≤ Real.exp |t| ^ 2 :=
        (pow_le_pow_left₀ (abs_nonneg t) (by linarith) k).trans
          (pow_le_pow_right₀ (Real.one_le_exp (abs_nonneg t)) hk)
      linarith [Real.exp_pos (2 * t), Real.exp_pos (-(2 * t))]
    calc |t| ^ k * Real.exp (-b * t ^ 2 + c.re * t)
        ≤ 2 * (Real.exp (2 * t) + Real.exp (-(2 * t))) * Real.exp (-b * t ^ 2 + c.re * t) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = _ := by
          rw [mul_assoc, add_mul, ← Real.exp_add, ← Real.exp_add]
          ring_nf
  have h0 : Integrable E := hint c
  have h1 : Integrable fun t : ℝ => (t : ℂ) * E t := by simpa using hpow 1 (by norm_num)
  have h2 := hpow 2 le_rfl
  have hder : ∀ t : ℝ, HasDerivAt E ((-2 * b * t + c) * E t) t := fun t => by
    have he : HasDerivAt (fun z : ℂ => exp (-b * z ^ 2 + c * z))
        ((-2 * b * t + c) * exp (-b * t ^ 2 + c * t)) t := by
      refine ((((hasDerivAt_pow 2 (t : ℂ)).const_mul (-(b : ℂ))).add
        ((hasDerivAt_id (t : ℂ)).const_mul c)).cexp.congr_deriv ?_)
      simp; ring
    exact he.comp_ofReal
  have i1 := integral_eq_zero_of_hasDerivAt_of_integrable hder
    (((h1.const_mul (-2 * (b : ℂ))).add (h0.const_mul c)).congr
      (Eventually.of_forall fun t => by simp only [Pi.add_apply]; ring)) h0
  have i2 := integral_eq_zero_of_hasDerivAt_of_integrable
    (f := fun t : ℝ => (t : ℂ) * E t)
    (f' := fun t : ℝ => E t + (t : ℂ) * ((-2 * b * t + c) * E t))
    (fun t => by simpa using (hasDerivAt_id t).ofReal_comp.fun_mul (hder t))
    (by
      refine (h0.add ((h2.const_mul (-2 * (b : ℂ))).add (h1.const_mul c))).congr
        (Eventually.of_forall fun t => ?_)
      simp only [Pi.add_apply]
      ring) h1
  rw [show (fun t : ℝ => (-2 * (b : ℂ) * t + c) * E t) =
      fun t : ℝ => -2 * (b : ℂ) * ((t : ℂ) * E t) + c * E t from funext fun t => by ring,
    integral_add (h1.const_mul _) (h0.const_mul _), integral_const_mul, integral_const_mul] at i1
  rw [show (fun t : ℝ => E t + (t : ℂ) * ((-2 * (b : ℂ) * t + c) * E t)) =
      fun t : ℝ => E t + (-2 * (b : ℂ) * ((t : ℂ) ^ 2 * E t) + c * ((t : ℂ) * E t)) from
      funext fun t => by ring,
    integral_add h0 (((h2.const_mul _).add (h1.const_mul _)) : Integrable
      fun t : ℝ => -2 * (b : ℂ) * ((t : ℂ) ^ 2 * E t) + c * ((t : ℂ) * E t)),
    integral_add (h2.const_mul _) (h1.const_mul _), integral_const_mul, integral_const_mul] at i2
  refine ⟨h2, ?_⟩
  have hexp : ∫ t : ℝ, E t = exp (c ^ 2 / (4 * b)) * ∫ t : ℝ, exp (-(b : ℂ) * t ^ 2) := by
    have e1 := integral_cexp_quadratic hbre c 0
    have e2 := integral_cexp_quadratic hbre 0 0
    simp only [add_zero, zero_mul, zero_sub, neg_neg] at e1 e2
    rw [hE, e1, e2]
    simp [mul_comm, div_neg]
  have hb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  change ∫ t : ℝ, (t : ℂ) ^ 2 * E t = _
  rw [mul_assoc, ← hexp]
  field_simp
  linear_combination (-4 * (b : ℂ)) * i2 - (2 * c) * i1

/-- The exponential sum behind the Gauss sum, made symmetric, is a multiple of the kernel. -/
theorem sum_exp_sub_add_sum_exp_sub (N : ℕ) {z : ℂ} (hz : denom p q z ≠ 0) :
    ∑ i ∈ range N, (exp (point p q N (p + q) i * z) - exp (point p q N (p - q) i * z)) +
      ∑ i ∈ range N, (exp (point p q N (p + q) i * -z) - exp (point p q N (p - q) i * -z)) =
      4 * sinh ((p * q : ℕ) * N * z) * kernel p q z := by
  have h : ∀ (s : ℝ) (x : ℂ), ∑ i ∈ range N, exp (point p q N s i * x) =
      expSum N ((p * q : ℕ) * x) * exp (s * x) := fun s x => by
    rw [← expSum_neg, expSum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [← exp_add, point]
    push_cast
    ring_nf
  have h1 : expSum N ((p * q : ℕ) * z) * sinh (p * z) * denom p q z =
      sinh ((p * q : ℕ) * N * z) := by
    rw [mul_assoc, mul_comm (sinh _), denom_mul_sinh, expSum_mul_sinh]
    ring_nf
  simp only [sum_sub_distrib, h]
  simp only [mul_neg, expSum_neg]
  rw [kernel, ← h1, show 4 * (expSum N ((p * q : ℕ) * z) * sinh (p * z) * denom p q z) *
    (sinh (q * z) / denom p q z) =
      4 * expSum N ((p * q : ℕ) * z) * sinh (p * z) * sinh (q * z) by field_simp, sinh, sinh]
  push_cast
  simp only [add_mul, sub_mul, exp_neg, exp_add, exp_sub]
  field_simp
  ring

/-- The Gauss sum is the sum of the contribution of the poles and an integral along the axis. -/
theorem four_mul_gaussSum (hp : 0 < p) (hq : 2 ≤ q) (hpq : p.Coprime q) {N : ℕ} (hN : 0 < N)
    (h0 : balanceSum p q N = 0) :
    4 * (width p q N : ℂ) ^ 2 * (Real.sqrt (4 * Real.pi * width p q N) : ℝ) * gaussSum p q N =
      exp (Real.pi * (p * q : ℕ) * N / 2 * I) *
        (jump p q N + 4 * Real.pi * I * omega * axisIntegral p q (width p q N)) := by
  have hq0 : 0 < q := by omega
  set ε := width p q N with hε
  have hε0 : 0 < ε := width_pos hp hq0 hN
  set b : ℝ := 1 / (4 * ε) with hbdef
  have hb : 0 < b := by positivity
  have hG : ∫ t : ℝ, exp (-(b : ℂ) * t ^ 2) = (Real.sqrt (4 * Real.pi * ε) : ℝ) := by
    rw [show 4 * Real.pi * ε = Real.pi / b by rw [hbdef]; field_simp,
      ← integral_gaussian b, ← integral_complex_ofReal]
    push_cast
    rfl
  set S : ℂ → ℂ := fun z =>
    ∑ i ∈ range N, (exp (point p q N (p + q) i * z) - exp (point p q N (p - q) i * z))
  set W : ℝ → ℂ := fun t => (t : ℂ) ^ 2 * gauss ε (omega * t) * S (omega * t)
  have hterm : ∀ (u : ℝ) (t : ℝ), (t : ℂ) ^ 2 * gauss ε (omega * t) * exp (u * (omega * t)) =
      (t : ℂ) ^ 2 * exp (-b * t ^ 2 + omega * u * t) := fun u t => by
    rw [gauss_omega_mul, ofReal_exp, mul_assoc ((t : ℂ) ^ 2), ← exp_add]
    congr 2
    rw [hbdef]
    push_cast
    ring
  have hW : W = fun t : ℝ => ∑ i ∈ range N,
      ((t : ℂ) ^ 2 * exp (-b * t ^ 2 + omega * point p q N (p + q) i * t) -
        (t : ℂ) ^ 2 * exp (-b * t ^ 2 + omega * point p q N (p - q) i * t)) := by
    funext t
    simp only [W, S, mul_sum, mul_sub, hterm]
  have hpart : ∀ i ∈ range N, Integrable fun t : ℝ =>
      (t : ℂ) ^ 2 * exp (-b * t ^ 2 + omega * point p q N (p + q) i * t) -
        (t : ℂ) ^ 2 * exp (-b * t ^ 2 + omega * point p q N (p - q) i * t) := fun i _ =>
    (integral_sq_mul_exp hb _).1.sub (integral_sq_mul_exp hb _).1
  have hWint : Integrable W := by
    rw [hW]
    exact integrable_finsetSum _ hpart
  have hleft : ∫ t, W t = 4 * I * (ε : ℂ) ^ 2 * (Real.sqrt (4 * Real.pi * ε) : ℝ) *
      gaussSum p q N := by
    have hm : ∀ u : ℝ, ∫ t : ℝ, (t : ℂ) ^ 2 * exp (-b * t ^ 2 + omega * u * t) =
        (2 * ε * phase ε u + 4 * I * ε ^ 2 * (u ^ 2 * phase ε u)) *
          (Real.sqrt (4 * Real.pi * ε) : ℝ) := fun u => by
      rw [(integral_sq_mul_exp hb _).2, hG, phase, mul_pow, omega_sq, hbdef]
      have hε' : (ε : ℂ) ≠ 0 := ofReal_ne_zero.2 hε0.ne'
      push_cast
      congr 1
      rw [show I * (u : ℂ) ^ 2 / (4 * (1 / (4 * (ε : ℂ)))) = I * ε * u ^ 2 by field_simp]
      field_simp
      ring
    rw [hW, integral_finsetSum _ hpart,
      sum_congr rfl fun i _ =>
        (integral_sub (integral_sq_mul_exp hb _).1 (integral_sq_mul_exp hb _).1).trans
          (by rw [hm, hm]), gaussSum, ← hε]
    rw [balanceSum, ← hε] at h0
    simp only [← sub_mul, ← sum_mul]
    simp only [add_sub_add_comm, sum_add_distrib, ← mul_sub, ← mul_sum, h0, mul_zero, zero_add]
    ring
  set φ := exp (Real.pi * (p * q : ℕ) * N / 2 * I) with hφ
  have hD : ∀ t : ℝ, denom p q (omega * t) ≠ 0 := fun t => by
    simpa using denom_ne_zero_line hp hq0 t 0 (Or.inl rfl)
  have hsym : ∀ t : ℝ, W t + W (-t) = (-I) * φ * 2 *
      (-integrand p q (Real.pi * I) N (((t - height : ℝ) : ℂ) + ((-height : ℝ) : ℂ) * I) +
        integrand p q (-(Real.pi * I)) N (((t + height : ℝ) : ℂ) + (height : ℂ) * I)) := by
    intro t
    have e : ((Real.pi : ℂ) * omega) = (height : ℂ) + (height : ℂ) * I := by
      apply Complex.ext <;> simp [omega_re, omega_im, height] <;> ring
    have ew : ∀ s : ℂ, omega * ((t : ℂ) + s * (Real.pi * omega)) =
        omega * t + s * (Real.pi * I) := fun s => by
      linear_combination (s * (Real.pi : ℂ)) * omega_sq
    have e1 : omega * (((t - height : ℝ) : ℂ) + ((-height : ℝ) : ℂ) * I) =
        omega * t - Real.pi * I := by
      have := ew (-1)
      push_cast
      linear_combination this + omega * e
    have e2 : omega * (((t + height : ℝ) : ℂ) + (height : ℂ) * I) = omega * t + Real.pi * I := by
      have := ew 1
      push_cast
      linear_combination this - omega * e
    have k1 : kernel p q (omega * t - Real.pi * I) = -kernel p q (omega * t) := by
      have := kernel_add_pi_mul_I hpq (omega * t - Real.pi * I)
      rw [sub_add_cancel] at this
      rw [this, neg_neg]
    have k2 := kernel_add_pi_mul_I hpq (omega * t)
    have hint : ∀ (σ z : ℂ) (ζ : ℂ), omega * ζ = z → integrand p q σ N ζ =
        (z + σ) ^ 2 * kernel p q z * gauss ε z := fun σ z ζ h => by
      rw [integrand, numer, kernel, h, ← hε]; ring
    rw [hint _ _ _ e1, hint _ _ _ e2, k1, k2]
    have hs := sum_exp_sub_add_sum_exp_sub N (hD t)
    have hg := two_sinh_mul_gauss hp hq0 hN (omega * t)
    rw [← hε, ← hφ] at hg
    simp only [W, ofReal_neg, mul_neg, neg_sq, neg_mul]
    have hev : gauss ε (-(omega * t)) = gauss ε (omega * t) := by simp [gauss]
    rw [hev]
    simp only [S] at hs ⊢
    linear_combination ((t : ℂ) ^ 2 * gauss ε (omega * t)) * hs +
      (2 * (t : ℂ) ^ 2 * kernel p q (omega * t)) * hg +
      (2 * (t : ℂ) ^ 2 * kernel p q (omega * t) * φ *
        (gauss ε (omega * t - Real.pi * I) - gauss ε (omega * t + Real.pi * I))) *
          (I_mul_I : I * I = -1) +
      (2 * I * φ * kernel p q (omega * t) * (t : ℂ) ^ 2 *
        (gauss ε (omega * t - Real.pi * I) - gauss ε (omega * t + Real.pi * I))) * omega_sq
  have i1 : Integrable fun t : ℝ => integrand p q (Real.pi * I) N
      (((t - height : ℝ) : ℂ) + ((-height : ℝ) : ℂ) * I) :=
    (integrable_integrand_line hp hq _ hN (-height) (Or.inr (Or.inr rfl))).comp_sub_right height
  have i2 : Integrable fun t : ℝ => integrand p q (-(Real.pi * I)) N
      (((t + height : ℝ) : ℂ) + (height : ℂ) * I) :=
    (integrable_integrand_line hp hq _ hN height (Or.inr (Or.inl rfl))).comp_add_right height
  have haxis : lineIntegral p q (-(Real.pi * I)) N 0 - lineIntegral p q (Real.pi * I) N 0 =
      -(4 * Real.pi * I * omega) * axisIntegral p q ε := by
    rw [lineIntegral, lineIntegral, ← integral_sub
      (integrable_integrand_line hp hq _ hN 0 (Or.inl rfl))
      (integrable_integrand_line hp hq _ hN 0 (Or.inl rfl)), axisIntegral, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [integrand, numer, kernel, ofReal_zero, zero_mul, add_zero, ← hε, gauss_omega_mul]
    ring
  have hright : 2 * ∫ t, W t = (-I) * φ * 2 *
      (-lineIntegral p q (Real.pi * I) N (-height) +
        lineIntegral p q (-(Real.pi * I)) N height) := by
    rw [two_mul]
    conv_lhs => arg 2; rw [← integral_neg_eq_self (fun t : ℝ => W t) volume]
    rw [← integral_add hWint hWint.comp_neg, integral_congr_ae (Eventually.of_forall hsym),
      integral_const_mul, integral_add (by simpa using i1.neg) i2, integral_neg]
    rw [integral_sub_right_eq_self (μ := volume)
        (fun x : ℝ => integrand p q (Real.pi * I) N (x + ((-height : ℝ) : ℂ) * I)) height,
      integral_add_right_eq_self (μ := volume)
        (fun x : ℝ => integrand p q (-(Real.pi * I)) N (x + (height : ℂ) * I)) height]
    rfl
  rw [hleft] at hright
  simp only [jump]
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero)
  linear_combination hright - (2 * I * φ) * haxis

end Canon.TorusKnotAsymptotics

end
