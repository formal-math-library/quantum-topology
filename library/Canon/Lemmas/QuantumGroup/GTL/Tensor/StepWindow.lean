/-
Symmetric windows of the solutions of a difference equation with step ω, and their Fourier series.
-/
import Canon.Lemmas.QuantumGroup.GTL.MonodromyLimit
import Canon.Lemmas.QuantumGroup.GTL.Tensor.StepSolution
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

/-!
# Windows of step solutions

Let `L z = a / z² + O(z⁻³)`, let `B z = exp (-L z)` far out and `Im ω > 0`, and let `M` be the sum
of the translates of `L` by integers.  High up in the upper half plane the symmetric windows of
`∏ n, B (s + n ω)` tend to `exp (-πi κ - ∑ n, M (s + n ω))`, `κ = -a / ω`, although the double
series does not converge absolutely.  When `L` is a series in `1 / z`, the sum of the `M` is a
Fourier series in `exp (2πi s)`.

## Main results

* `QuantumGroup.GTL.tendsto_sum_window_tsum_step`: the symmetric sums.
* `QuantumGroup.GTL.IsStep.tendsto_window_stepSolution`: the windows of the step solution.
* `QuantumGroup.GTL.hasSum_periodSum`: the Fourier series.
-/

noncomputable section

open Filter Topology Finset
open scoped Real

namespace QuantumGroup.GTL

variable {R : Type*}

/-- The sum of the translates by integers. -/
def periodSum [AddCommMonoid R] [TopologicalSpace R] (L : ℂ → R) (z : ℂ) : R :=
  ∑' m : ℤ, L (z + m)

/-- The coefficient of `exp (2πinz)` in the sum of the translates of `z^(-k)`. -/
def periodTerm (n k : ℕ) : ℂ :=
  (-2 * π * Complex.I) ^ k * (n : ℂ) ^ (k - 1) / (k - 1).factorial

/-- The Fourier coefficient of the sum of the translates of `∑' k, z^(-k) ℓ k`. -/
def periodCoeff [AddCommMonoid R] [TopologicalSpace R] [Module ℂ R] (ℓ : ℕ → R) (n : ℕ) : R :=
  ∑' k : ℕ, periodTerm n k • ℓ k

/-- The symmetric partial sums of a summable family over the integers tend to its sum. -/
theorem tendsto_sum_window {M : Type*} [AddCommMonoid M] [TopologicalSpace M] {f : ℤ → M}
    {x : M} (h : HasSum f x) :
    Tendsto (fun N : ℕ => ∑ k ∈ range (2 * N + 1), f ((k : ℤ) - N)) atTop (𝓝 x) := by
  have e : ∀ N : ℕ, ∑ k ∈ range (2 * N + 1), f ((k : ℤ) - N) =
      ∑ m ∈ (range (2 * N + 1)).image fun k : ℕ => (k : ℤ) - N, f m := fun N => by
    rw [sum_image fun x _ y _ hxy => by simpa using hxy]
  simp only [e]
  refine Tendsto.comp (g := fun u : Finset ℤ => ∑ m ∈ u, f m) h
    (tendsto_atTop.2 fun t => ?_)
  filter_upwards [eventually_ge_atTop (t.sup Int.natAbs)] with N hN m hm
  have hm' : m.natAbs ≤ N := (le_sup (f := Int.natAbs) hm).trans hN
  exact mem_image.2 ⟨(m + N).toNat, mem_range.2 (by omega), by omega⟩

/-- The inverse squares of the translates by integers are summable. -/
theorem summable_inv_norm_sq (z : ℂ) : Summable fun k : ℤ => (‖z + k‖ ^ 2)⁻¹ :=
  (EisensteinSeries.linear_right_summable z 1 (le_refl (2 : ℤ))).norm.congr fun k => by simp

/-- A reciprocal of a product is bounded by the reciprocals of the squares. -/
theorem inv_norm_mul_le (z w : ℂ) : ‖(z * w)⁻¹‖ ≤ (‖z‖ ^ 2)⁻¹ + (‖w‖ ^ 2)⁻¹ := by
  rw [norm_inv, norm_mul, mul_inv, ← inv_pow, ← inv_pow]
  nlinarith [sq_nonneg (‖z‖⁻¹ - ‖w‖⁻¹), sq_nonneg ‖z‖⁻¹, sq_nonneg ‖w‖⁻¹]

/-- In the upper half plane a translate is not much shorter than its argument. -/
theorem norm_le_mul_norm_add {z w : ℂ} (hw : 0 < w.im) (hz : 0 ≤ z.im) :
    ‖z‖ ≤ (1 + ‖w‖ / w.im) * ‖z + w‖ := by
  have h1 : ‖z‖ ≤ ‖z + w‖ + ‖w‖ := by simpa using norm_sub_le (z + w) w
  have h2 : w.im ≤ ‖z + w‖ := by
    calc w.im ≤ (z + w).im := by simp [hz]
      _ ≤ _ := Complex.im_le_norm _
  have h3 : ‖w‖ ≤ ‖w‖ / w.im * ‖z + w‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hw]
    exact mul_le_mul_of_nonneg_left h2 (norm_nonneg w)
  linarith

variable {ω : ℂ}

/-- The inverse squares along a half line into the upper half plane are summable. -/
theorem summable_inv_norm_sq_step (hω : 0 < ω.im) {w : ℂ} (hw : 0 < w.im) :
    Summable fun n : ℕ => (‖w + n * ω‖ ^ 2)⁻¹ := by
  set c := min w.im ω.im
  have hc : 0 < c := lt_min hw hω
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (((summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)).mul_left (c ^ 2)⁻¹)
  rw [← mul_inv, ← mul_pow]
  refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 2)
  calc c * (n + 1 : ℕ) = c + n * c := by push_cast; ring
    _ ≤ w.im + n * ω.im := add_le_add (min_le_left _ _)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg n))
    _ = (w + n * ω).im := by simp
    _ ≤ _ := Complex.im_le_norm _

/-- The inverse cubes over a translated half lattice in the upper half plane are summable. -/
theorem summable_inv_norm_cube (hω : 0 < ω.im) {s : ℂ} (hs : 0 < s.im) :
    Summable fun p : ℤ × ℕ => (‖s + p.1 + p.2 * ω‖ ^ 3)⁻¹ := by
  set z : UpperHalfPlane := ⟨ω, hω⟩
  set c := EisensteinSeries.r z
  have hc : 0 < c := EisensteinSeries.r_pos z
  set K := 1 + ‖s‖ / s.im
  let e : ℤ × ℕ → (Fin 2 → ℤ) := fun p => ![(p.2 : ℤ), p.1]
  have he : Function.Injective e := fun p q h => by
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_inj] at h0 h1
    exact Prod.ext h1 h0
  have hsum := ((EisensteinSeries.summable_one_div_norm_rpow (k := 3) (by norm_num)).comp_injective
    he).mul_left (K ^ 3 / c ^ 3)
  refine hsum.of_norm_bounded_eventually ?_
  filter_upwards [(Set.finite_singleton (0 : ℤ × ℕ)).compl_mem_cofinite] with p hp
  have hx : e p ≠ 0 := fun h => hp (he (by rw [h]; ext i; fin_cases i <;> rfl))
  have h1 : c * ‖e p‖ ≤ ‖(p.1 : ℂ) + p.2 * ω‖ := by
    simpa [e, z, c, add_comm] using EisensteinSeries.r_mul_max_le z hx
  have h2 : ‖(p.1 : ℂ) + p.2 * ω‖ ≤ K * ‖s + p.1 + p.2 * ω‖ := by
    rw [show s + (p.1 : ℂ) + p.2 * ω = (p.1 : ℂ) + p.2 * ω + s by ring]
    refine norm_le_mul_norm_add hs ?_
    simp
    positivity
  have hpos : 0 < c * ‖e p‖ := mul_pos hc (norm_pos_iff.2 hx)
  simp only [Function.comp_apply]
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (norm_nonneg _),
    show (3 : ℝ) = (3 : ℕ) from rfl, Real.rpow_natCast, div_mul_eq_mul_div, ← div_eq_mul_inv,
    div_div, ← mul_pow, mul_comm (‖e p‖) c, ← div_pow, ← inv_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 3
  have hK : 0 < K := by positivity
  rw [inv_le_iff_one_le_mul₀ (by
    by_contra h
    nlinarith [norm_nonneg (s + (p.1 : ℂ) + p.2 * ω)]), div_mul_eq_mul_div, le_div_iff₀ hpos]
  linarith

/-- A summable telescoping series sums to the first term minus the limit. -/
theorem hasSum_sub_succ {M : Type*} [NormedAddCommGroup M] {f : ℕ → M} {x : M}
    (h : Summable fun n => f n - f (n + 1)) (hf : Tendsto f atTop (𝓝 x)) :
    HasSum (fun n => f n - f (n + 1)) (f 0 - x) := by
  obtain ⟨l, hl⟩ := h
  have h1 := hl.tendsto_sum_nat
  simp only [sum_range_sub' f] at h1
  rwa [tendsto_nhds_unique (hf.const_sub (f 0)) h1]

/-- The telescoping series along the step. -/
theorem hasSum_inv_mul_step (hω : 0 < ω.im) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun n : ℕ => ((w + n * ω) * (w + n * ω + ω))⁻¹) (ω * w)⁻¹ := by
  have hne : ∀ z : ℂ, 0 < z.im → z ≠ 0 := fun z hz h => by simp [h] at hz
  have himn : ∀ n : ℕ, 0 < (w + n * ω).im := fun n => by
    simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul,
      add_zero]
    positivity
  have hω0 := hne ω hω
  set f : ℕ → ℂ := fun n => (ω * (w + n * ω))⁻¹
  have hsucc : ∀ n : ℕ, w + ((n + 1 : ℕ) : ℂ) * ω = w + n * ω + ω := fun n => by push_cast; ring
  have e : ∀ n : ℕ, ((w + n * ω) * (w + n * ω + ω))⁻¹ = f n - f (n + 1) := fun n => by
    have h1 := hne _ (himn n)
    have h2 : w + n * ω + ω ≠ 0 := hsucc n ▸ hne _ (himn (n + 1))
    simp only [f, hsucc]
    field_simp
    ring
  simp only [e]
  have hf0 : Tendsto f atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 := (Real.continuous_sqrt.tendsto 0).comp
      (summable_inv_norm_sq_step hω hw).tendsto_atTop_zero
    rw [Real.sqrt_zero] at h2
    refine (show (0 : ℝ) = ‖ω‖⁻¹ * 0 by simp) ▸ (h2.const_mul ‖ω‖⁻¹).congr fun n => ?_
    simp [f, Real.sqrt_inv, norm_inv, mul_comm]
  have h := hasSum_sub_succ (f := f) ?_ hf0
  · simpa [f] using h
  · simp only [← e]
    refine Summable.of_norm_bounded ((summable_inv_norm_sq_step hω hw).add
      ((summable_nat_add_iff 1).2 (summable_inv_norm_sq_step hω hw))) fun n => ?_
    rw [hsucc]
    exact inv_norm_mul_le _ _

/-- A point of the upper half plane is not an integer. -/
theorem mem_integerComplement_of_im_pos {z : ℂ} (hz : 0 < z.im) : z ∈ Complex.integerComplement :=
  Complex.mem_integerComplement_iff.2 fun ⟨n, hn⟩ => by simp [← hn] at hz

/-- The translates by integers of a telescoping term. -/
theorem hasSum_inv_mul_int (hω : 0 < ω.im) {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun k : ℤ => ((z + k) * (z + k + ω))⁻¹)
      (ω⁻¹ * (π * Complex.cot (π * z) - π * Complex.cot (π * (z + ω)))) := by
  have hz' : 0 < (z + ω).im := by simp; linarith
  obtain ⟨l, hl⟩ : Summable fun k : ℤ => ((z + k) * (z + k + ω))⁻¹ := by
    refine Summable.of_norm_bounded ((summable_inv_norm_sq z).add (summable_inv_norm_sq (z + ω)))
      fun k => ?_
    rw [show z + ω + (k : ℂ) = z + k + ω by ring]
    exact inv_norm_mul_le _ _
  have h := ((tendsto_window_inv (mem_integerComplement_of_im_pos hz)).sub
    (tendsto_window_inv (mem_integerComplement_of_im_pos hz'))).const_mul ω⁻¹
  have e : l = ω⁻¹ * (π * Complex.cot (π * z) - π * Complex.cot (π * (z + ω))) := by
    refine tendsto_nhds_unique (tendsto_sum_window hl) (h.congr fun N => ?_)
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have h1 : z + ((k : ℂ) - N) ≠ 0 := fun h => by
      have := congrArg Complex.im h; simp at this; linarith
    have h2 : z + ((k : ℂ) - N) + ω ≠ 0 := fun h => by
      have := congrArg Complex.im h; simp at this; linarith
    have h3 : ω ≠ 0 := fun h => by simp [h] at hω
    push_cast
    rw [show z + ω + ((k : ℂ) - N) = z + ((k : ℂ) - N) + ω by ring]
    field_simp
    ring
  exact e ▸ hl

/-- High up `π cot (π z)` is `-πi` up to an exponentially small error. -/
theorem norm_cot_add_pi_I_le {z : ℂ} (hz : 0 < z.im) :
    ‖π * Complex.cot (π * z) + π * Complex.I‖ ≤
      2 * π * Real.exp (-(2 * π) * z.im) / (1 - Real.exp (-(2 * π) * z.im)) := by
  set q := Complex.exp (2 * π * Complex.I * z)
  have hq : ‖q‖ = Real.exp (-(2 * π) * z.im) := norm_exp_two_pi z
  have hq1 : ‖q‖ < 1 := by
    rw [hq, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  have hne : 1 - q ≠ 0 := sub_ne_zero.2 fun h => by simp [← h] at hq1
  have e : π * Complex.cot (π * z) + π * Complex.I = -(2 * π * Complex.I) * (q / (1 - q)) := by
    rw [pi_mul_cot_pi_q_exp ⟨z, hz⟩, tsum_geometric_of_norm_lt_one hq1]
    field_simp
    ring
  rw [e, norm_mul, norm_neg, norm_div, ← hq,
    show ‖2 * (π : ℂ) * Complex.I‖ = 2 * π by simp [abs_of_pos Real.pi_pos], mul_div_assoc]
  gcongr
  · simpa using norm_sub_norm_le (1 : ℂ) q


/-- The values of `π cot (π z)` along the step differ from `-πi` summably. -/
theorem summable_cot_step (hω : 0 < ω.im) {s : ℂ} (hs : 0 < s.im) :
    Summable fun n : ℕ => π * Complex.cot (π * (s + n * ω)) + π * Complex.I := by
  set r := Real.exp (-(2 * π) * ω.im)
  have hr : r < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  set q := Real.exp (-(2 * π) * s.im)
  have hq : q < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left (2 * π * q / (1 - q)))
    fun n => ?_
  have hn : 0 < (s + n * ω).im := by
    simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul,
      add_zero]
    positivity
  refine (norm_cot_add_pi_I_le hn).trans ?_
  have he : Real.exp (-(2 * π) * (s + n * ω).im) = q * r ^ n := by
    simp only [q, r, ← Real.exp_nat_mul, ← Real.exp_add, Complex.add_im, Complex.mul_im,
      Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    congr 1
    ring
  rw [he, div_mul_eq_mul_div, mul_assoc (2 * π)]
  have : q * r ^ n ≤ q := mul_le_of_le_one_right (Real.exp_pos _).le
    (pow_le_one₀ (Real.exp_pos _).le hr.le)
  gcongr

section Double

variable [NormedCommRing R] [NormedAlgebra ℂ R] [CompleteSpace R] {L : ℂ → R} {a : R} {r C : ℝ}

omit [CompleteSpace R] in
/-- The term left after taking away the telescoping one is of third order. -/
theorem norm_sub_telescope_le (hω : 0 < ω.im)
    (hL : ∀ z : ℂ, r < ‖z‖ → ‖L z - (z ^ 2)⁻¹ • a‖ ≤ C * (‖z‖ ^ 3)⁻¹) {z : ℂ} (hz : 0 < z.im)
    (hr : r < z.im) :
    ‖L z - (z * (z + ω))⁻¹ • a‖ ≤
      (C + ‖ω‖ * ‖a‖ * (1 + ‖ω‖ / ω.im)) * (‖z‖ ^ 3)⁻¹ := by
  have h0 : z ≠ 0 := fun h => by simp [h] at hz
  have h1 : z + ω ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith
  have hsplit : L z - (z * (z + ω))⁻¹ • a =
      (L z - (z ^ 2)⁻¹ • a) + (ω / (z ^ 2 * (z + ω))) • a := by
    rw [show ω / (z ^ 2 * (z + ω)) = (z ^ 2)⁻¹ - (z * (z + ω))⁻¹ by field_simp; ring, sub_smul]
    abel
  rw [hsplit, add_mul]
  refine (norm_add_le _ _).trans (add_le_add (hL z (hr.trans_le (Complex.im_le_norm z))) ?_)
  refine (norm_smul_le _ _).trans ?_
  rw [norm_div, norm_mul, norm_pow]
  have hb := norm_le_mul_norm_add (w := ω) hω hz.le
  have hzp : 0 < ‖z‖ := norm_pos_iff.2 h0
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (pow_pos hzp 2) (norm_pos_iff.2 h1))]
  have : 1 ≤ (1 + ‖ω‖ / ω.im) * ‖z + ω‖ * ‖z‖⁻¹ := by
    rw [le_mul_inv_iff₀ hzp, one_mul]
    exact hb
  calc ‖ω‖ * ‖a‖ ≤ ‖ω‖ * ‖a‖ * ((1 + ‖ω‖ / ω.im) * ‖z + ω‖ * ‖z‖⁻¹) :=
        le_mul_of_one_le_right (by positivity) this
    _ = _ := by field_simp

/-- **Symmetric sums of the step series.**  High up in the upper half plane the series along the
step and over the translates converge, and the symmetric sums of the former exceed the sum of
the latter by `πi κ`, `κ = -a / ω`. -/
theorem tendsto_sum_window_tsum_step (hω : 0 < ω.im)
    (hL : ∀ z : ℂ, r < ‖z‖ → ‖L z - (z ^ 2)⁻¹ • a‖ ≤ C * (‖z‖ ^ 3)⁻¹) {s : ℂ} (hs : 0 < s.im)
    (hr : r < s.im) :
    (∀ k : ℤ, Summable fun n : ℕ => L (s + k + n * ω)) ∧
      Summable (fun n : ℕ => periodSum L (s + n * ω)) ∧
      Tendsto (fun N : ℕ => ∑ k ∈ range (2 * N + 1), ∑' n : ℕ, L (s + ((k : ℂ) - N) + n * ω)) atTop
        (𝓝 ((π * Complex.I) • (-(ω⁻¹ • a)) + ∑' n : ℕ, periodSum L (s + n * ω))) := by
  have him : ∀ (k : ℤ) (n : ℕ), s.im ≤ (s + k + n * ω).im := fun k n => by simp; positivity
  set D : ℂ → R := fun z => L z - (z * (z + ω))⁻¹ • a
  set F : ℤ × ℕ → R := fun p => D (s + p.1 + p.2 * ω)
  have hF : Summable F := Summable.of_norm_bounded
    ((summable_inv_norm_cube hω hs).mul_left (C + ‖ω‖ * ‖a‖ * (1 + ‖ω‖ / ω.im)))
    fun p => norm_sub_telescope_le hω hL (hs.trans_le (him _ _)) (hr.trans_le (him _ _))
  -- along the step
  have hrow : ∀ k : ℤ, HasSum (fun n : ℕ => L (s + k + n * ω))
      ((∑' n : ℕ, F (k, n)) + (ω * (s + k))⁻¹ • a) := fun k => by
    have h := (hF.prod_factor k).hasSum.add
      ((hasSum_inv_mul_step hω (w := s + k) (by simpa using hs)).smul_const a)
    simpa [F, D] using h
  -- over the translates
  set c : ℕ → ℂ := fun n => π * Complex.cot (π * (s + n * ω))
  have hcol : ∀ n : ℕ, periodSum L (s + n * ω) =
      (∑' k : ℤ, F (k, n)) + (ω⁻¹ * (c n - c (n + 1))) • a := fun n => by
    have hn : 0 < (s + n * ω).im := by simpa using hs.trans_le (him 0 n)
    have h := (hF.prod_symm.prod_factor n).hasSum.add ((hasSum_inv_mul_int hω hn).smul_const a)
    have e : ∀ k : ℤ, s + k + n * ω = s + n * ω + k := fun k => by ring
    have hc1 : c (n + 1) = π * Complex.cot (π * (s + n * ω + ω)) := by
      simp only [c]; push_cast; ring_nf
    rw [hc1, periodSum]
    exact HasSum.tsum_eq (by simpa [F, D, e] using h)
  have hc : HasSum (fun n => c n - c (n + 1)) (c 0 - -(π * Complex.I)) := by
    have hsum := summable_cot_step hω hs
    refine hasSum_sub_succ ?_ ?_
    · exact (hsum.sub ((summable_nat_add_iff 1).2 hsum)).congr fun n => by simp [c]
    · simpa [c] using hsum.tendsto_atTop_zero.sub_const (π * Complex.I)
  have hM : HasSum (fun n : ℕ => periodSum L (s + n * ω))
      ((∑' p, F p) + (ω⁻¹ * (c 0 - -(π * Complex.I))) • a) := by
    simp only [hcol]
    refine HasSum.add ?_ ((hc.mul_left ω⁻¹).smul_const a)
    exact ((Equiv.prodComm ℕ ℤ).hasSum_iff.2 hF.hasSum).prod_fiberwise
      fun n => (hF.prod_symm.prod_factor n).hasSum
  refine ⟨fun k => (hrow k).summable, hM.summable, ?_⟩
  have hwin := (tendsto_sum_window (hF.hasSum.prod_fiberwise fun k =>
    (hF.prod_factor k).hasSum)).add
    (((tendsto_window_inv (mem_integerComplement_of_im_pos hs)).const_mul ω⁻¹).smul_const a)
  rw [hM.tsum_eq]
  convert hwin.congr fun N => ?_ using 2
  · simp only [c, Nat.cast_zero, zero_mul, mul_zero, add_zero, sub_neg_eq_add, mul_add,
      add_smul, smul_neg, smul_smul]
    rw [mul_comm (π * Complex.I) ω⁻¹]
    abel
  · rw [mul_sum, sum_smul, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    have h := (hrow ((k : ℤ) - N)).tsum_eq
    push_cast at h
    rw [h, mul_inv]

variable {B : ℂ → R}

/-- Far out the products along the step are exponentials of the series. -/
theorem tendsto_stepProd (hBL : ∀ z : ℂ, r < ‖z‖ → B z = NormedSpace.exp (-(L z))) (hω : 0 < ω.im)
    {w : ℂ} (hr : r < w.im) (hsum : Summable fun n : ℕ => L (w + n * ω)) :
    Tendsto (fun N : ℕ => ∏ n ∈ range N, B (w + n * ω)) atTop
      (𝓝 (NormedSpace.exp (-∑' n : ℕ, L (w + n * ω)))) := by
  refine ((continuous_cexp.tendsto _).comp hsum.hasSum.neg.tendsto_sum_nat).congr fun N => ?_
  simp only [Function.comp_apply]
  rw [cexp_sum]
  refine prod_congr rfl fun n _ => (hBL _ (lt_of_lt_of_le ?_ (Complex.im_le_norm _))).symm
  simp
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- **The windows of the step solution.**  High up they tend to
`exp (-πi κ - ∑' n, periodSum L (s + n ω))`. -/
theorem IsStep.tendsto_window_stepSolution {F : Finset ℂ} (h : IsStep B L a F) (hω : 0 < ω.im) :
    ∃ T : ℝ, ∀ s : ℂ, T < s.im → Tendsto (fun N => window (stepSolution B ω) N s) atTop
      (𝓝 (NormedSpace.exp (-((π * Complex.I) • (-(ω⁻¹ • a)))) *
        NormedSpace.exp (-∑' n : ℕ, periodSum L (s + n * ω)))) := by
  obtain ⟨r, C, hr⟩ := h.atInfty
  refine ⟨max r 0, fun s hs => ?_⟩
  obtain ⟨hrs, hs0⟩ := max_lt_iff.1 hs
  obtain ⟨hsum, -, hlim⟩ := tendsto_sum_window_tsum_step hω (fun z hz => (hr z hz).2.2.2) hs0 hrs
  rw [← cexp_add, ← neg_add]
  refine ((continuous_cexp.tendsto _).comp hlim.neg).congr fun N => ?_
  simp only [Function.comp_apply, window, ← sum_neg_distrib]
  rw [cexp_sum]
  refine prod_congr rfl fun k _ =>
    (Tendsto.limUnder_eq (tendsto_stepProd (fun z hz => (hr z hz).2.2.1) hω ?_ ?_)).symm
  · simpa using hrs
  · have hk := hsum ((k : ℤ) - N)
    push_cast at hk
    exact hk

end Double

section Fourier

variable [NormedAddCommGroup R] [NormedSpace ℂ R] [CompleteSpace R] {L : ℂ → R} {ℓ : ℕ → R}
  {r C ρ : ℝ}

/-- The terms of the translates of a series in `1 / z` are summable high up. -/
theorem summable_translate_series (hℓ : ∀ k, ‖ℓ k‖ ≤ C * ρ ^ k) (hρ : 0 ≤ ρ) (h0 : ℓ 0 = 0)
    (h1 : ℓ 1 = 0) {z : ℂ} (hz : 0 < z.im) (hρz : ρ < z.im) :
    Summable fun p : ℤ × ℕ => ((z + p.1) ^ p.2)⁻¹ • ℓ p.2 := by
  set y := z.im
  refine Summable.of_norm_bounded ((summable_inv_norm_sq z).mul_of_nonneg
    ((summable_geometric_of_lt_one (div_nonneg hρ hz.le) ((div_lt_one hz).2 hρz)).mul_left
      (|C| * y ^ 2)) (fun k => by positivity) fun k => by positivity) ?_
  rintro ⟨m, k⟩
  match k with
  | 0 | 1 => simp [h0, h1]; positivity
  | k + 2 =>
    have hy : y ≤ ‖z + m‖ := by simpa [y] using Complex.im_le_norm (z + m)
    have h2 : (‖z + m‖ ^ (k + 2))⁻¹ ≤ (‖z + m‖ ^ 2)⁻¹ * (y ^ k)⁻¹ := by
      rw [pow_add, mul_inv, mul_comm]
      gcongr
    have h3 : ‖ℓ (k + 2)‖ ≤ |C| * ρ ^ (k + 2) :=
      (hℓ _).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    rw [norm_smul, norm_inv, norm_pow]
    refine (mul_le_mul h2 h3 (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [div_pow]
    field_simp
    ring

omit [CompleteSpace R] in
/-- The constant Fourier coefficient vanishes. -/
theorem periodCoeff_zero (h0 : ℓ 0 = 0) (h1 : ℓ 1 = 0) : periodCoeff ℓ 0 = 0 := by
  refine (tsum_congr fun k => ?_).trans tsum_zero
  match k with
  | 0 | 1 => simp [h0, h1]
  | k + 2 => simp [periodTerm]

/-- The size of the coefficient of a frequency in the translates of a power. -/
theorem norm_periodTerm_succ (n k : ℕ) :
    ‖periodTerm n (k + 1)‖ = (2 * π) ^ (k + 1) * (n : ℝ) ^ k / k.factorial := by
  simp [periodTerm, abs_of_pos Real.pi_pos]

/-- The majorant of the double series, a geometric series of exponentials. -/
theorem summable_pow_div_factorial_mul_geometric {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (h : Real.exp x * u < 1) :
    Summable fun p : ℕ × ℕ => (x * p.1) ^ p.2 / p.2.factorial * u ^ p.1 := by
  refine (summable_prod_of_nonneg (f := fun p : ℕ × ℕ =>
    (x * p.1) ^ p.2 / p.2.factorial * u ^ p.1) fun p => ?_).2
    ⟨fun n => (Real.summable_pow_div_factorial (x * n)).mul_right (u ^ n), ?_⟩
  · simp only [Pi.zero_apply]
    positivity
  refine (summable_geometric_of_lt_one (by positivity) h).congr fun n => ?_
  have hexp : ∑' k : ℕ, (x * n) ^ k / k.factorial = Real.exp (x * n) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  dsimp only
  rw [tsum_mul_right, hexp, mul_pow, ← Real.exp_nat_mul, mul_comm x]

omit [CompleteSpace R] in
/-- The terms of the Fourier series, sorted by frequency and by power, are absolutely summable. -/
theorem summable_norm_fourier_series (hℓ : ∀ k, ‖ℓ k‖ ≤ C * ρ ^ k) (hρ : 0 ≤ ρ) (h0 : ℓ 0 = 0)
    {q : ℂ} (hq : Real.exp (2 * π * ρ) * ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ => ‖(q ^ p.1 * periodTerm p.1 p.2) • ℓ p.2‖ := by
  have he := (summable_pow_div_factorial_mul_geometric (by positivity : 0 ≤ 2 * π * ρ)
    (norm_nonneg q) hq).mul_left (|C| * (2 * π * ρ))
  have hs1 : Summable fun p : ℕ × ℕ => ‖(q ^ p.1 * periodTerm p.1 (p.2 + 1)) • ℓ (p.2 + 1)‖ := by
    refine Summable.of_nonneg_of_le (fun p => norm_nonneg _) (fun p => ?_) he
    rw [norm_smul, norm_mul, norm_pow, norm_periodTerm_succ]
    refine (mul_le_mul_of_nonneg_left ((hℓ (p.2 + 1)).trans (mul_le_mul_of_nonneg_right
      (le_abs_self C) (pow_nonneg hρ _))) (by positivity)).trans_eq ?_
    ring
  have hs : ∀ n : ℕ, Summable fun k : ℕ => ‖(q ^ n * periodTerm n k) • ℓ k‖ := fun n =>
    (summable_nat_add_iff (f := fun k : ℕ => ‖(q ^ n * periodTerm n k) • ℓ k‖) 1).1
      (hs1.prod_factor n)
  refine (summable_prod_of_nonneg fun p => norm_nonneg _).2 ⟨hs, hs1.prod.congr fun n => ?_⟩
  rw [(hs n).tsum_eq_zero_add]
  simp [h0]

omit [CompleteSpace R] in
/-- The translates of a power of `1 / z`. -/
theorem hasSum_fourier_power {z : ℂ} (hz : 0 < z.im) (k : ℕ) (x : R) :
    HasSum (fun n : ℕ => (Complex.exp (2 * π * Complex.I * z) ^ n * periodTerm n (k + 2)) • x)
      (∑' m : ℤ, ((z + m) ^ (k + 2))⁻¹ • x) := by
  have hq := EisensteinSeries.qExpansion_identity (k := k + 1) (by omega) ⟨z, hz⟩
  have hs : Summable fun n : ℕ => (n : ℂ) ^ (k + 1) * Complex.exp (2 * π * Complex.I * z) ^ n := by
    simpa using summable_pow_mul_cexp (k + 1) 1 ⟨z, hz⟩
  have hz2 : Summable fun m : ℤ => ((z + m) ^ (k + 2))⁻¹ := by
    simpa only [Int.cast_one, one_mul, zpow_natCast] using
      EisensteinSeries.linear_right_summable z 1 (k := ((k + 2 : ℕ) : ℤ)) (by omega)
  simp only [one_div] at hq
  rw [hz2.tsum_smul_const, hq]
  refine ((hs.hasSum.mul_left _).smul_const x).congr_fun fun n => ?_
  congr 1
  simp only [periodTerm, show k + 2 - 1 = k + 1 from rfl]
  ring

/-- The translates of a series in `1 / z` sum to a Fourier series. -/
theorem hasSum_periodSum_single (hℓ : ∀ k, ‖ℓ k‖ ≤ C * ρ ^ k) (hρ : 0 ≤ ρ) (h0 : ℓ 0 = 0)
    (h1 : ℓ 1 = 0) (hL : ∀ z : ℂ, r < ‖z‖ → HasSum (fun k : ℕ => (z ^ k)⁻¹ • ℓ k) (L z)) {z : ℂ}
    (hz : 0 < z.im) (hr : r < z.im) (hρz : ρ < z.im) :
    HasSum (fun n : ℕ => Complex.exp (2 * π * Complex.I * z) ^ n • periodCoeff ℓ n)
        (periodSum L z) ∧
      Summable fun n : ℕ => ‖Complex.exp (2 * π * Complex.I * z) ^ n • periodCoeff ℓ n‖ := by
  have hexp : Real.exp (2 * π * ρ) * ‖Complex.exp (2 * π * Complex.I * z)‖ < 1 := by
    rw [norm_exp_two_pi, ← Real.exp_add, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  have hN := summable_norm_fourier_series hℓ hρ h0 hexp
  have hH := hN.of_norm
  generalize hq : Complex.exp (2 * π * Complex.I * z) = q at hexp hN hH ⊢
  have hG : Summable fun p : ℤ × ℕ => ((z + p.1) ^ p.2)⁻¹ • ℓ p.2 :=
    summable_translate_series hℓ hρ h0 h1 hz hρz
  have hrow : ∀ k : ℕ, ∑' m : ℤ, ((z + m) ^ k)⁻¹ • ℓ k =
      ∑' n : ℕ, (q ^ n * periodTerm n k) • ℓ k := fun k => by
    match k with
    | 0 | 1 => simp [h0, h1]
    | k + 2 => exact hq ▸ (hasSum_fourier_power hz k (ℓ (k + 2))).tsum_eq.symm
  have hG' : ∀ m : ℤ, HasSum (fun k : ℕ => ((z + m) ^ k)⁻¹ • ℓ k) (L (z + m)) := fun m =>
    hL _ (hr.trans_le (by simpa using Complex.im_le_norm (z + m)))
  have htot : periodSum L z = ∑' p : ℕ × ℕ, (q ^ p.1 * periodTerm p.1 p.2) • ℓ p.2 := by
    have e : periodSum L z = ∑' m : ℤ, ∑' k : ℕ, ((z + m) ^ k)⁻¹ • ℓ k :=
      tsum_congr fun m => (hG' m).tsum_eq.symm
    have hG2 : Summable fun p : ℕ × ℤ => ((z + p.2) ^ p.1)⁻¹ • ℓ p.1 := hG.prod_symm
    have hH2 : Summable fun p : ℕ × ℕ => (q ^ p.2 * periodTerm p.2 p.1) • ℓ p.1 := hH.prod_symm
    rw [e, ← hG.tsum_prod, ← (Equiv.prodComm ℕ ℤ).tsum_eq,
      ← (Equiv.prodComm ℕ ℕ).tsum_eq fun p => (q ^ p.1 * periodTerm p.1 p.2) • ℓ p.2]
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [hG2.tsum_prod, hH2.tsum_prod]
    exact tsum_congr hrow
  have hcoeff : ∀ n : ℕ,
      q ^ n • periodCoeff ℓ n = ∑' k : ℕ, (q ^ n * periodTerm n k) • ℓ k := fun n => by
    rw [periodCoeff, ← tsum_const_smul'' (q ^ n)]
    exact tsum_congr fun k => smul_smul _ _ _
  refine ⟨?_, ?_⟩
  · simp only [hcoeff, htot]
    exact hH.hasSum.prod_fiberwise fun n => (hH.prod_factor n).hasSum
  · simp only [hcoeff]
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => norm_tsum_le_tsum_norm (hN.prod_factor n)) hN.prod

/-- **The Fourier series.**  High up the sum along the step of the sums of translates of
`L z = ∑' k, z^(-k) ℓ k` is a series in `exp (2πi s)`. -/
theorem hasSum_periodSum {ω : ℂ} (hω : 0 < ω.im) (hℓ : ∀ k, ‖ℓ k‖ ≤ C * ρ ^ k) (hρ : 0 ≤ ρ)
    (h0 : ℓ 0 = 0) (h1 : ℓ 1 = 0)
    (hL : ∀ z : ℂ, r < ‖z‖ → HasSum (fun k : ℕ => (z ^ k)⁻¹ • ℓ k) (L z)) {s : ℂ}
    (hs : 0 < s.im) (hr : r < s.im) (hρs : ρ < s.im) :
    HasSum (fun n : ℕ => Complex.exp (2 * π * Complex.I * s) ^ (n + 1) •
        (1 - Complex.exp (2 * π * Complex.I * ω) ^ (n + 1))⁻¹ • periodCoeff ℓ (n + 1))
      (∑' j : ℕ, periodSum L (s + j * ω)) := by
  set q := Complex.exp (2 * π * Complex.I * s)
  set p := Complex.exp (2 * π * Complex.I * ω)
  have hp : ‖p‖ < 1 := by
    rw [norm_exp_two_pi, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  have hcols : ∀ j : ℕ, HasSum (fun n : ℕ => q ^ (n + 1) • (p ^ (n + 1)) ^ j •
      periodCoeff ℓ (n + 1)) (periodSum L (s + j * ω)) := fun j => by
    have him : s.im ≤ (s + j * ω).im := by simp; positivity
    have h := (hasSum_periodSum_single hℓ hρ h0 h1 hL (hs.trans_le him) (hr.trans_le him)
      (hρs.trans_le him)).1
    rw [← hasSum_nat_add_iff' 1] at h
    simp only [sum_range_one, periodCoeff_zero h0 h1, smul_zero, sub_zero] at h
    refine h.congr_fun fun n => ?_
    rw [smul_smul, ← pow_mul, mul_comm (n + 1) j, pow_mul, ← mul_pow]
    congr 2
    simp only [q, p, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    ring
  have hN : Summable fun n : ℕ => ‖q ^ (n + 1) • periodCoeff ℓ (n + 1)‖ :=
    (summable_nat_add_iff (f := fun n : ℕ => ‖q ^ n • periodCoeff ℓ n‖) 1).2
      (hasSum_periodSum_single hℓ hρ h0 h1 hL hs hr hρs).2
  set F : ℕ → ℕ → R := fun n j => q ^ (n + 1) • (p ^ (n + 1)) ^ j • periodCoeff ℓ (n + 1)
  have hF : Summable (Function.uncurry F) := by
    refine Summable.of_norm_bounded (hN.mul_of_nonneg (summable_geometric_of_lt_one
      (norm_nonneg p) hp) (fun _ => norm_nonneg _) fun _ => pow_nonneg (norm_nonneg p) _)
      fun x => ?_
    simp only [F, Function.uncurry_def, norm_smul, norm_pow]
    have hle : (‖p‖ ^ (x.1 + 1)) ^ x.2 ≤ ‖p‖ ^ x.2 := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (norm_nonneg p) hp.le (Nat.le_mul_of_pos_left _ (by omega))
    calc ‖q‖ ^ (x.1 + 1) * ((‖p‖ ^ (x.1 + 1)) ^ x.2 * ‖periodCoeff ℓ (x.1 + 1)‖)
        ≤ ‖q‖ ^ (x.1 + 1) * (‖p‖ ^ x.2 * ‖periodCoeff ℓ (x.1 + 1)‖) := by gcongr
      _ = _ := by ring
  rw [← tsum_congr fun j => (hcols j).tsum_eq,
    Summable.tsum_comm (f := fun n j => F n j) hF]
  refine ((hF.prod.hasSum).congr_fun fun n => ?_)
  have hn : ‖p ^ (n + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg p) hp (by omega)
  simp only [F, Function.uncurry_def]
  rw [tsum_const_smul'', Summable.tsum_smul_const (summable_geometric_of_norm_lt_one hn),
    tsum_geometric_of_norm_lt_one hn]

end Fourier

end QuantumGroup.GTL
