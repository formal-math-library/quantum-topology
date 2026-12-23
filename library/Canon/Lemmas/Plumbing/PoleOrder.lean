import Mathlib

/-!
# Pole orders at the origin along imaginary directions

A function on `ℂ^V` has pole order at least `d` along the directions with imaginary parts `±1`
if its value at `ε w` is bounded by `ε ^ d` times a power of `1 + ‖w‖`, for small `ε * ‖w‖`.
These orders add under products. They replace Laurent expansions in the study of radial limits
of plumbed `q`-series: the poles that occur lie on the coordinate hyperplanes only.

## Main statements

* `Plumbing.PoleOrderGE.mul`, `Plumbing.PoleOrderGE.finsetSum`: products and sums.
* `Plumbing.poleOrderGE_sinhPow_of_eq_zero`: integral powers of a simple zero.
* `Plumbing.PoleOrderGE.exists_bound_of_crude`: a local bound and a crude bound give a
  global one.
-/

open Filter Topology

namespace Plumbing

variable {V : Type*} [Fintype V]

/-- At `ε w` the function is at most `ε ^ d` times a power of `1 + ‖w‖`, for `ε ≤ 1` and
`ε * ‖w‖` small, where every coordinate of `w` has imaginary part `±1`. -/
def PoleOrderGE (d : ℤ) (f : (V → ℂ) → ℂ) : Prop :=
  ∃ C r : ℝ, ∃ N : ℕ, 0 ≤ C ∧ 0 < r ∧ ∀ ε : ℝ, ∀ w : V → ℂ, 0 < ε → ε ≤ 1 →
    (∀ v, |(w v).im| = 1) → ε * ‖w‖ ≤ r → ‖f ((ε : ℂ) • w)‖ ≤ C * ε ^ d * (1 + ‖w‖) ^ N

namespace PoleOrderGE

variable {d e : ℤ} {f g : (V → ℂ) → ℂ}

/-- The order may be lowered. -/
theorem mono (h : PoleOrderGE d f) (hed : e ≤ d) : PoleOrderGE e f := by
  obtain ⟨C, r, N, hC, hr, H⟩ := h
  refine ⟨C, r, N, hC, hr, fun ε w hε hε1 hw hsmall => (H ε w hε hε1 hw hsmall).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (zpow_right_anti₀ hε hε1 hed) hC) (by positivity)

/-- The zero function has every order. -/
theorem zero : PoleOrderGE d (fun _ : V → ℂ => (0 : ℂ)) := by
  refine ⟨0, 1, 0, le_rfl, one_pos, fun ε w _ _ _ _ => ?_⟩
  simp

/-- A constant has order at least zero. -/
theorem const (c : ℂ) : PoleOrderGE 0 (fun _ : V → ℂ => c) :=
  ⟨‖c‖, 1, 0, norm_nonneg c, one_pos, fun ε w _ _ _ _ => by simp⟩

/-- Orders are kept by sums. -/
theorem add (hf : PoleOrderGE d f) (hg : PoleOrderGE d g) :
    PoleOrderGE d (fun x => f x + g x) := by
  obtain ⟨C, r, N, hC, hr, H⟩ := hf
  obtain ⟨C', r', N', hC', hr', H'⟩ := hg
  refine ⟨C + C', min r r', max N N', add_nonneg hC hC', lt_min hr hr',
    fun ε w hε hε1 hw hsmall => ?_⟩
  have h1 := H ε w hε hε1 hw (hsmall.trans (min_le_left _ _))
  have h2 := H' ε w hε hε1 hw (hsmall.trans (min_le_right _ _))
  have hb : 1 ≤ 1 + ‖w‖ := le_add_of_nonneg_right (norm_nonneg w)
  have hz : 0 ≤ ε ^ d := zpow_nonneg hε.le d
  calc ‖f ((ε : ℂ) • w) + g ((ε : ℂ) • w)‖ ≤ ‖f ((ε : ℂ) • w)‖ + ‖g ((ε : ℂ) • w)‖ :=
        norm_add_le _ _
    _ ≤ C * ε ^ d * (1 + ‖w‖) ^ max N N' + C' * ε ^ d * (1 + ‖w‖) ^ max N N' :=
        add_le_add (h1.trans (by gcongr; exact le_max_left _ _))
          (h2.trans (by gcongr; exact le_max_right _ _))
    _ = (C + C') * ε ^ d * (1 + ‖w‖) ^ max N N' := by ring

/-- Orders add under products. -/
theorem mul (hf : PoleOrderGE d f) (hg : PoleOrderGE e g) :
    PoleOrderGE (d + e) (fun x => f x * g x) := by
  obtain ⟨C, r, N, hC, hr, H⟩ := hf
  obtain ⟨C', r', N', hC', hr', H'⟩ := hg
  refine ⟨C * C', min r r', N + N', mul_nonneg hC hC', lt_min hr hr',
    fun ε w hε hε1 hw hsmall => ?_⟩
  have h1 := H ε w hε hε1 hw (hsmall.trans (min_le_left _ _))
  have h2 := H' ε w hε hε1 hw (hsmall.trans (min_le_right _ _))
  rw [norm_mul]
  calc ‖f ((ε : ℂ) • w)‖ * ‖g ((ε : ℂ) • w)‖
      ≤ (C * ε ^ d * (1 + ‖w‖) ^ N) * (C' * ε ^ e * (1 + ‖w‖) ^ N') :=
        mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    _ = C * C' * ε ^ (d + e) * (1 + ‖w‖) ^ (N + N') := by
        rw [zpow_add₀ hε.ne', pow_add]; ring

/-- A constant factor keeps the order. -/
theorem const_mul (c : ℂ) (hf : PoleOrderGE d f) : PoleOrderGE d (fun x => c * f x) := by
  simpa using (const c).mul hf

/-- Orders are kept by finite sums. -/
theorem finsetSum {ι : Type*} (s : Finset ι) {F : ι → (V → ℂ) → ℂ}
    (h : ∀ i ∈ s, PoleOrderGE d (F i)) : PoleOrderGE d (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero : PoleOrderGE (V := V) d fun _ => 0)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A local bound of order one and a crude bound give a bound by `ε` for all `w`. -/
theorem exists_bound_of_crude (h : PoleOrderGE 1 f) {K : ℝ} {M : ℕ}
    (hK : ∀ ε : ℝ, ∀ w : V → ℂ, 0 < ε → ε ≤ 1 → (∀ v, |(w v).im| = 1) →
      ‖f ((ε : ℂ) • w)‖ ≤ K * (1 / ε) ^ M) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ ε : ℝ, ∀ w : V → ℂ, 0 < ε → ε ≤ 1 → (∀ v, |(w v).im| = 1) →
      ‖f ((ε : ℂ) • w)‖ ≤ C * ε * (1 + ‖w‖) ^ N := by
  obtain ⟨C, r, N, hC, hr, H⟩ := h
  refine ⟨C + |K| * (1 / r) ^ (M + 1), N + (M + 1), fun ε w hε hε1 hw => ?_⟩
  have hb : 1 ≤ 1 + ‖w‖ := le_add_of_nonneg_right (norm_nonneg w)
  have hKr : 0 ≤ |K| * (1 / r) ^ (M + 1) := by positivity
  by_cases hs : ε * ‖w‖ ≤ r
  · refine (H ε w hε hε1 hw hs).trans ?_
    rw [zpow_one]
    gcongr
    · linarith
    · omega
  · have hlt : 1 / ε ≤ ‖w‖ / r := by
      rw [div_le_div_iff₀ hε hr, one_mul, mul_comm]; exact (lt_of_not_ge hs).le
    have h2 : (1 / ε) ^ M ≤ ε * (1 / r) ^ (M + 1) * (1 + ‖w‖) ^ (M + 1) := by
      have h3 : (1 / ε) ^ (M + 1) ≤ (1 / r * (1 + ‖w‖)) ^ (M + 1) := by
        gcongr
        refine hlt.trans ?_
        rw [div_eq_mul_inv, one_div, mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hr.le)
      calc (1 / ε) ^ M = ε * (1 / ε) ^ (M + 1) := by
            rw [pow_succ]; field_simp
        _ ≤ ε * (1 / r * (1 + ‖w‖)) ^ (M + 1) := mul_le_mul_of_nonneg_left h3 hε.le
        _ = ε * (1 / r) ^ (M + 1) * (1 + ‖w‖) ^ (M + 1) := by rw [mul_pow]; ring
    calc ‖f ((ε : ℂ) • w)‖ ≤ K * (1 / ε) ^ M := hK ε w hε hε1 hw
      _ ≤ |K| * (ε * (1 / r) ^ (M + 1) * (1 + ‖w‖) ^ (M + 1)) :=
          mul_le_mul (le_abs_self K) h2 (by positivity) (abs_nonneg K)
      _ = |K| * (1 / r) ^ (M + 1) * ε * (1 + ‖w‖) ^ (M + 1) := by ring
      _ ≤ (C + |K| * (1 / r) ^ (M + 1)) * ε * (1 + ‖w‖) ^ (N + (M + 1)) := by
          refine mul_le_mul ?_ (pow_le_pow_right₀ hb (Nat.le_add_left _ _)) (by positivity)
            (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith) hε.le

/-- A function differentiable at the origin, less its value there, has order at least one. -/
theorem of_differentiableAt (hf : DifferentiableAt ℂ f 0) :
    PoleOrderGE 1 (fun x => f x - f 0) := by
  obtain ⟨C, hC0, hC⟩ := hf.hasFDerivAt.isBigO_sub.exists_pos
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff.1 hC.bound
  refine ⟨C, r / 2, 1, hC0.le, half_pos hr, fun ε w hε _ _ hsmall => ?_⟩
  have hn : ‖(ε : ℂ) • w‖ = ε * ‖w‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le]
  have := H (y := (ε : ℂ) • w) (by rw [dist_zero_right, hn]; linarith)
  rw [sub_zero, hn] at this
  refine this.trans ?_
  rw [zpow_one, pow_one, mul_assoc]
  gcongr
  linarith [norm_nonneg w]

end PoleOrderGE

/-- The function `z - z⁻¹` at `z = exp (2πi (a + x))`. -/
noncomputable def sinhTwoPi (a x : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a + x)) -
    Complex.exp (-(2 * Real.pi * Complex.I * (a + x)))

/-- `z - z⁻¹` has nonzero derivative in `x` at its zeros. -/
theorem hasDerivAt_sinhTwoPi_zero {a : ℂ} (ha : sinhTwoPi a 0 = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ HasDerivAt (sinhTwoPi a) c 0 := by
  set u := 2 * (Real.pi : ℂ) * Complex.I
  have hu : u ≠ 0 := by simp [u, Real.pi_ne_zero]
  have h1 : HasDerivAt (fun x : ℂ => u * (a + x)) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_add a).const_mul u
  have h2 := h1.cexp.sub (h1.neg.cexp)
  have he : Complex.exp (-(u * a)) = Complex.exp (u * a) := by
    have : sinhTwoPi a 0 = Complex.exp (u * a) - Complex.exp (-(u * a)) := by
      simp [sinhTwoPi, u]
    rw [this] at ha; exact (sub_eq_zero.1 ha).symm
  refine ⟨2 * u * Complex.exp (u * a), by simp [hu], h2.congr_deriv ?_⟩
  simp only [Pi.neg_apply, add_zero, he]
  ring

/-- `z - z⁻¹` is differentiable in `x`. -/
theorem differentiable_sinhTwoPi (a : ℂ) : Differentiable ℂ (sinhTwoPi a) := by
  unfold sinhTwoPi; fun_prop

/-- An integral power of `z - z⁻¹` in one coordinate, off its zeros, less its value at the
origin, has order at least one. -/
theorem poleOrderGE_sinhPow_of_ne_zero {a : ℂ} (ha : sinhTwoPi a 0 ≠ 0) (v : V) (p : ℤ) :
    PoleOrderGE 1 (fun x => sinhTwoPi a (x v) ^ p - sinhTwoPi a 0 ^ p) := by
  have h : DifferentiableAt ℂ (fun x : V → ℂ => sinhTwoPi a (x v) ^ p) 0 :=
    DifferentiableAt.zpow
      ((differentiable_sinhTwoPi a).differentiableAt.comp _ (differentiableAt_pi.1
        differentiableAt_id v)) (Or.inl (by simpa using ha))
  simpa using PoleOrderGE.of_differentiableAt h

/-- An integral power of `z - z⁻¹` in one coordinate, at a zero, has order at least the
exponent. -/
theorem poleOrderGE_sinhPow_of_eq_zero {a : ℂ} (ha : sinhTwoPi a 0 = 0) (v : V) (p : ℤ) :
    PoleOrderGE p (fun x => sinhTwoPi a (x v) ^ p) := by
  obtain ⟨c, hc, hd⟩ := hasDerivAt_sinhTwoPi_zero ha
  have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
  have ho := (hasDerivAt_iff_isLittleO.1 hd).bound (half_pos hc')
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff.1 ho
  have key : ∀ z : ℂ, ‖z‖ < r →
      ‖c‖ / 2 * ‖z‖ ≤ ‖sinhTwoPi a z‖ ∧ ‖sinhTwoPi a z‖ ≤ 2 * ‖c‖ * ‖z‖ := by
    intro z hz
    have h := H (y := z) (by simpa using hz)
    simp only [sub_zero, ha, smul_eq_mul] at h
    have hn : ‖z * c‖ = ‖c‖ * ‖z‖ := by rw [norm_mul, mul_comm]
    have h1 := norm_sub_norm_le (sinhTwoPi a z) (z * c)
    have h2 := norm_sub_norm_le (z * c) (sinhTwoPi a z)
    rw [norm_sub_rev] at h2
    have h3 := norm_nonneg z
    constructor <;> nlinarith
  have hsmul : ∀ (ε : ℝ) (w : V → ℂ), 0 < ε → ‖((ε : ℂ) • w) v‖ = ε * ‖w v‖ := by
    intro ε w hε
    rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le]
  refine ⟨(2 * ‖c‖) ^ p.natAbs + (2 / ‖c‖) ^ p.natAbs, r / 2, p.natAbs, by positivity,
    half_pos hr, fun ε w hε _ hw hsmall => ?_⟩
  have hwv : ‖w v‖ ≤ ‖w‖ := norm_le_pi_norm w v
  have hw1 : 1 ≤ ‖w v‖ := (hw v).symm.le.trans (Complex.abs_im_le_norm _)
  obtain ⟨hlo, hhi⟩ := key (((ε : ℂ) • w) v)
    (by rw [hsmul ε w hε]
        exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left hwv hε.le).trans hsmall) (by linarith))
  rw [hsmul ε w hε] at hlo hhi
  rw [norm_zpow]
  have hb : 1 ≤ 1 + ‖w‖ := le_add_of_nonneg_right (norm_nonneg w)
  have hsplit : ∀ n : ℕ, ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → ∀ z : ℝ, 0 ≤ z →
      A * z * (1 + ‖w‖) ^ n ≤ (A + B) * z * (1 + ‖w‖) ^ n := fun n A B _ hB z hz => by
    gcongr; linarith
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg p
  · simp only [zpow_natCast, Int.natAbs_natCast]
    calc ‖sinhTwoPi a (((ε : ℂ) • w) v)‖ ^ n
        ≤ (2 * ‖c‖ * ε * (1 + ‖w‖)) ^ n := by
          refine pow_le_pow_left₀ (norm_nonneg _) (hhi.trans ?_) n
          rw [← mul_assoc]; gcongr; linarith
      _ = (2 * ‖c‖) ^ n * ε ^ n * (1 + ‖w‖) ^ n := by simp only [mul_pow]
      _ ≤ _ := hsplit n _ _ (by positivity) (by positivity) _ (by positivity)
  · simp only [zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    have hpos : 0 < ‖c‖ / 2 * ε := by positivity
    calc (‖sinhTwoPi a (((ε : ℂ) • w) v)‖ ^ n)⁻¹
        ≤ ((‖c‖ / 2 * ε) ^ n)⁻¹ := by
          refine inv_anti₀ (by positivity) (pow_le_pow_left₀ hpos.le (le_trans ?_ hlo) n)
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hε.le hw1) (by positivity)
      _ = (2 / ‖c‖) ^ n * (ε ^ n)⁻¹ * 1 := by
          rw [mul_one, mul_pow, mul_inv, ← inv_pow, inv_div]
      _ ≤ (2 / ‖c‖) ^ n * (ε ^ n)⁻¹ * (1 + ‖w‖) ^ n := by
          gcongr; exact one_le_pow₀ hb
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_left (by positivity)

end Plumbing
