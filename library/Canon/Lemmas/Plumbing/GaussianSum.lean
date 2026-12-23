import Canon.Lemmas.Plumbing.Expansion
import Canon.Lemmas.Plumbing.GaussianIntegral
import Canon.Lemmas.Plumbing.PoleOrder

/-!
# Radial limits of weighted Gaussian sums

Attach to every vertex `v` the half-sum of the two expansions of `(z - z⁻¹) ^ (p v)`.  The lattice
sum of the products of these coefficients, weighted by a finite Fourier sum and by a Gaussian of
width `1/ε`, tends, as `ε` tends to `0` from the right, to the value at the origin of the weighted
sum of the rational functions, if that sum has one.  The Gaussian is written as an integral over
`ℝ^V ± i`, where every expansion converges to its rational function.

## Main statements

* `Plumbing.tendsto_gaussianSum`: the radial limit.
-/

open MeasureTheory Filter Topology
open scoped Matrix

namespace Plumbing

variable {V : Type*} [Fintype V] {N : ℕ} [NeZero N]

/-- The rational number `a / N` of a residue, as a complex number. -/
noncomputable def residueFrac (a : ZMod N) : ℂ := (a.val : ℂ) / N

/-- The character at a residue is the exponential of its fraction. -/
theorem stdAddChar_eq_exp (a : ZMod N) :
    ZMod.stdAddChar a = Complex.exp (2 * Real.pi * Complex.I * residueFrac a) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, residueFrac, mul_div_assoc]

omit [NeZero N] in
/-- The fraction of a residue is real. -/
theorem residueFrac_im (a : ZMod N) : (residueFrac a).im = 0 := by
  rw [residueFrac, show ((a.val : ℂ) / N) = (((a.val : ℝ) / N : ℝ) : ℂ) by push_cast; rfl]
  exact Complex.ofReal_im _

/-- `z - z⁻¹` at the fraction of a residue. -/
theorem sinhTwoPi_residueFrac (a : ZMod N) :
    sinhTwoPi (residueFrac a) 0 = ZMod.stdAddChar a - ZMod.stdAddChar (-a) := by
  rw [sinhTwoPi, add_zero, AddChar.map_neg_eq_inv, stdAddChar_eq_exp, Complex.exp_neg]

/-- `z - z⁻¹` vanishes at a residue exactly when negation fixes it. -/
theorem sinhTwoPi_residueFrac_eq_zero (a : ZMod N) :
    sinhTwoPi (residueFrac a) 0 = 0 ↔ -a = a := by
  rw [sinhTwoPi_residueFrac, sub_eq_zero]
  exact ⟨fun h => (ZMod.injective_stdAddChar h).symm, fun h => by rw [h]⟩

/-- A crude bound for an integral power of `z - z⁻¹` at distance `ε` from the real line. -/
theorem norm_sinhTwoPi_zpow_le {a z : ℂ} (ha : a.im = 0) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hz : |z.im| = ε) (p : ℤ) :
    ‖sinhTwoPi a z ^ p‖ ≤ (2 * Real.exp (2 * Real.pi)) ^ p.natAbs * (1 / ε) ^ p.natAbs := by
  set t := 2 * Real.pi * z.im with ht
  have hn : ∀ s : ℂ, ‖Complex.exp (2 * Real.pi * Complex.I * s)‖ =
      Real.exp (-(2 * Real.pi * s.im)) := fun s => by
    rw [Complex.norm_exp]; simp
  have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * (a + z))‖ = Real.exp (-t) := by
    rw [hn, Complex.add_im, ha, zero_add]
  have h2 : ‖Complex.exp (-(2 * Real.pi * Complex.I * (a + z)))‖ = Real.exp t := by
    rw [Complex.exp_neg, norm_inv, h1, Real.exp_neg, inv_inv]
  have habs : |t| = 2 * Real.pi * ε := by
    rw [ht, abs_mul, abs_of_pos Real.two_pi_pos, hz]
  have hup : ‖sinhTwoPi a z‖ ≤ 2 * Real.exp (2 * Real.pi) := by
    refine (norm_sub_le _ _).trans ?_
    rw [h1, h2]
    have : |t| ≤ 2 * Real.pi := by rw [habs]; nlinarith [Real.pi_pos]
    linarith [Real.exp_le_exp.2 ((le_abs_self t).trans this),
      Real.exp_le_exp.2 ((neg_le_abs t).trans this)]
  have hlo : ε ≤ ‖sinhTwoPi a z‖ := by
    refine le_trans ?_ (abs_norm_sub_norm_le _ _)
    rw [h1, h2]
    have h : |t| ≤ |Real.sinh t| := by
      rw [Real.abs_sinh]; exact Real.self_le_sinh_iff.2 (abs_nonneg t)
    have h' : Real.exp (-t) - Real.exp t = -(2 * Real.sinh t) := by rw [Real.sinh_eq]; ring
    rw [h', abs_neg, abs_mul, abs_two]
    nlinarith [Real.pi_gt_three, habs]
  have hC : 1 ≤ 2 * Real.exp (2 * Real.pi) := by linarith [Real.add_one_le_exp (2 * Real.pi),
    Real.pi_pos]
  have hε' : 1 ≤ 1 / ε := by rwa [le_div_iff₀ hε, one_mul]
  rw [norm_zpow]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg p
  · simp only [zpow_natCast, Int.natAbs_natCast]
    exact (pow_le_pow_left₀ (norm_nonneg _) hup n).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hε'))
  · simp only [zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hC))
    rw [one_div, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hε.le hlo n)
/-- The half-sum of the expansion coefficients at the vertices, multiplied over the vertices. -/
noncomputable def halfCoeffProd (p n : V → ℤ) : ℂ :=
  ∏ v, ((expansionCoeff (p v) true (n v) : ℂ) + (expansionCoeff (p v) false (n v) : ℂ)) / 2

variable [DecidableEq V]

/-- The finite Fourier sum with the weights `W`. -/
noncomputable def fourierSum (W : (V → ZMod N) → ℂ) (n : V → ℤ) : ℂ :=
  ∑ μ : V → ZMod N, W μ *
    Complex.exp (2 * Real.pi * Complex.I * ∑ v, residueFrac (μ v) * (n v : ℂ))

/-- The sum of the rational functions with the weights `W` at the point `x`. -/
noncomputable def rationalSum (W : (V → ZMod N) → ℂ) (p : V → ℤ) (x : V → ℂ) : ℂ :=
  ∑ μ : V → ZMod N, W μ * ∏ v, sinhTwoPi (residueFrac (μ v)) (x v) ^ p v

/-- If the weighted sum of the rational functions has a value at the origin, then off the real
hyperplanes it differs from that value by at most a multiple of the distance. -/
theorem exists_norm_rationalSum_sub_le {W : (V → ZMod N) → ℂ} {p : V → ℤ} {B₀ : ℂ}
    (h : PoleOrderGE 1 fun x => rationalSum W p x - B₀) :
    ∃ C : ℝ, ∃ M : ℕ, ∀ ε : ℝ, ∀ w : V → ℂ, 0 < ε → ε ≤ 1 → (∀ v, |(w v).im| = 1) →
      ‖rationalSum W p ((ε : ℂ) • w) - B₀‖ ≤ C * ε * (1 + ‖w‖) ^ M := by
  set P := ∑ v, (p v).natAbs with hP
  set D := (2 * Real.exp (2 * Real.pi)) ^ P with hD
  refine h.exists_bound_of_crude (M := P) (K := (∑ μ, ‖W μ‖) * D + ‖B₀‖) fun ε w hε hε1 hw => ?_
  have hε' : 1 ≤ 1 / ε := by rwa [le_div_iff₀ hε, one_mul]
  rw [add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_
    (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hε')))
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  rw [norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [norm_prod, hD, hP, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun v _ => norm_nonneg _) fun v _ =>
    norm_sinhTwoPi_zpow_le (residueFrac_im _) hε hε1 ?_ _
  simp [abs_mul, abs_of_pos hε, hw v]

/-- **The radial limit of a weighted Gaussian sum.** -/
theorem tendsto_gaussianSum {A : Matrix V V ℝ} (hA : A.PosDef)
    {W : (V → ZMod N) → ℂ} {p : V → ℤ} {B₀ : ℂ}
    (h : PoleOrderGE 1 fun x => rationalSum W p x - B₀) :
    Tendsto (fun ε : ℝ => ∑' n : V → ℤ, fourierSum W n * halfCoeffProd p n *
        Complex.exp (-((ε ^ 2 * (Real.pi ^ 2 * ((fun v => (n v : ℝ)) ⬝ᵥ A⁻¹ *ᵥ
          fun v => (n v : ℝ))) : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 B₀) := by
  set K₀ := ∫ u : V → ℝ, Complex.exp (-((u ⬝ᵥ A *ᵥ u : ℝ) : ℂ))
  have hK₀ : K₀ ≠ 0 := integral_exp_neg_quadratic_ne_zero hA
  set Φ := rationalSum W p with hΦ
  set S : (V → Bool) → V → ℝ := fun b v => if b v then 1 else -1
  set c : (V → Bool) → (V → ℤ) → ℂ :=
    fun b n => ∏ v, (expansionCoeff (p v) (b v) (n v) : ℂ)
  have hSabs : ∀ b v, |S b v| = 1 := fun b v => by
    by_cases h : b v = true <;> simp [S, h]
  have him : ∀ b u v, (shiftPoint (S b) u v).im = S b v := fun b u v => by simp [shiftPoint]
  have hint : ∀ (b : V → Bool) (M : ℕ), Integrable fun u : V → ℝ =>
      (1 + ‖shiftPoint (S b) u‖) ^ M * ‖gauss A (shiftPoint (S b) u)‖ :=
    fun b M => integrable_pow_mul_gauss hA _ M
  have hgauss_cont : ∀ b, Continuous fun u : V → ℝ => gauss A (shiftPoint (S b) u) :=
    fun b => by unfold gauss shiftPoint; simp only [dotProduct, Matrix.mulVec]; fun_prop
  -- the product of the geometric series
  have hser : ∀ (b : V → Bool) (μ : V → ZMod N) (ε : ℝ), 0 < ε → ∀ u : V → ℝ,
      HasSum (fun n : V → ℤ => c b n * Complex.exp (2 * Real.pi * Complex.I *
          ∑ v, (residueFrac (μ v) + (ε : ℂ) * shiftPoint (S b) u v) * (n v : ℂ)))
        (∏ v, sinhTwoPi (residueFrac (μ v)) ((ε : ℂ) * shiftPoint (S b) u v) ^
          (p v)) ∧
      Summable fun n : V → ℤ => ‖c b n‖ * Real.exp (-(2 * Real.pi * ε * ∑ v, S b v * n v)) := by
    intro b μ ε hε u
    set z : V → ℂ := fun v =>
      Complex.exp (2 * Real.pi * Complex.I * (residueFrac (μ v) + ε * shiftPoint (S b) u v))
    have hz : ∀ v, ‖z v‖ = Real.exp (-(2 * Real.pi * ε * S b v)) := fun v => by
      rw [Complex.norm_exp]; simp [residueFrac_im, shiftPoint]; ring
    have hdom : ∀ v, if b v then ‖z v‖ < 1 else 1 < ‖z v‖ := fun v => by
      rw [hz]
      by_cases h : b v = true
      · simp only [S, h, if_true, mul_one, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
      · simp only [S, h, if_false, Bool.false_eq_true, Real.one_lt_exp_iff]; nlinarith [Real.pi_pos]
    have hv := fun v => hasSum_expansionCoeff (p v) (b v)
      (Complex.exp_ne_zero _) (hdom v)
    obtain ⟨h1, h2⟩ := hasSum_pi_prod _ _ (fun v => (hv v).1) (fun v => (hv v).2)
    refine ⟨?_, ?_⟩
    · have he : ∀ v, z v - (z v)⁻¹ =
          sinhTwoPi (residueFrac (μ v)) ((ε : ℂ) * shiftPoint (S b) u v) := fun v => by
        rw [sinhTwoPi, Complex.exp_neg]
      convert h1 using 1
      · funext n
        rw [Finset.prod_mul_distrib, Finset.mul_sum, Complex.exp_sum]
        congr 1
        refine Finset.prod_congr rfl fun v _ => ?_
        rw [← Complex.exp_int_mul]; ring_nf
      · simp only [← he, z]
    · refine h2.congr fun n => ?_
      rw [norm_prod, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum, norm_prod,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [norm_mul, norm_zpow, hz, ← Real.rpow_intCast, ← Real.exp_mul]
      congr 2; ring
  -- the integral form of one pair of domains
  set T : (V → Bool) → ℝ → ℂ := fun b ε => ∫ u : V → ℝ,
    Φ ((ε : ℂ) • shiftPoint (S b) u) * gauss A (shiftPoint (S b) u) with hT
  have hmain : ∀ (b : V → Bool) (ε : ℝ), 0 < ε →
      HasSum (fun n : V → ℤ => c b n * fourierSum W n * (K₀ *
        Complex.exp (-((ε ^ 2 * (Real.pi ^ 2 * ((fun v => (n v : ℝ)) ⬝ᵥ A⁻¹ *ᵥ
          fun v => (n v : ℝ))) : ℝ) : ℂ)))) (T b ε) := by
    intro b ε hε
    set F : (V → ℤ) → (V → ℝ) → ℂ := fun n u => c b n * fourierSum W n *
      (gauss A (shiftPoint (S b) u) * Complex.exp (2 * Real.pi * Complex.I *
        ∑ v, ((ε * n v : ℝ) : ℂ) * shiftPoint (S b) u v))
    have hnorm : ∀ n u, ‖F n u‖ = ‖c b n‖ * Real.exp (-(2 * Real.pi * ε * ∑ v, S b v * n v)) *
        ‖fourierSum W n‖ * ‖gauss A (shiftPoint (S b) u)‖ := by
      intro n u
      simp only [F, norm_mul, Complex.norm_exp]
      have : (2 * (Real.pi : ℂ) * Complex.I * ∑ v, ((ε * n v : ℝ) : ℂ) *
          shiftPoint (S b) u v).re = -(2 * Real.pi * ε * ∑ v, S b v * n v) := by
        simp only [Finset.mul_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp [shiftPoint]; ring
      rw [this]; ring
    have hfourier : ∀ n, ‖fourierSum W n‖ ≤
        ∑ μ : V → ZMod N, ‖W μ‖ := fun n => by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
      rw [norm_mul _ (Complex.exp _), Complex.norm_exp]
      simp [residueFrac_im]
    have hFi : ∀ n, Integrable (F n) := fun n => by
      refine Integrable.mono' (g := fun u => ‖c b n‖ *
        Real.exp (-(2 * Real.pi * ε * ∑ v, S b v * n v)) * ‖fourierSum W n‖ *
          ((1 + ‖shiftPoint (S b) u‖) ^ 0 * ‖gauss A (shiftPoint (S b) u)‖))
        ((hint b 0).const_mul _)
        (by refine Continuous.aestronglyMeasurable ?_
            simp only [F, shiftPoint, gauss, dotProduct, Matrix.mulVec]; fun_prop)
        (Filter.Eventually.of_forall fun u => ?_)
      simp [hnorm]
    have hsummable : Summable fun n => ∫ u, ‖F n u‖ := by
      simp only [hnorm, integral_const_mul]
      refine Summable.mul_right _ (Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
        ((hser b 0 ε hε 0).2.mul_right (∑ μ : V → ZMod N,
          ‖W μ‖)))
      exact mul_le_mul_of_nonneg_left (hfourier n) (by positivity)
    have h := hasSum_integral_of_summable_integral_norm hFi hsummable
    have hval : ∀ n, ∫ u, F n u = c b n * fourierSum W n * (K₀ *
        Complex.exp (-((ε ^ 2 * (Real.pi ^ 2 * ((fun v => (n v : ℝ)) ⬝ᵥ A⁻¹ *ᵥ
          fun v => (n v : ℝ))) : ℝ) : ℂ))) := fun n => by
      simp only [F, integral_const_mul, integral_gauss_mul_exp hA]
      congr 3
      rw [show (fun v => ε * (n v : ℝ)) = ε • fun v => (n v : ℝ) from rfl, Matrix.mulVec_smul,
        dotProduct_smul, smul_dotProduct]
      simp only [smul_eq_mul]; push_cast; ring
    have hpoint : ∀ u, ∑' n, F n u =
        Φ ((ε : ℂ) • shiftPoint (S b) u) * gauss A (shiftPoint (S b) u) := by
      intro u
      refine HasSum.tsum_eq ?_
      simp only [hΦ, rationalSum, Finset.sum_mul, Pi.smul_apply, smul_eq_mul]
      have hs := hasSum_sum fun μ (_ : μ ∈ (Finset.univ : Finset (V → ZMod N))) =>
        ((hser b μ ε hε u).1.mul_left (W μ)).mul_right
          (gauss A (shiftPoint (S b) u))
      refine hs.congr_fun fun n => ?_
      simp only [F, fourierSum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ => ?_
      have : Complex.exp (∑ v, 2 * (Real.pi : ℂ) * Complex.I *
          ((residueFrac (μ v) + ε * shiftPoint (S b) u v) * (n v : ℂ))) =
          Complex.exp (∑ v, 2 * (Real.pi : ℂ) * Complex.I * (residueFrac (μ v) * (n v : ℂ))) *
          Complex.exp (∑ v, 2 * (Real.pi : ℂ) * Complex.I *
            (((ε * n v : ℝ) : ℂ) * shiftPoint (S b) u v)) := by
        rw [← Complex.exp_add, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun v _ => ?_
        push_cast; ring
      rw [this]; ring
    simp only [hT, ← hpoint]
    exact h.congr_fun fun n => (hval n).symm
  -- one pair of domains has the limit `B₀ K₀`
  have hlim : ∀ b, Tendsto (T b) (𝓝[>] 0) (𝓝 (B₀ * K₀)) := by
    intro b
    obtain ⟨C, M, hC⟩ := exists_norm_rationalSum_sub_le h
    have hw : ∀ u : V → ℝ, ∀ v, |(shiftPoint (S b) u v).im| = 1 := fun u v => by
      rw [him, hSabs]
    have hG0 : ∫ u : V → ℝ, gauss A (shiftPoint (S b) u) = K₀ := by
      simpa [K₀] using integral_gauss_mul_exp hA (S b) 0
    set J := ∫ u : V → ℝ, (1 + ‖shiftPoint (S b) u‖) ^ M * ‖gauss A (shiftPoint (S b) u)‖
    refine tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero' (g := fun ε => C * ε * J) (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        ?_ ?_)
    · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
      have hle : ∀ u, ‖(Φ ((ε : ℂ) • shiftPoint (S b) u) - B₀) * gauss A (shiftPoint (S b) u)‖ ≤
          C * ε * ((1 + ‖shiftPoint (S b) u‖) ^ M * ‖gauss A (shiftPoint (S b) u)‖) := fun u => by
        rw [norm_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hC ε _ hε.1 hε.2 (hw u)) (norm_nonneg _)
      have hmeas : AEStronglyMeasurable (fun u : V → ℝ =>
          (Φ ((ε : ℂ) • shiftPoint (S b) u) - B₀) * gauss A (shiftPoint (S b) u)) := by
        refine ((Measurable.sub ?_ measurable_const).mul (hgauss_cont b).measurable)
          |>.aestronglyMeasurable
        simp only [hΦ, rationalSum, sinhTwoPi, shiftPoint, Pi.smul_apply, smul_eq_mul]
        fun_prop
      have hi := Integrable.mono' ((hint b M).const_mul (C * ε)) hmeas
        (Filter.Eventually.of_forall hle)
      have hg : Integrable fun u : V → ℝ => gauss A (shiftPoint (S b) u) :=
        Integrable.mono' (hint b 0) (hgauss_cont b).aestronglyMeasurable
          (Filter.Eventually.of_forall fun u => by simp)
      have hsplit : T b ε = (∫ u : V → ℝ, (Φ ((ε : ℂ) • shiftPoint (S b) u) - B₀) *
          gauss A (shiftPoint (S b) u)) + B₀ * K₀ := by
        rw [← hG0, ← integral_const_mul B₀, ← integral_add hi (hg.const_mul B₀)]
        simp only [hT, sub_mul, sub_add_cancel]
      rw [hsplit, add_sub_cancel_right, ← integral_const_mul]
      exact norm_integral_le_of_norm_le ((hint b M).const_mul _) (Filter.Eventually.of_forall hle)
    · refine (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  -- the half-sums are the mean over the domains
  have hhalf : ∀ n, halfCoeffProd p n = (1 / 2) ^ Fintype.card V * ∑ b : V → Bool, c b n := by
    intro n
    simp only [halfCoeffProd, c]
    rw [← Fintype.prod_sum (fun v b => (expansionCoeff (p v) b (n v) : ℂ))]
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => by rw [Fintype.sum_bool]; ring
  have hfin : Tendsto (fun ε => K₀⁻¹ * ((1 / 2) ^ Fintype.card V * ∑ b, T b ε)) (𝓝[>] 0)
      (𝓝 B₀) := by
    convert ((tendsto_finsetSum (Finset.univ : Finset (V → Bool)) fun b _ => hlim b).const_mul
      ((1 / 2 : ℂ) ^ Fintype.card V)).const_mul K₀⁻¹ using 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    rw [← mul_assoc ((1 / 2 : ℂ) ^ _), ← mul_pow]
    norm_num
    field_simp
  refine hfin.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  symm
  refine HasSum.tsum_eq (((hasSum_sum fun b (_ : b ∈ (Finset.univ : Finset (V → Bool))) =>
    hmain b ε hε).mul_left ((1 / 2 : ℂ) ^ Fintype.card V)).mul_left K₀⁻¹ |>.congr_fun fun n => ?_)
  rw [hhalf]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  field_simp

end Plumbing
