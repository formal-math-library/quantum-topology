/-
Barriers behind an edge, for functions on a strip.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.ArtificialWall
import Canon.Lemmas.SeibergWitten.DiscSurface.BarrierCutoff
import Canon.Lemmas.SeibergWitten.DiscSurface.WallEstimates

/-!
# Barriers on a strip

Behind a barrier in a wall functions are small. So far they had compact support. Here they live on a
strip that ends behind the barrier, and they are real on its edge. They are continued behind the
edge by functions that solve the equation of a very high wall nearly.

## Main result

* `SeibergWitten.DiscSurface.exists_setIntegral_le_of_barrier`
-/

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.DiscSurface

/-- The primitive of the smooth step. -/
private theorem exists_primitive : ∃ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ ∧
    (∀ t, HasDerivAt Φ (Real.smoothTransition t) t) ∧ (∀ t ≤ 0, Φ t = 0) ∧
      ∀ t, t - 1 ≤ Φ t ∧ 0 ≤ Φ t := by
  have h1 := Real.smoothTransition.continuous
  have h2 (t : ℝ) : HasDerivAt (fun t => ∫ s in 0..t, Real.smoothTransition s)
      (Real.smoothTransition t) t :=
    intervalIntegral.integral_hasDerivAt_right (h1.intervalIntegrable _ _)
      (h1.stronglyMeasurableAtFilter _ _) h1.continuousAt
  have h0 (t : ℝ) (ht : t ≤ 0) : ∫ s in 0..t, Real.smoothTransition s = 0 := by
    rw [intervalIntegral.integral_symm, neg_eq_zero]
    refine intervalIntegral.integral_zero_ae (.of_forall fun s hs => ?_)
    rw [uIoc_of_le ht] at hs
    exact Real.smoothTransition.zero_of_nonpos hs.2
  have h3 (t : ℝ) : 0 ≤ ∫ s in 0..t, Real.smoothTransition s := by
    rcases le_total t 0 with h | h
    · exact (h0 t h).ge
    · exact intervalIntegral.integral_nonneg h fun s _ => Real.smoothTransition.nonneg s
  refine ⟨_, contDiff_infty_iff_deriv.2 ⟨fun t => (h2 t).differentiableAt, ?_⟩, h2, h0,
    fun t => ⟨?_, h3 t⟩⟩
  · rw [funext fun t => (h2 t).deriv]
    exact Real.smoothTransition.contDiff
  · rcases le_total t 1 with h | h
    · linarith [h3 t]
    · have h4 : ∫ s in 1..t, Real.smoothTransition s = t - 1 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun s hs => ?_]
        · simp
        · rw [uIcc_of_le h] at hs
          exact Real.smoothTransition.one_of_one_le hs.1
      rw [← intervalIntegral.integral_add_adjacent_intervals (h1.intervalIntegrable 0 1)
        (h1.intervalIntegrable 1 t), h4]
      linarith [h3 1]

/-- A function that is real on a line is continued behind it by a small function that solves the
equation of a high wall nearly. -/
private theorem exists_high_wall {α : ℝ} {u v : ℂ → ℂ} (hu : ContDiff ℝ 1 u)
    (huc : HasCompactSupport u) (hα : ∀ t, (u ⟨α, t⟩).im = 0) (hv : Continuous v)
    (hvc : HasCompactSupport v) {ε : ℝ} (hε : 0 < ε) :
    ∃ M e : ℝ → ℝ, ContDiff ℝ ∞ M ∧ ContDiff ℝ ∞ e ∧ (∀ x, 0 ≤ M x) ∧
      (∀ x, HasDerivAt e (M x * e x) x) ∧ (∀ x, α ≤ x → M x = 0 ∧ e x = 1) ∧
        ∫ z in {z : ℂ | z.re < α}, ‖(e z.re : ℂ) * (v z + 2 * M z.re * (u z).im)‖ ^ 2 ≤ ε := by
  obtain ⟨Φ, hΦ, hΦd, hΦ0, hΦ1⟩ := exists_primitive
  let M (N : ℕ) (x : ℝ) : ℝ := N * Real.smoothTransition (N * (α - x))
  let e (N : ℕ) (x : ℝ) : ℝ := Real.exp (-Φ (N * (α - x)))
  have he (N : ℕ) (x : ℝ) : HasDerivAt (e N) (M N x * e N x) x := by
    have h1 : HasDerivAt (fun x : ℝ => N * (α - x)) (N * (-1)) x :=
      ((hasDerivAt_id x).const_sub α).const_mul _
    have h2 : HasDerivAt (fun x => -Φ (N * (α - x))) (M N x) x :=
      ((hΦd _).comp x h1).neg.congr_deriv (by simp only [M]; ring)
    exact h2.exp.congr_deriv (mul_comm _ _)
  have h0 (N : ℕ) (x : ℝ) (hx : α ≤ x) : M N x = 0 ∧ e N x = 1 := by
    have h1 : (N : ℝ) * (α - x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N)
      (by linarith)
    exact ⟨by simp only [M, Real.smoothTransition.zero_of_nonpos h1, mul_zero],
      by simp only [e, hΦ0 _ h1, neg_zero, Real.exp_zero]⟩
  -- a bound for the function near the line
  obtain ⟨L, hL⟩ := hu.lipschitzWith_of_hasCompactSupport huc one_ne_zero
  have hL' (z : ℂ) : |(u z).im| ≤ L * |α - z.re| := by
    have h1 := hL.dist_le_mul z ⟨α, z.im⟩
    rw [dist_of_im_eq (z := z) (w := ⟨α, z.im⟩) rfl, Real.dist_eq, abs_sub_comm] at h1
    refine le_trans ?_ ((dist_comm _ _).trans_le h1)
    have h2 := abs_im_le_norm (u ⟨α, z.im⟩ - u z)
    rwa [sub_im, hα, zero_sub, abs_neg, ← dist_eq_norm] at h2
  have hc (N : ℕ) : Continuous (M N) ∧ Continuous (e N) := ⟨by
    have := Real.smoothTransition.continuous
    fun_prop, continuous_iff_continuousAt.2 fun x => (he N x).continuousAt⟩
  have he1 (N : ℕ) (x : ℝ) : 0 ≤ e N x ∧ e N x ≤ 1 ∧ e N x ≤ Real.exp (1 - N * (α - x)) :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 (hΦ1 _).2),
      Real.exp_le_exp.2 (by linarith [(hΦ1 (N * (α - x))).1])⟩
  have hM1 (N : ℕ) (x : ℝ) : 0 ≤ M N x ∧ M N x ≤ N :=
    ⟨mul_nonneg (Nat.cast_nonneg N) (Real.smoothTransition.nonneg _),
      mul_le_of_le_one_right (Nat.cast_nonneg N) (Real.smoothTransition.le_one _)⟩
  have hp (N : ℕ) {z : ℂ} (hz : z.re < α) : e N z.re * (M N z.re * |(u z).im|) ≤
      L * (tsupport u).indicator (fun _ => 1) z := by
    by_cases hu : z ∈ tsupport u
    · rw [indicator_of_mem hu, mul_one]
      have h1 : 0 ≤ α - z.re := by linarith
      calc e N z.re * (M N z.re * |(u z).im|) ≤
          Real.exp (1 - N * (α - z.re)) * (N * (L * (α - z.re))) := by
            gcongr
            · exact mul_nonneg (hM1 N _).1 (abs_nonneg _)
            · exact (he1 N _).2.2
            · exact (hM1 N _).2
            · exact (hL' z).trans_eq (by rw [abs_of_nonneg h1])
        _ = L * (N * (α - z.re) * Real.exp (1 - N * (α - z.re))) := by ring
        _ ≤ L * (Real.exp (N * (α - z.re) - 1) * Real.exp (1 - N * (α - z.re))) := by
            gcongr
            linarith [Real.add_one_le_exp (N * (α - z.re) - 1)]
        _ = L := by rw [← Real.exp_add, sub_add_sub_cancel, sub_self, Real.exp_zero, mul_one]
    · rw [indicator_of_notMem hu, mul_zero, image_eq_zero_of_notMem_tsupport hu]
      simp
  -- the limit
  have hlim : Tendsto (fun N : ℕ => ∫ z in {z : ℂ | z.re < α},
      ‖(e N z.re : ℂ) * (v z + 2 * M N z.re * (u z).im)‖ ^ 2) atTop
        (𝓝 (∫ z in {z : ℂ | z.re < α}, 0)) := by
    have hS : MeasurableSet {z : ℂ | z.re < α} :=
      (isOpen_lt continuous_re continuous_const).measurableSet
    have h1 (N : ℕ) (z : ℂ) : ‖(e N z.re : ℂ) * (v z + 2 * M N z.re * (u z).im)‖ ≤
        e N z.re * ‖v z‖ + 2 * (e N z.re * (M N z.re * |(u z).im|)) := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (he1 N _).1]
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (he1 N _).1).trans_eq ?_
      rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg (hM1 N _).1,
        Real.norm_eq_abs]
      norm_num
      ring
    refine tendsto_integral_of_dominated_convergence
      (fun z => 2 * ‖v z‖ ^ 2 + 8 * L ^ 2 * (tsupport u).indicator (fun _ => 1) z) (fun N => ?_) ?_
        (fun N => ?_) ?_
    · have h2 := hv
      have h3 := hu.continuous
      have h4 := (hc N).1
      have h5 := (hc N).2
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · exact ((((hv.norm.pow 2).integrable_of_hasCompactSupport (hvc.mono fun z hz hz' =>
        hz (by simp [hz']))).const_mul 2).add (((integrableOn_const
          huc.isCompact.measure_lt_top.ne).integrable_indicator
            huc.isCompact.measurableSet).const_mul _)).restrict
    · refine (ae_restrict_iff' hS).2 (.of_forall fun z hz => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h2 : ‖(e N z.re : ℂ) * (v z + 2 * M N z.re * (u z).im)‖ ≤
          ‖v z‖ + 2 * (L * (tsupport u).indicator (fun _ => 1) z) :=
        (h1 N z).trans (add_le_add (mul_le_of_le_one_left (norm_nonneg _) (he1 N _).2.1)
          (mul_le_mul_of_nonneg_left (hp N hz) zero_le_two))
      refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
      by_cases hu : z ∈ tsupport u
      · simp only [indicator_of_mem hu]
        nlinarith [sq_nonneg (‖v z‖ - 2 * L)]
      · simp only [indicator_of_notMem hu]
        nlinarith [sq_nonneg ‖v z‖]
    · refine (ae_restrict_iff' hS).2 (.of_forall fun z hz => ?_)
      have h2 : 0 < α - z.re := sub_pos.2 hz
      have h3 (N : ℕ) : Real.exp (1 - N * (α - z.re)) =
          Real.exp 1 * Real.exp (-(α - z.re)) ^ N := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        ring_nf
      have h4 : Real.exp (-(α - z.re)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      have h5 : Tendsto (fun N : ℕ => Real.exp 1 * Real.exp (-(α - z.re)) ^ N * ‖v z‖ +
          2 * (Real.exp 1 * |(u z).im| * (N * Real.exp (-(α - z.re)) ^ N))) atTop
            (𝓝 (Real.exp 1 * 0 * ‖v z‖ + 2 * (Real.exp 1 * |(u z).im| * 0))) :=
        (((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le h4).const_mul _).mul_const
          _).add (((tendsto_self_mul_const_pow_of_lt_one (Real.exp_pos _).le h4).const_mul
            _).const_mul _)
      have h6 := squeeze_zero (fun N => norm_nonneg _) (fun N => (h1 N z).trans (add_le_add
        (mul_le_mul_of_nonneg_right ((he1 N z.re).2.2.trans_eq (h3 N)) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (?_ : _ ≤ _ * _ * (N * Real.exp (-(α - z.re)) ^ N))
            zero_le_two))) (by simpa using h5)
      · simpa using h6.pow 2
      · calc _ ≤ Real.exp 1 * Real.exp (-(α - z.re)) ^ N * (N * |(u z).im|) :=
            mul_le_mul ((he1 N z.re).2.2.trans_eq (h3 N))
              (mul_le_mul_of_nonneg_right (hM1 N _).2 (abs_nonneg _))
                (mul_nonneg (hM1 N _).1 (abs_nonneg _)) (by positivity)
          _ = _ := by ring
  rw [integral_zero] at hlim
  obtain ⟨N, hN⟩ := (hlim.eventually_le_const hε).exists
  refine ⟨M N, e N, contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub contDiff_id))), (hΦ.comp
      (contDiff_const.mul (contDiff_const.sub contDiff_id))).neg.exp, fun x => (hM1 N x).1, he N,
        h0 N, hN⟩

variable {K κ ℓ r τ α x₀ x₁ : ℝ} {q : ℂ} {B : Set ℝ} {m c : ℂ → ℝ} {S : ℂ → ℂ →L[ℝ] ℂ}

/-- The operator of a wall that gets higher behind `α`. -/
private theorem IsWalled.isWallOperator
    (h : IsWalled K κ (3 * ℓ) r 1 q {z | z.im ∈ univ ∧ z.re < 3 * ℓ} B m c S) (hK : 0 ≤ K)
    (hκ : 0 ≤ κ) (hα : α ≤ x₀) (hx₀ : x₀ ≤ 0) (hB : Disjoint B (Iio x₀)) (hτ : |τ| = 1)
    {M : ℝ → ℝ} (hM : ContDiff ℝ ∞ M) (hM0 : ∀ x, 0 ≤ M x) (hMα : ∀ x, α ≤ x → M x = 0) :
    IsWallOperator K κ (3 * ℓ) r (-τ) 1 q {z | z.im ∈ univ ∧ z.re < 3 * ℓ} B
      (fun z => m z + M z.re) c (fun _ => .mul ℝ ℂ I) (fun _ => .mul ℝ ℂ (-τ : ℝ))
        fun z => wallTerm 1 (m z + M z.re) (c z) := by
  have hMd : ContDiff ℝ ∞ fun z : ℂ => M z.re := hM.comp reCLM.contDiff
  have hm := h.contDiffOn_mass.add hMd.contDiffOn
  have hS : ContDiffOn ℝ ∞ (fun z => wallTerm 1 (m z + M z.re) (c z))
      {z | z.im ∈ univ ∧ z.re < 3 * ℓ} :=
    (h.contDiffOn_shear.smul contDiffOn_const).sub (hm.smul contDiffOn_const)
  have hU : IsOpen {z : ℂ | z.im ∈ univ ∧ z.re < 3 * ℓ} := by
    simpa using isOpen_lt continuous_re continuous_const
  have hd {z : ℂ} (hz : z.im ∈ univ ∧ z.re < 3 * ℓ) :
      fderiv ℝ (fun z => m z + M z.re) z I = fderiv ℝ m z I := by
    have h1 : HasFDerivAt (fun z : ℂ => M z.re) _ z :=
      (hM.differentiable (by simp) z.re).hasDerivAt.comp_hasFDerivAt z reCLM.hasFDerivAt
    rw [(((h.contDiffOn_mass.contDiffAt (hU.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt.fun_add h1).fderiv]
    simp
  have hα0 := hα.trans hx₀
  exact ⟨by rwa [abs_neg], fun _ => 1, fun _ => (-τ : ℝ), _, contDiffOn_const, contDiffOn_const, hS,
    { norm_left := norm_one
      norm_right := h.norm_right
      measurableSet := h.measurableSet
      volume_le := h.volume_le
      contDiffOn_mass := hm
      contDiffOn_shear := h.contDiffOn_shear
      continuousOn := hS.continuousOn
      page := fun z hz hz' => by
        obtain ⟨h1, h2, -⟩ := h.page z hz hz'
        rw [h1, h2, hMα _ (hα0.trans hz'.1), add_zero, wallTerm_zero, norm_zero]
        exact ⟨rfl, rfl, hκ⟩
      layer := fun z hz hz' => by
        rw [hd hz, hMα _ (hα.trans (not_lt.1 fun h => hB.le_bot ⟨hz', h⟩)), add_zero]
        exact h.layer z hz hz'
      mass := fun z hz hz' hz0 => by
        obtain ⟨h1, h2, h3, h4⟩ := h.mass z hz hz' hz0
        rw [hd hz]
        exact ⟨h1.trans (le_add_of_nonneg_right (hM0 _)), h2, h3.trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hM0 _)) hκ), h4⟩
      left := fun z hz hz' a => by
        rw [wallTerm_apply, sub_self, norm_zero]
        positivity
      right := fun z hz hz' => absurd hz.2 hz'.not_gt },
    fun z hz => ⟨by simp, by simp, by simpa using hK, fun _ => ⟨rfl, rfl⟩, fun b => by simp⟩⟩

/-- The operator of a wall takes a product with a function of the real part to this. -/
private theorem planeOperator_mul_re {g : ℝ → ℝ} {g' : ℝ} {u : ℂ → ℂ} {z : ℂ}
    (hg : HasDerivAt g g' z.re) (hu : DifferentiableAt ℝ u z) :
    planeOperator (fun _ => .mul ℝ ℂ I) (fun _ => .mul ℝ ℂ (-τ : ℝ))
      (fun z => wallTerm 1 (m z) (c z)) (fun z => (g z.re : ℂ) * u z) z =
        I * g' * u z - g z.re * (τ * fderiv ℝ u z I - I * fderiv ℝ u z 1 +
          I * (m z * conj (u z) - 2 * c z * (u z).im)) := by
  have h1 : HasFDerivAt (fun z : ℂ => (g z.re : ℂ)) _ z :=
    ofRealCLM.hasFDerivAt.comp z (hg.comp_hasFDerivAt z reCLM.hasFDerivAt)
  rw [planeOperator, (h1.fun_mul hu.hasFDerivAt).fderiv]
  have h2 : u z - conj (u z) = 2 * (u z).im * I := by
    rw [Complex.sub_conj]
    push_cast
    ring
  simp only [wallTerm_apply, one_mul]
  simp
  linear_combination (g z.re * c z : ℂ) * h2

/-- **Barriers on a strip**: a function on a strip that is real on its edge `α` is small behind a
barrier. -/
theorem exists_setIntegral_le_of_barrier (hK : 1 ≤ K) : ∃ c₀ > 0, ∀ δ > 0, ∃ a : ℝ, ∀ κ ℓ : ℝ,
    0 ≤ κ → κ ≤ K → 0 < ℓ → κ * ℓ ≤ c₀ → ∃ r₀ > 0, ∀ {r τ α x₀ x₁ : ℝ} {q : ℂ} {B : Set ℝ}
      {m c : ℂ → ℝ} {S : ℂ → ℂ →L[ℝ] ℂ} {u : ℂ → ℂ}, 0 < r → r ≤ r₀ → |τ| = 1 →
      IsWalled K κ (3 * ℓ) r 1 q {z | z.im ∈ univ ∧ z.re < 3 * ℓ} B m c S →
      IsBarrier a r univ B m x₀ x₁ → ContDiff ℝ ∞ u → HasCompactSupport u →
      (∀ t, (u ⟨α, t⟩).im = 0) →
        let f (z : ℂ) : ℂ := τ * fderiv ℝ u z I - I * fderiv ℝ u z 1 +
          I * (m z * conj (u z) - 2 * c z * (u z).im)
        ∫ z in {z : ℂ | z.re ∈ Ico α x₁}, ‖u z‖ ^ 2 ≤ r ^ 2 *
          (δ * (∫ z in {z : ℂ | z.re ∈ Icc α ℓ}, (‖f z‖ ^ 2 + ℓ⁻¹ ^ 2 * ‖u z‖ ^ 2)) +
            4 * ∫ z in {z : ℂ | z.re ∈ Ico α x₀}, ‖f z‖ ^ 2) := by
  obtain ⟨c₀, hc₀, C₁, hC₁, h1⟩ := exists_isWallOperator_le (K := 2 * K) (θ := 2) (by linarith)
    two_pos
  obtain ⟨C₂, hC₂, h2⟩ := exists_smoothStep
  refine ⟨c₀, hc₀, fun δ hδ => ?_⟩
  obtain ⟨a, h3⟩ := h1 (δ / (2 * (1 + 4 * C₂ ^ 2))) (by positivity)
  refine ⟨a, fun κ ℓ hκ hκK hℓ hκℓ => ?_⟩
  obtain ⟨r₀, hr₀, h4⟩ := h3 κ ℓ hκ hℓ hκℓ
  refine ⟨r₀, hr₀, ?_⟩
  intro r τ α x₀ x₁ q B m c S u hr hrr hτ h hb hu huc hu0 f
  rcases lt_or_ge x₁ α with hα | hα
  · rw [Ico_eq_empty hα.not_gt, show {z : ℂ | z.re ∈ (∅ : Set ℝ)} = ∅ from rfl, setIntegral_empty]
    have h5 : 0 ≤ ∫ z in {z : ℂ | z.re ∈ Icc α ℓ}, (‖f z‖ ^ 2 + ℓ⁻¹ ^ 2 * ‖u z‖ ^ 2) :=
      integral_nonneg fun z => by positivity
    have h6 : 0 ≤ ∫ z in {z : ℂ | z.re ∈ Ico α x₀}, ‖f z‖ ^ 2 :=
      integral_nonneg fun z => sq_nonneg _
    positivity
  obtain ⟨χ, hχ, hχ01, hχ1, hχ0, hχd, hχd0⟩ := h2 (-(ℓ / 2)) (half_pos hℓ)
  have hα₀ := hα.trans hb.le
  have hα0 := hα₀.trans hb.nonpos
  -- the coefficients as continuous functions
  have hU : IsOpen {z : ℂ | z.im ∈ univ ∧ z.re < 3 * ℓ} := by
    simpa using isOpen_lt continuous_re continuous_const
  have hcut {k : ℂ → ℝ} (hk : ContDiffOn ℝ ∞ k {z | z.im ∈ univ ∧ z.re < 3 * ℓ}) :
      Continuous fun z : ℂ => k ⟨min z.re ℓ, z.im⟩ := by
    refine hk.continuousOn.comp_continuous (f := fun z : ℂ => (⟨min z.re ℓ, z.im⟩ : ℂ)) ?_ fun z =>
      ⟨mem_univ _, (min_le_right _ _).trans_lt (by linarith)⟩
    exact equivRealProdCLM.symm.continuous.comp (by fun_prop :
      Continuous fun z : ℂ => (min z.re ℓ, z.im))
  obtain ⟨m', hm'⟩ : ∃ m' : ℂ → ℝ, m' = fun z => m ⟨min z.re ℓ, z.im⟩ := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c' : ℂ → ℝ, c' = fun z => c ⟨min z.re ℓ, z.im⟩ := ⟨_, rfl⟩
  have hmc : Continuous m' := hm' ▸ hcut h.contDiffOn_mass
  have hcc : Continuous c' := hc' ▸ hcut h.contDiffOn_shear
  let f' (z : ℂ) : ℂ := τ * fderiv ℝ u z I - I * fderiv ℝ u z 1 +
    I * (m' z * conj (u z) - 2 * c' z * (u z).im)
  have hff (z : ℂ) (hz : z.re ≤ ℓ) : f' z = f z := by
    simp only [f, f', hm', hc', min_eq_left hz, eta]
  have hud (v : ℂ) : Continuous fun z => fderiv ℝ u z v :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have huc' := hu.continuous
  have hf' : Continuous f' := by fun_prop
  have hfc : HasCompactSupport f' := huc.mono' fun z hz => by
    by_contra hz'
    exact hz (by simp [f', image_eq_zero_of_notMem_tsupport hz', fderiv_of_notMem_tsupport ℝ hz'])
  set δ' := δ / (2 * (1 + 4 * C₂ ^ 2)) with hδ'
  have hδ'0 : 0 < δ' := by positivity
  set X := ∫ z in {z : ℂ | z.re ∈ Icc α ℓ}, (‖f z‖ ^ 2 + ℓ⁻¹ ^ 2 * ‖u z‖ ^ 2) with hX
  set Y := ∫ z in {z : ℂ | z.re ∈ Ico α x₀}, ‖f z‖ ^ 2 with hY
  suffices hs : ∀ ε > 0, ∫ z in {z : ℂ | z.re ∈ Ico α x₁}, ‖u z‖ ^ 2 ≤
      r ^ 2 * (δ' * (ε + 2 * (1 + 4 * C₂ ^ 2) * X) + 4 * (ε + Y)) by
    refine le_of_forall_pos_le_add fun η hη => ?_
    refine (hs (η / (r ^ 2 * (δ' + 4))) (by positivity)).trans_eq ?_
    have h5 : r ^ 2 * (δ' + 4) * (η / (r ^ 2 * (δ' + 4))) = η := mul_div_cancel₀ _ (by positivity)
    have h6 : δ' * (2 * (1 + 4 * C₂ ^ 2)) = δ := div_mul_cancel₀ _ (by positivity)
    linear_combination h5 + r ^ 2 * X * h6
  intro ε hε
  obtain ⟨M, e, hM, he, hM0, hed, hMα, hMε⟩ := exists_high_wall (hu.of_le (by simp)) huc hu0 hf' hfc
    hε
  have hW := h.isWallOperator (by linarith) hκ hα₀ hb.nonpos hb.disjoint hτ hM hM0
    fun x hx => (hMα x hx).1
  obtain ⟨B₂, m₂, c₂, A₂, A₂', Q₂, hW₂, hB₂, hm₂⟩ :=
    hW.exists_extension isOpen_univ hK hκ hκK hℓ hr
  -- the continued function
  let g (x : ℝ) : ℝ := χ (-x) * e x
  have hg (x : ℝ) : HasDerivAt g (χ (-x) * (M x * e x) - deriv χ (-x) * e x) x :=
    (((hχ.differentiable (by simp) (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).mul
      (hed x)).congr_deriv (by rw [Function.comp_apply]; ring)
  have hgu : ContDiff ℝ ∞ fun z : ℂ => (g z.re : ℂ) * u z :=
    (ofRealCLM.contDiff.comp (((hχ.comp contDiff_neg).mul he).comp reCLM.contDiff)).mul hu
  have hg0 (x : ℝ) (hx : ℓ ≤ x) : g x = 0 := by
    rw [show g x = χ (-x) * e x from rfl, hχ0 _ (by linarith), zero_mul]
  have hw : IsPlaneTest {z | z.im ∈ univ} fun z : ℂ => (g z.re : ℂ) * u z :=
    ⟨hgu, huc.mul_left, fun z _ => mem_univ _⟩
  have hP (z : ℂ) (hz : z.re ≤ ℓ) : planeOperator A₂ A₂' Q₂ (fun z : ℂ => (g z.re : ℂ) * u z) z =
      I * (χ (-z.re) * (M z.re * e z.re) - deriv χ (-z.re) * e z.re : ℝ) * u z -
        g z.re * (f z + I * M z.re * conj (u z)) := by
    have h5 := planeOperator_mul_re (m := fun z => m z + M z.re) (c := c) (τ := τ) (hg z.re)
      (hu.differentiable (by simp) z)
    obtain ⟨-, h6, h7, h8⟩ := hm₂ z hz
    rw [planeOperator] at h5 ⊢
    rw [h6, h7, h8, h5]
    simp only [f]
    push_cast
    ring
  obtain ⟨hA, hA', hQ, -⟩ := hW₂.contDiffOn
  obtain ⟨hPc, hPs⟩ := hw.continuous_planeOperator (isOpen_univ.preimage continuous_im)
    hA.continuousOn hA'.continuousOn hQ.continuousOn
  set P := planeOperator A₂ A₂' Q₂ fun z : ℂ => (g z.re : ℂ) * u z with hPd
  have hPi := integrable_norm_sq hPc hPs
  have hm {t : Set ℝ} (ht : MeasurableSet t) : MeasurableSet {z : ℂ | z.re ∈ t} :=
    measurable_re ht
  have hsplit {t : Set ℝ} (ht : MeasurableSet t) (hαt : t ⊆ Ici α) :
      ∫ z in {z : ℂ | z.re < α} ∪ {z | z.re ∈ t}, ‖P z‖ ^ 2 =
        (∫ z in {z : ℂ | z.re < α}, ‖P z‖ ^ 2) + ∫ z in {z : ℂ | z.re ∈ t}, ‖P z‖ ^ 2 :=
    setIntegral_union (disjoint_left.2 fun z (hz : z.re < α) (hz' : z.re ∈ t) =>
      (mem_Ici.1 (hαt hz')).not_gt hz) (hm ht) hPi.integrableOn hPi.integrableOn
  -- behind the edge of the strip
  have h5 : ∫ z in {z : ℂ | z.re < α}, ‖P z‖ ^ 2 ≤ ε := by
    refine (setIntegral_congr_fun (hm measurableSet_Iio) fun z (hz : z.re < α) => ?_).trans_le hMε
    have h6 : u z - conj (u z) = 2 * (u z).im * I := by
      rw [Complex.sub_conj]
      push_cast
      ring
    have h7 : P z = -(e z.re * (f' z + 2 * M z.re * (u z).im)) := by
      rw [hP z (by linarith), hff z (by linarith)]
      simp only [g]
      rw [hχ1 _ (by linarith), hχd0 _ (by linarith)]
      push_cast
      linear_combination (I * M z.re * e z.re : ℂ) * h6 + 2 * M z.re * e z.re * (u z).im * I_sq
    simp only [h7, norm_neg]
  -- on the strip
  have hP' (z : ℂ) (hz : z.re ∈ Icc α ℓ) :
      P z = -(I * deriv χ (-z.re) * u z + χ (-z.re) * f z) := by
    rw [hP z hz.2]
    simp only [g]
    rw [(hMα _ hz.1).1, (hMα _ hz.1).2]
    push_cast
    ring
  have h6 : ∫ z in {z : ℂ | z.re ∈ Icc α ℓ}, ‖P z‖ ^ 2 ≤ 2 * (1 + 4 * C₂ ^ 2) * X := by
    rw [hX, ← integral_const_mul]
    refine setIntegral_mono_on hPi.integrableOn ((((integrable_norm_sq hf' hfc).add
      ((integrable_norm_sq huc' huc).const_mul (ℓ⁻¹ ^ 2))).integrableOn.congr_fun (fun z hz => ?_)
        (hm measurableSet_Icc)).const_mul _) (hm measurableSet_Icc) fun z hz => ?_
    · simp only [Pi.add_apply, hff z hz.2]
    · have h7 : ‖P z‖ ≤ 2 * C₂ * (ℓ⁻¹ * ‖u z‖) + ‖f z‖ := by
        rw [hP' z hz, norm_neg]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ((hχd _).trans_eq ?_) (norm_nonneg _)
          field_simp
        · rw [norm_mul, norm_real, Real.norm_of_nonneg (hχ01 _).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 _).2
      have h8 := pow_le_pow_left₀ (norm_nonneg _) h7 2
      have h9 := mul_nonneg (sq_nonneg C₂) (sq_nonneg ‖f z‖)
      nlinarith [sq_nonneg (2 * C₂ * (ℓ⁻¹ * ‖u z‖) - ‖f z‖), sq_nonneg (ℓ⁻¹ * ‖u z‖)]
  have h7 : ∫ z in {z : ℂ | z.re ∈ Ico α x₀}, ‖P z‖ ^ 2 = Y := by
    refine setIntegral_congr_fun (hm measurableSet_Ico) fun z (hz : z.re ∈ Ico α x₀) => ?_
    have h8 : 0 ≤ -z.re := by linarith [hz.2, hb.nonpos]
    simp only [hP' z ⟨hz.1, by linarith⟩]
    rw [hχ1 _ (by linarith), hχd0 _ (by linarith), norm_neg]
    simp
  have h8 : ∫ z, ‖P z‖ ^ 2 ≤ ε + 2 * (1 + 4 * C₂ ^ 2) * X := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := {z : ℂ | z.re < α} ∪ {z | z.re ∈ Icc α ℓ}) fun z hz => ?_,
      hsplit measurableSet_Icc Icc_subset_Ici_self]
    · exact add_le_add h5 h6
    · have h7 : ℓ < z.re := not_le.1 fun h7 => hz ((lt_or_ge z.re α).imp id fun h8 => ⟨h8, h7⟩)
      have h8 : (fun z : ℂ => (g z.re : ℂ) * u z) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [continuous_re.continuousAt.eventually_const_lt h7] with y hy
        rw [hg0 _ hy.le, ofReal_zero, zero_mul]
      simp [hPd, planeOperator, h8.fderiv_eq, hg0 _ h7.le]
  have h9 : ∫ z in {z : ℂ | z.re < x₀}, ‖P z‖ ^ 2 ≤ ε + Y := by
    have h10 : {z : ℂ | z.re < x₀} = {z | z.re < α} ∪ {z | z.re ∈ Ico α x₀} :=
      Set.ext fun z => ⟨fun hz => (lt_or_ge z.re α).imp id fun h => ⟨h, hz⟩,
        fun hz => hz.elim (fun h => h.trans_le hα₀) fun h => h.2⟩
    rw [h10, hsplit measurableSet_Ico Ico_subset_Ici_self, h7]
    exact add_le_add_left h5 _
  have hmm (x : ℝ) (hx : x₁ ≤ x) (hx' : x ≤ 0) (z : ℂ) : m₂ (x + z.im * I) = m (x + z.im * I) := by
    have h10 : (x + z.im * I : ℂ).re = x := by simp
    rw [(hm₂ _ (by linarith)).1, h10, (hMα x (hα.trans hx)).1, add_zero]
  have hb₂ : IsBarrier a r {z | z.im ∈ univ} B₂ m₂ x₀ x₁ :=
    { le := hb.le
      nonpos := hb.nonpos
      disjoint := disjoint_left.2 fun x hx hx' => disjoint_left.1 hb.disjoint
        ((hB₂ x (hx'.trans_le hb.nonpos)).1 hx) hx'
      le_integral := fun z _ => (hb.le_integral z (mem_univ z)).trans_eq
        (intervalIntegral.integral_congr fun x hx => by
          rw [uIcc_of_le hb.le] at hx
          exact (hmm x hx.1 (hx.2.trans hb.nonpos) z).symm)
      log_le_integral := fun z _ => (hb.log_le_integral z (mem_univ z)).trans_eq
        (intervalIntegral.integral_congr fun x hx => by
          rw [uIcc_of_le (hb.le.trans hb.nonpos)] at hx
          exact (hmm x hx.1 hx.2 z).symm) }
  have h10 := ((h4 hr hrr (isOpen_univ.preimage continuous_im) (fun _ _ _ => mem_univ _) hW₂
    (by norm_num) hw).2.2 x₀ x₁).1 hb₂
  have h11 : ∫ z in {z : ℂ | z.re ∈ Ico α x₁}, ‖u z‖ ^ 2 ≤
      ∫ z in {z : ℂ | z.re < x₁}, ‖(g z.re : ℂ) * u z‖ ^ 2 := by
    refine (setIntegral_congr_fun (hm measurableSet_Ico) fun z (hz : z.re ∈ Ico α x₁) =>
      ?_).trans_le (setIntegral_mono_set (integrable_norm_sq hgu.continuous
        hw.hasCompactSupport).integrableOn (.of_forall fun z => sq_nonneg _)
          (LE.le.eventuallyLE fun z hz => hz.2))
    simp only [g]
    rw [hχ1 _ (by linarith [hz.2, hb.le, hb.nonpos]), (hMα _ hz.1).2]
    simp
  refine h11.trans (h10.trans ?_)
  gcongr

end SeibergWitten.DiscSurface
