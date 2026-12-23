/-
Square integrable solutions near a simple pole gain one power of the normal coordinate.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Tangential.CutoffEquation

/-!
# The gain of one power at a pole

Where `|lam| < m`, a function of finite weighted norm at `lam₀` whose image has the finite norm of
a higher `lam` is finite at `lam`: multiply by `t ^ a (t + τ) ^ -q` with small `a`, `q`, apply the
collar inequality and let `τ` tend to zero.  For `m > 1 / 2` a square integrable solution with
square integrable right hand side has `t⁻¹ u` and its first derivatives square integrable.

## Main results

* `NahmPole.PoleData.exists_lift`: the higher weight.
* `NahmPole.PoleData.integrableOn_pole_gain`: the local statement for solutions.
-/

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace NahmPole

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {ι : Type*} [Fintype ι]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- A limit of continuous nonnegative functions of bounded integral is integrable. -/
theorem integrableOn_of_tendsto_of_integral_le {S : Set E} (hS : MeasurableSet S)
    {G : ℕ → E → ℝ} {f : E → ℝ} (hf : ContinuousOn f S) (hf0 : ∀ x ∈ S, 0 ≤ f x)
    (hG : ∀ n, IntegrableOn (G n) S μ) (hG0 : ∀ n, ∀ x ∈ S, 0 ≤ G n x) {B : ℝ}
    (hB : ∀ n, ∫ x in S, G n x ∂μ ≤ B)
    (hlim : ∀ x ∈ S, Tendsto (fun n => G n x) atTop (𝓝 (f x))) : IntegrableOn f S μ := by
  refine ⟨hf.aestronglyMeasurable hS, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_mem hS).mono fun x hx => hf0 x hx)]
  have h1 : ∫⁻ x in S, ENNReal.ofReal (f x) ∂μ ≤
      liminf (fun n => ∫⁻ x in S, ENNReal.ofReal (G n x) ∂μ) atTop := by
    refine le_trans (le_of_eq (lintegral_congr_ae ((ae_restrict_mem hS).mono fun x hx => ?_)))
      (lintegral_liminf_le' fun n => (hG n).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
    exact ((ENNReal.tendsto_ofReal (hlim x hx)).liminf_eq).symm
  refine lt_of_le_of_lt (h1.trans (liminf_le_of_le (by isBoundedDefault) fun b hb => ?_))
    (ENNReal.ofReal_lt_top (r := B))
  obtain ⟨n, hn⟩ := hb.exists
  refine hn.trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hG n)
    ((ae_restrict_mem hS).mono fun x hx => hG0 n x hx)]
  exact ENNReal.ofReal_le_ofReal (hB n)

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- A weighted square dominated on a bounded part of the collar by a higher one is integrable. -/
theorem integrableOn_weight_mono {t : E →L[ℝ] ℝ} {T : Set E} (hT : MeasurableSet T)
    (hT0 : ∀ x ∈ T, 0 < t x) {g : E → ℝ} (hg : ContinuousOn g T) (hg0 : ∀ x ∈ T, 0 ≤ g x)
    (hg1 : ∀ x ∈ T, 1 < t x → g x = 0) {p q : ℝ} (hpq : q ≤ p)
    (hi : IntegrableOn (fun x => t x ^ q * g x) T μ) :
    IntegrableOn (fun x => t x ^ p * g x) T μ := by
  refine Integrable.mono' hi (((t.continuous.continuousOn.rpow_const fun x hx =>
    Or.inl (hT0 x hx).ne').mul hg).aestronglyMeasurable hT)
    ((ae_restrict_mem hT).mono fun x hx => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hT0 x hx).le _) (hg0 x hx))]
  rcases le_or_gt (t x) 1 with h1 | h1
  · exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge (hT0 x hx) h1 hpq) (hg0 x hx)
  · simp [hg1 x hx h1]

namespace PoleData

variable {t : E →L[ℝ] ℝ} {e : E} {v : ι → E} {A : F →L[ℝ] F} {a : ι → E → F →L[ℝ] F}
  {G : ι → ι → E → ℝ} {m : ℝ}

/-- **One step up.**  For exponents in a small interval the finite norm at `s` and that of the
image at `s'` give the finite norm at `s'`. -/
theorem exists_lift_step (h : PoleData t e v A a G m) {K : Set E} (hK : IsCompact K) {c : ℝ}
    (hc : 0 < c)
    (hpos : ∀ x ∈ K, ∀ p : ι → F, c * ∑ i, ‖p i‖ ^ 2 ≤ ∑ i, ∑ j, G i j x * ⟪p i, p j⟫)
    {lam : ℝ} (hlam : |lam| < m) :
    ∃ r > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∀ s s' : ℝ, |s - lam| < r → s ≤ s' → s' ≤ s + r →
      ∀ u f : E → F, (∀ x, 0 < t x → ContDiffAt ℝ 2 u x) → tsupport u ⊆ K →
      (∀ x ∈ tsupport u, t x ≤ δ) → (∀ x, 0 < t x → ContinuousAt f x) →
      (∀ x ∉ tsupport u, f x = 0) →
      (∀ x, 0 < t x → ‖f x - poleSystem t e v A a u x‖ ≤ η * (t x)⁻¹ * ‖u x‖) →
      IntegrableOn (fun x => t x ^ (-2 * s - 1) * ‖u x‖ ^ 2) {x | 0 < t x} μ →
      IntegrableOn (fun x => t x ^ (-2 * s' + 1) * ‖f x‖ ^ 2) {x | 0 < t x} μ →
        IntegrableOn (fun x => t x ^ (-2 * s' - 1) * ‖u x‖ ^ 2) {x | 0 < t x} μ := by
  obtain ⟨δ, hδ, η, hη, C, hC, hest⟩ :=
    h.exists_collar_estimate_of_integrableOn (μ := μ) hK hc hpos hlam
  refine ⟨η / 4, by positivity, δ, hδ, η / 4, by positivity,
    fun s s' hs hss' hs'r u f hu huK huδ hf hf0 hfu iN iQ => ?_⟩
  set S := {x : E | 0 < t x}
  have hSo : IsOpen S := isOpen_lt continuous_const t.continuous
  set a' : ℝ := lam - s
  set q : ℝ := s' - s
  have hq : 0 ≤ q := sub_nonneg.2 hss'
  set w : ℕ → E → ℝ := fun n x => t x ^ a' * (t x + 1 / (n + 1)) ^ (-q)
  have hτ : ∀ (n : ℕ) x, 0 < t x → 0 < t x + 1 / ((n : ℝ) + 1) := fun n x hx => by positivity
  have cu : ∀ x, 0 < t x → ContinuousAt u x := fun x hx => (hu x hx).continuousAt
  have cw : ∀ r : ℝ, ∀ x, 0 < t x → ContinuousAt (fun y => t y ^ r) x := fun r x hx =>
    (hasFDerivAt_weight t r hx).continuousAt
  have hw2 : ∀ n x, 0 < t x → ContDiffAt ℝ 2 (w n) x := fun n x hx =>
    (contDiffAt_weight t a' hx).mul ((Real.contDiffAt_rpow_const_of_ne (hτ n x hx).ne').comp x
      (t.contDiff.contDiffAt.add contDiffAt_const))
  have hwd : ∀ n x, 0 < t x → HasFDerivAt (w n)
      ((w n x * (a' * (t x)⁻¹ - q * (t x + 1 / ((n : ℝ) + 1))⁻¹)) • t) x := fun n x hx => by
    have d := (hasFDerivAt_weight t a' hx).mul
      ((Real.hasDerivAt_rpow_const (p := -q) (Or.inl (hτ n x hx).ne')).comp_hasFDerivAt x
        (t.hasFDerivAt.add_const (1 / ((n : ℝ) + 1))))
    refine d.congr_fderiv ?_
    ext z
    simp only [w, Function.comp_apply, add_apply, smul_apply, smul_eq_mul,
      Real.rpow_sub_one hx.ne', Real.rpow_sub_one (hτ n x hx).ne']
    field_simp
    ring_nf
  set U : ℕ → E → F := fun n x => w n x • u x
  set g : ℕ → E → F := fun n => S.indicator fun x => w n x • f x
  have hUs : ∀ n, tsupport (U n) ⊆ tsupport u := fun n => tsupport_smul_subset_right (w n) u
  have hg : ∀ n x, 0 < t x → g n x = w n x • f x := fun n x hx => indicator_of_mem (s := S) hx _
  have hg0 : ∀ n, ∀ x ∉ tsupport (U n), g n x = 0 := fun n x hx => by
    by_cases hxS : x ∈ S
    · rw [hg n x hxS]
      have hxu : x ∉ tsupport u := by
        refine notMem_tsupport_iff_eventuallyEq.2 ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx, hSo.mem_nhds hxS] with y hy hyS
        exact (smul_eq_zero.1 hy).resolve_left
          (mul_pos (Real.rpow_pos_of_pos hyS _) (Real.rpow_pos_of_pos (hτ n y hyS) _)).ne'
      simp [hf0 x hxu]
    · exact indicator_of_notMem hxS _
  have hgP : ∀ n x, 0 < t x →
      ‖g n x - poleSystem t e v A a (U n) x‖ ≤ η * (t x)⁻¹ * ‖U n x‖ := by
    intro n x hx
    have d := (hwd n x hx).smul ((hu x hx).differentiableAt two_ne_zero).hasFDerivAt
    have eP : g n x - poleSystem t e v A a (U n) x = w n x • (f x - poleSystem t e v A a u x) -
        (a' * (t x)⁻¹ - q * (t x + 1 / ((n : ℝ) + 1))⁻¹) • U n x := by
      rw [hg n x hx]
      simp only [poleSystem, U]
      rw [show fderiv ℝ (fun y => w n y • u y) x = _ from d.fderiv]
      simp [h.normal, h.tangential, smul_sub, smul_add, Finset.smul_sum, smul_smul]
      module
    have h1 : |a'| ≤ η / 4 := by simp only [a']; rw [abs_sub_comm]; exact hs.le
    have h2 : |a' * (t x)⁻¹ - q * (t x + 1 / ((n : ℝ) + 1))⁻¹| ≤ η / 2 * (t x)⁻¹ := by
      refine (abs_sub _ _).trans ?_
      have h3 : (t x + 1 / ((n : ℝ) + 1))⁻¹ ≤ (t x)⁻¹ :=
        inv_anti₀ hx (le_add_of_nonneg_right (by positivity))
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hx), abs_of_nonneg hq,
        abs_of_pos (inv_pos.2 (hτ n x hx))]
      have hq' : q ≤ η / 4 := by linarith
      calc |a'| * (t x)⁻¹ + q * (t x + 1 / ((n : ℝ) + 1))⁻¹
          ≤ η / 4 * (t x)⁻¹ + η / 4 * (t x)⁻¹ := by gcongr
        _ = _ := by ring
    rw [eP]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |w n x| * ‖f x - poleSystem t e v A a u x‖ +
          |a' * (t x)⁻¹ - q * (t x + 1 / ((n : ℝ) + 1))⁻¹| * ‖U n x‖
        ≤ |w n x| * (η / 4 * (t x)⁻¹ * ‖u x‖) + η / 2 * (t x)⁻¹ * ‖U n x‖ := by
          gcongr; exact hfu x hx
      _ = 3 * η / 4 * (t x)⁻¹ * ‖U n x‖ := by
          simp only [U, norm_smul, Real.norm_eq_abs]; ring
      _ ≤ _ := by gcongr; linarith
  have sq : ∀ (n : ℕ) x, 0 < t x → ∀ (r : ℝ) (p : F), t x ^ (-2 * lam + r) * ‖w n x • p‖ ^ 2 =
      t x ^ (-2 * s + r) * (t x + 1 / ((n : ℝ) + 1)) ^ (-2 * q) * ‖p‖ ^ 2 := by
    intro n x hx r p
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp only [w, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hx.le,
      ← Real.rpow_mul (hτ n x hx).le, ← mul_assoc, ← Real.rpow_add hx]
    congr 2
    · congr 1; simp only [a']; push_cast; ring
    · push_cast; ring_nf
  have mono : ∀ (n : ℕ) x, 0 < t x → (t x + 1 / ((n : ℝ) + 1)) ^ (-2 * q) ≤ t x ^ (-2 * q) :=
    fun n x hx => Real.rpow_le_rpow_of_nonpos hx (le_add_of_nonneg_right (by positivity))
      (by linarith)
  have cG : ∀ (n : ℕ) (r : ℝ), ∀ x, 0 < t x → ContinuousAt
      (fun y => t y ^ r * (t y + 1 / ((n : ℝ) + 1)) ^ (-2 * q)) x := fun n r x hx =>
    (cw r x hx).mul ((t.continuous.continuousAt.add continuousAt_const).rpow_const
      (Or.inl (hτ n x hx).ne'))
  have iU : ∀ n, IntegrableOn (fun x => t x ^ (-2 * lam - 1) * ‖U n x‖ ^ 2) S μ := by
    intro n
    have key : IntegrableOn
        (fun x => t x ^ (-2 * s - 1) * (t x + 1 / ((n : ℝ) + 1)) ^ (-2 * q) * ‖u x‖ ^ 2) S μ := by
      refine Integrable.mono' (iN.const_mul ((1 / ((n : ℝ) + 1)) ^ (-2 * q)))
        ((continuousOn_of_forall_continuousAt fun x hx => (cG n _ x hx).mul
          ((cu x hx).norm.pow 2)).aestronglyMeasurable hSo.measurableSet)
        ((ae_restrict_mem hSo.measurableSet).mono fun x (hx : 0 < t x) => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by have := hτ n x hx; positivity)]
      have h1 : (t x + 1 / ((n : ℝ) + 1)) ^ (-2 * q) ≤ (1 / ((n : ℝ) + 1)) ^ (-2 * q) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (le_add_of_nonneg_left hx.le) (by linarith)
      have h2 : 0 ≤ t x ^ (-2 * s - 1) * ‖u x‖ ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 h2]
    refine key.congr_fun (fun x hx => ?_) hSo.measurableSet
    simpa [sub_eq_add_neg] using (sq n x hx (-1) (u x)).symm
  have iF : ∀ n, IntegrableOn (fun x => t x ^ (-2 * lam + 1) * ‖g n x‖ ^ 2) S μ := by
    intro n
    have key : IntegrableOn
        (fun x => t x ^ (-2 * s + 1) * (t x + 1 / ((n : ℝ) + 1)) ^ (-2 * q) * ‖f x‖ ^ 2) S μ := by
      refine Integrable.mono' iQ ((continuousOn_of_forall_continuousAt fun x hx =>
        (cG n _ x hx).mul ((hf x hx).norm.pow 2)).aestronglyMeasurable hSo.measurableSet)
        ((ae_restrict_mem hSo.measurableSet).mono fun x (hx : 0 < t x) => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by have := hτ n x hx; positivity),
        show -2 * s' + 1 = -2 * s + 1 + -2 * q by simp only [q]; ring,
        Real.rpow_add hx (-2 * s + 1)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mono n x hx) (by positivity)) (sq_nonneg _)
    refine key.congr_fun (fun x hx => ?_) hSo.measurableSet
    simp only [hg n x hx, sq n x hx 1 (f x)]
  have bound : ∀ n, ∫ x in S, t x ^ (-2 * lam - 1) * ‖U n x‖ ^ 2 ∂μ ≤
      C * ∫ x in S, t x ^ (-2 * s' + 1) * ‖f x‖ ^ 2 ∂μ := by
    intro n
    have hb := (hest (U n) (g n) (fun x hx => (hw2 n x hx).smul (hu x hx))
      ((hUs n).trans huK) (fun x hx => huδ x (hUs n hx))
      (fun x hx => (((hw2 n x hx).continuousAt.smul (hf x hx))).congr
        ((eventually_of_mem (hSo.mem_nhds hx) fun y hy => (hg n y hy).symm)))
      (hg0 n) (hgP n) (iU n) (iF n)).2
    refine le_trans ((le_add_of_nonneg_right ?_).trans hb) (mul_le_mul_of_nonneg_left ?_ hC)
    · exact setIntegral_nonneg hSo.measurableSet fun x (hx : 0 < t x) => by positivity
    · refine setIntegral_mono_on (iF n) iQ hSo.measurableSet fun x (hx : 0 < t x) => ?_
      rw [hg n x hx, sq n x hx 1 (f x), show -2 * s' + 1 = -2 * s + 1 + -2 * q by
        simp only [q]; ring, Real.rpow_add hx (-2 * s + 1)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mono n x hx) (by positivity)) (sq_nonneg _)
  refine integrableOn_of_tendsto_of_integral_le hSo.measurableSet
    (continuousOn_of_forall_continuousAt fun x hx => (cw _ x hx).mul ((cu x hx).norm.pow 2))
    (fun x (hx : 0 < t x) => by positivity) iU (fun n x (hx : 0 < t x) => by positivity) bound
    fun x (hx : 0 < t x) => ?_
  simp only [U, show ∀ n, t x ^ (-2 * lam - 1) * ‖w n x • u x‖ ^ 2 =
    t x ^ (-2 * s - 1) * (t x + 1 / ((n : ℝ) + 1)) ^ (-2 * q) * ‖u x‖ ^ 2 from fun n => by
      simpa [sub_eq_add_neg] using sq n x hx (-1) (u x)]
  rw [show -2 * s' - 1 = -2 * s - 1 + -2 * q by simp only [q]; ring, Real.rpow_add hx]
  refine (Tendsto.const_mul _ ?_).mul_const _
  have h0 : Tendsto (fun n : ℕ => t x + 1 / ((n : ℝ) + 1)) atTop (𝓝 (t x)) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (t x)
  exact h0.rpow_const (Or.inl hx.ne')

/-- **The higher weight.**  Between exponents of absolute value below `m` the finite norm at the
lower one and that of the image at the higher one give the finite norms at the higher one. -/
theorem exists_lift (h : PoleData t e v A a G m) {K : Set E} (hK : IsCompact K) {c : ℝ}
    (hc : 0 < c)
    (hpos : ∀ x ∈ K, ∀ p : ι → F, c * ∑ i, ‖p i‖ ^ 2 ≤ ∑ i, ∑ j, G i j x * ⟪p i, p j⟫)
    {lo hi : ℝ} (hlo : -m < lo) (hhi : hi < m) (hle : lo ≤ hi) :
    ∃ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∀ u f : E → F,
      (∀ x, 0 < t x → ContDiffAt ℝ 2 u x) → tsupport u ⊆ K → (∀ x ∈ tsupport u, t x ≤ δ) →
      (∀ x, 0 < t x → ContinuousAt f x) → (∀ x ∉ tsupport u, f x = 0) →
      (∀ x, 0 < t x → ‖f x - poleSystem t e v A a u x‖ ≤ η * (t x)⁻¹ * ‖u x‖) →
      IntegrableOn (fun x => t x ^ (-2 * lo - 1) * ‖u x‖ ^ 2) {x | 0 < t x} μ →
      IntegrableOn (fun x => t x ^ (-2 * hi + 1) * ‖f x‖ ^ 2) {x | 0 < t x} μ →
        IntegrableOn (fun x => t x ^ (-2 * hi - 1) * ‖u x‖ ^ 2) {x | 0 < t x} μ ∧
          IntegrableOn (fun x => t x ^ (-2 * hi + 1) * (‖fderiv ℝ u x e‖ ^ 2 +
            ∑ i, ‖fderiv ℝ u x (v i)‖ ^ 2)) {x | 0 < t x} μ := by
  obtain ⟨r, hr, δ₁, hδ₁, η₁, hη₁, hstep⟩ :
      ∃ r > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∀ s ∈ Icc lo hi, ∀ s', s ≤ s' → s' ≤ s + r →
        ∀ u f : E → F, (∀ x, 0 < t x → ContDiffAt ℝ 2 u x) → tsupport u ⊆ K →
        (∀ x ∈ tsupport u, t x ≤ δ) → (∀ x, 0 < t x → ContinuousAt f x) →
        (∀ x ∉ tsupport u, f x = 0) →
        (∀ x, 0 < t x → ‖f x - poleSystem t e v A a u x‖ ≤ η * (t x)⁻¹ * ‖u x‖) →
        IntegrableOn (fun x => t x ^ (-2 * s - 1) * ‖u x‖ ^ 2) {x | 0 < t x} μ →
        IntegrableOn (fun x => t x ^ (-2 * s' + 1) * ‖f x‖ ^ 2) {x | 0 < t x} μ →
          IntegrableOn (fun x => t x ^ (-2 * s' - 1) * ‖u x‖ ^ 2) {x | 0 < t x} μ := by
    refine (isCompact_Icc (a := lo) (b := hi)).induction_on
      (p := fun I => ∃ r > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∀ s ∈ I, ∀ s', s ≤ s' →
        s' ≤ s + r → ∀ u f : E → F, (∀ x, 0 < t x → ContDiffAt ℝ 2 u x) → tsupport u ⊆ K →
        (∀ x ∈ tsupport u, t x ≤ δ) → (∀ x, 0 < t x → ContinuousAt f x) →
        (∀ x ∉ tsupport u, f x = 0) →
        (∀ x, 0 < t x → ‖f x - poleSystem t e v A a u x‖ ≤ η * (t x)⁻¹ * ‖u x‖) →
        IntegrableOn (fun x => t x ^ (-2 * s - 1) * ‖u x‖ ^ 2) {x | 0 < t x} μ →
        IntegrableOn (fun x => t x ^ (-2 * s' + 1) * ‖f x‖ ^ 2) {x | 0 < t x} μ →
          IntegrableOn (fun x => t x ^ (-2 * s' - 1) * ‖u x‖ ^ 2) {x | 0 < t x} μ)
      ⟨1, one_pos, 1, one_pos, 1, one_pos, fun s hs => (notMem_empty s hs).elim⟩ ?_ ?_ ?_
    · rintro I J hIJ ⟨r, hr, δ, hδ, η, hη, h'⟩
      exact ⟨r, hr, δ, hδ, η, hη, fun s hs => h' s (hIJ hs)⟩
    · rintro I J ⟨r, hr, δ, hδ, η, hη, h₁⟩ ⟨r', hr', δ', hδ', η', hη', h₂⟩
      refine ⟨min r r', lt_min hr hr', min δ δ', lt_min hδ hδ', min η η', lt_min hη hη',
        fun s hs s' hss hsr u f hu huK huδ hf hf0 hfu => ?_⟩
      have hmin : ∀ a b : ℝ, min η η' ≤ a → 0 ≤ b → min η η' * b ≤ a * b :=
        fun a b ha hb => mul_le_mul_of_nonneg_right ha hb
      rcases hs with hs | hs
      · exact h₁ s hs s' hss (hsr.trans (by gcongr; exact min_le_left _ _)) u f hu huK
          (fun x hx => (huδ x hx).trans (min_le_left _ _)) hf hf0 fun x hx =>
          (hfu x hx).trans (by gcongr; exact min_le_left _ _)
      · exact h₂ s hs s' hss (hsr.trans (by gcongr; exact min_le_right _ _)) u f hu huK
          (fun x hx => (huδ x hx).trans (min_le_right _ _)) hf hf0 fun x hx =>
          (hfu x hx).trans (by gcongr; exact min_le_right _ _)
    · intro c₀ hc₀
      obtain ⟨r, hr, δ, hδ, η, hη, h'⟩ := h.exists_lift_step (μ := μ) hK hc hpos (lam := c₀)
        (abs_lt.2 ⟨hlo.trans_le hc₀.1, hc₀.2.trans_lt hhi⟩)
      exact ⟨Metric.ball c₀ r, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr), r, hr, δ,
        hδ, η, hη, fun s hs s' => h' s s' (by simpa [Real.dist_eq] using hs)⟩
  obtain ⟨δ₂, hδ₂, η₂, hη₂, C, -, hest⟩ := h.exists_collar_estimate_of_integrableOn (μ := μ) hK hc
    hpos (lam := hi) (abs_lt.2 ⟨hlo.trans_le hle, hhi⟩)
  refine ⟨min (min δ₁ δ₂) 1, by positivity, min η₁ η₂, lt_min hη₁ hη₂,
    fun u f hu huK huδ hf hf0 hfu iN iQ => ?_⟩
  set S := {x : E | 0 < t x}
  have hSo : IsOpen S := isOpen_lt continuous_const t.continuous
  have hf1 : ∀ x ∈ S, 1 < t x → ‖f x‖ ^ 2 = 0 := fun x _ h1 => by
    simp [hf0 x fun hx => not_le.2 h1 ((huδ x hx).trans (min_le_right _ _))]
  have iQ' : ∀ s, s ≤ hi → IntegrableOn (fun x => t x ^ (-2 * s + 1) * ‖f x‖ ^ 2) S μ :=
    fun s hs => integrableOn_weight_mono hSo.measurableSet (fun x hx => hx)
      (continuousOn_of_forall_continuousAt fun x hx => (hf x hx).norm.pow 2)
      (fun x _ => sq_nonneg _) hf1 (by linarith) iQ
  have hup : ∀ k : ℕ, IntegrableOn
      (fun x => t x ^ (-2 * min (lo + k * r) hi - 1) * ‖u x‖ ^ 2) S μ := by
    intro k
    induction k with
    | zero => simpa [min_eq_left hle] using iN
    | succ k ih =>
      have hk : (0 : ℝ) ≤ k * r := by positivity
      refine hstep _ ⟨le_min (by linarith) hle, min_le_right _ _⟩ _ ?_ ?_ u f hu huK
        (fun x hx => (huδ x hx).trans ((min_le_left _ _).trans (min_le_left _ _))) hf hf0
        (fun x hx => (hfu x hx).trans (by gcongr; exact min_le_left _ _)) ih
        (iQ' _ (min_le_right _ _))
      · exact min_le_min (by push_cast; nlinarith) le_rfl
      · rw [← min_add_add_right]
        exact min_le_min (by push_cast; linarith) (by linarith)
  obtain ⟨k, hk⟩ := exists_nat_gt ((hi - lo) / r)
  have hfin : IntegrableOn (fun x => t x ^ (-2 * hi - 1) * ‖u x‖ ^ 2) S μ := by
    have := hup k
    rwa [min_eq_right] at this
    rw [div_lt_iff₀ hr] at hk
    linarith
  exact ⟨hfin, (hest u f hu huK
    (fun x hx => (huδ x hx).trans ((min_le_left _ _).trans (min_le_right _ _))) hf hf0
    (fun x hx => (hfu x hx).trans (by gcongr; exact min_le_right _ _)) hfin iQ).1⟩

/-- **The gain at a pole.**  For exponents `lo ≤ hi` of absolute value below `m` let `u` solve
`P u + R u = g` on an open set, with a remainder `R = O(t ^ (ε - 1))`.  If on compact parts the norm
of `u` at `lo` and those of `u` and `g` at `hi`, with one power of `t` more, are finite, then so are
there the norms of `u` and of its first derivatives at `hi`. -/
theorem integrableOn_pole_gain (h : PoleData t e v A a G m) {lo hi : ℝ} (hlo : -m < lo)
    (hhi : hi < m) (hle : lo ≤ hi) {W : Set E} (hW : IsOpen W) {c : ℝ} (hc : 0 < c)
    (hpos : ∀ x ∈ W, ∀ p : ι → F, c * ∑ i, ‖p i‖ ^ 2 ≤ ∑ i, ∑ j, G i j x * ⟪p i, p j⟫)
    {R : E → F →L[ℝ] F} {ε C₀ : ℝ} (hε : 0 < ε)
    (hRb : ∀ x ∈ W, 0 < t x → ‖R x‖ ≤ C₀ * t x ^ (ε - 1)) {u g : E → F}
    (hu : ∀ x ∈ W, 0 < t x → ContDiffAt ℝ 2 u x) (hg : ∀ x ∈ W, 0 < t x → ContinuousAt g x)
    (heq : ∀ x ∈ W, 0 < t x → poleSystem t e v A a u x + R x (u x) = g x)
    (iu : ∀ K, IsCompact K → K ⊆ W →
      IntegrableOn (fun x => t x ^ (-2 * lo - 1) * ‖u x‖ ^ 2) (K ∩ {x | 0 < t x}) μ)
    (iu' : ∀ K, IsCompact K → K ⊆ W →
      IntegrableOn (fun x => t x ^ (-2 * hi + 1) * ‖u x‖ ^ 2) (K ∩ {x | 0 < t x}) μ)
    (ig : ∀ K, IsCompact K → K ⊆ W →
      IntegrableOn (fun x => t x ^ (-2 * hi + 1) * ‖g x‖ ^ 2) (K ∩ {x | 0 < t x}) μ)
    {K : Set E} (hK : IsCompact K) (hKW : K ⊆ W) :
    IntegrableOn (fun x => t x ^ (-2 * hi - 1) * ‖u x‖ ^ 2) (K ∩ {x | 0 < t x}) μ ∧
      IntegrableOn (fun x => t x ^ (-2 * hi + 1) * (‖fderiv ℝ u x e‖ ^ 2 +
        ∑ i, ‖fderiv ℝ u x (v i)‖ ^ 2)) (K ∩ {x | 0 < t x}) μ := by
  obtain ⟨χ₀, hχ₀, hχ₀c, hχ₀W, hχ₀r, N₀, hN₀, hKN₀, hχ₀1⟩ := DiracSystem.exists_cutoff hK hW hKW
  set K' := tsupport χ₀
  have hK' : IsCompact K' := hχ₀c
  have hKK' : K ⊆ K' := fun x hx => subset_tsupport _ (by simp [hχ₀1 x (hKN₀ hx)])
  obtain ⟨δ, hδ, η, hη, hest⟩ := h.exists_lift (μ := μ) hK' hc (fun x hx => hpos x (hχ₀W hx))
    hlo hhi hle
  obtain ⟨δ₀, hδ₀, hsmall⟩ := exists_rpow_sub_one_le hε C₀ hη
  set δ₁ := min δ δ₀
  have hδ₁ : 0 < δ₁ := lt_min hδ hδ₀
  set χ : E → ℝ := fun x => χ₀ x * (1 - Real.smoothTransition (2 * t x / δ₁ - 1)) with hχ
  have hχc : ContDiff ℝ ∞ χ := hχ₀.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul t.contDiff).div_const _).sub contDiff_const)))
  have hχsub : tsupport χ ⊆ K' := tsupport_mul_subset_left
  have hχδ : ∀ x ∈ tsupport χ, t x ≤ δ₁ := fun x hx =>
    closure_minimal (fun y hy => le_of_lt <| not_le.1 fun h0 => Function.mem_support.1 hy (by
      have : 1 ≤ 2 * t y / δ₁ - 1 := by
        rw [le_sub_iff_add_le, le_div_iff₀ hδ₁]; linarith
      simp [hχ, Real.smoothTransition.one_of_one_le this]))
      (isClosed_le t.continuous continuous_const) hx
  have hχr : ∀ x, |χ x| ≤ 1 := fun x => by
    have h1 := Real.smoothTransition.nonneg (2 * t x / δ₁ - 1)
    have h2 := Real.smoothTransition.le_one (2 * t x / δ₁ - 1)
    simp only [hχ, abs_mul]
    refine mul_le_one₀ (abs_le.2 ⟨?_, (hχ₀r x).2⟩) (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;>
      linarith [(hχ₀r x).1]
  have hχd : ∀ z, Continuous fun x => fderiv ℝ χ x z := fun z =>
    (hχc.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨M, hM⟩ := hK'.exists_bound_of_continuousOn ((hχd e).abs.add
    (continuous_finsetSum _ fun i _ =>
      (hχd (v i)).abs.mul (h.contDiff_symbol i).continuous.norm)).continuousOn
  set S := {x : E | 0 < t x}
  have hSo : IsOpen S := isOpen_lt continuous_const t.continuous
  have cw : ∀ r : ℝ, ∀ x ∈ S, ContinuousAt (fun y => t y ^ r) x := fun r x hx =>
    (hasFDerivAt_weight t r hx).continuousAt
  set w : E → F := fun x => χ x • u x with hw
  set f₁ : E → F := fun x => χ x • g x +
    (fderiv ℝ χ x e • u x + ∑ i, fderiv ℝ χ x (v i) • a i x (u x)) with hf₁
  set f : E → F := S.indicator f₁ with hf
  have hf0χ : ∀ x ∉ tsupport χ, f₁ x = 0 := fun x hx => by
    simp [hf₁, image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx]
  have hwχ : tsupport w ⊆ tsupport χ := tsupport_smul_subset_left χ u
  have hw2 : ∀ x, 0 < t x → ContDiffAt ℝ 2 w x := fun x hx => by
    by_cases hxK : x ∈ tsupport χ
    · exact (hχc.of_le (by exact WithTop.coe_le_coe.2 le_top)).contDiffAt.smul
        (hu x (hχ₀W (hχsub hxK)) hx)
    · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hxK] with y hy
      simp [hw, image_eq_zero_of_notMem_tsupport hy]
  have hfc : ∀ x, 0 < t x → ContinuousAt f x := fun x hx => by
    refine ContinuousAt.congr ?_ ((eqOn_indicator (f := f₁)).eventuallyEq_of_mem
      (hSo.mem_nhds hx)).symm
    by_cases hxK : x ∈ tsupport χ
    · have hxu := (hu x (hχ₀W (hχsub hxK)) hx).continuousAt
      exact (hχc.continuous.continuousAt.smul (hg x (hχ₀W (hχsub hxK)) hx)).add
        (((hχd e).continuousAt.smul hxu).add (tendsto_finsetSum _ fun i _ =>
          (hχd (v i)).continuousAt.smul
            ((h.contDiff_symbol i).continuous.continuousAt.clm_apply hxu)))
    · refine (continuousAt_const (y := (0 : F))).congr ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hxK] with y hy
      exact (hf0χ y hy).symm
  have hfw : ∀ x, 0 < t x → f x = poleSystem t e v A a w x + R x (w x) := fun x hx => by
    rw [hf, indicator_of_mem (show x ∈ S from hx)]
    by_cases hxK : x ∈ tsupport χ
    · have d := (hχc.differentiable (by simp) x).hasFDerivAt.smul
        ((hu x (hχ₀W (hχsub hxK)) hx).differentiableAt two_ne_zero).hasFDerivAt
      simp only [hf₁, poleSystem, hw, ← heq x (hχ₀W (hχsub hxK)) hx]
      rw [show fderiv ℝ (fun y => χ y • u y) x = _ from d.fderiv]
      simp [smul_add, Finset.smul_sum, smul_comm (t x)⁻¹, Finset.sum_add_distrib]
      abel
    · rw [hf0χ x hxK, poleSystem_eq_zero fun h' => hxK (hwχ h'),
        image_eq_zero_of_notMem_tsupport fun h' => hxK (hwχ h'), map_zero, add_zero]
  have hf0w : ∀ x ∉ tsupport w, f x = 0 := fun x hx => by
    by_cases hxS : x ∈ S
    · rw [hfw x hxS, poleSystem_eq_zero hx, image_eq_zero_of_notMem_tsupport hx, map_zero,
        add_zero]
    · exact indicator_of_notMem hxS _
  have hfsmall : ∀ x, 0 < t x →
      ‖f x - poleSystem t e v A a w x‖ ≤ η * (t x)⁻¹ * ‖w x‖ := fun x hx => by
    rw [hfw x hx, add_sub_cancel_left]
    by_cases hxK : x ∈ tsupport χ
    · refine (R x).le_of_opNorm_le ((hRb x (hχ₀W (hχsub hxK)) hx).trans ?_) _
      exact hsmall _ hx ((hχδ x hxK).trans (min_le_right _ _))
    · simp [hw, image_eq_zero_of_notMem_tsupport hxK]
  have hK'S : MeasurableSet (K' ∩ S) := hK'.measurableSet.inter hSo.measurableSet
  have hsub : ∀ x ∈ S \ (K' ∩ S), x ∉ tsupport χ := fun x hx hxK => hx.2 ⟨hχsub hxK, hx.1⟩
  have iw : IntegrableOn (fun x => t x ^ (-2 * lo - 1) * ‖w x‖ ^ 2) S μ := by
    refine IntegrableOn.of_forall_sdiff_eq_zero (s := K' ∩ S) ?_ hSo.measurableSet fun x hx => by
      simp [hw, image_eq_zero_of_notMem_tsupport (hsub x hx)]
    refine Integrable.mono' (iu K' hK' hχ₀W) ((continuousOn_of_forall_continuousAt fun x hx =>
      (cw _ x hx.2).mul ((hw2 x hx.2).continuousAt.norm.pow 2)).aestronglyMeasurable hK'S)
        ((ae_restrict_mem hK'S).mono fun x hx => ?_)
    have h0 := (Real.rpow_pos_of_pos (show 0 < t x from hx.2) (-2 * lo - 1)).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (sq_nonneg _)), norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (hχr x)) 2) h0
  have iF : IntegrableOn (fun x => t x ^ (-2 * hi + 1) * ‖f x‖ ^ 2) S μ := by
    refine IntegrableOn.of_forall_sdiff_eq_zero (s := K' ∩ S) ?_ hSo.measurableSet fun x hx => by
      simp [hf, indicator_of_mem hx.1, hf0χ x (hsub x hx)]
    refine Integrable.mono' (((ig K' hK' hχ₀W).const_mul 2).add
      ((iu' K' hK' hχ₀W).const_mul (2 * M ^ 2)))
      ((continuousOn_of_forall_continuousAt fun x hx =>
        (cw _ x hx.2).mul ((hfc x hx.2).norm.pow 2)).aestronglyMeasurable hK'S)
      ((ae_restrict_mem hK'S).mono fun x hx => ?_)
    have h0 := (Real.rpow_pos_of_pos (show 0 < t x from hx.2) (-2 * hi + 1)).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (sq_nonneg _)), Pi.add_apply]
    have hb : ‖f x‖ ≤ ‖g x‖ + M * ‖u x‖ := by
      rw [hf, indicator_of_mem hx.2]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχr x)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (show |fderiv ℝ χ x e| + ∑ i, |fderiv ℝ χ x (v i)| * ‖a i x‖ ≤ M from
          (le_abs_self _).trans (hM x hx.1)) (norm_nonneg _))
      refine (norm_add_le _ _).trans ?_
      simp only [add_mul, Finset.sum_mul, norm_smul, Real.norm_eq_abs]
      refine add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
      rw [norm_smul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((a i x).le_opNorm _) (abs_nonneg _)
    calc t x ^ (-2 * hi + 1) * ‖f x‖ ^ 2 ≤
          t x ^ (-2 * hi + 1) * (2 * (‖g x‖ ^ 2 + (M * ‖u x‖) ^ 2)) :=
          mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hb 2).trans add_sq_le) h0
      _ = _ := by ring
  obtain ⟨i1, i2⟩ := hest w f hw2 (hwχ.trans hχsub)
    (fun x hx => (hχδ x (hwχ hx)).trans (min_le_left _ _)) hfc hf0w hfsmall iw iF
  have hKS : MeasurableSet (K ∩ S) := hK.measurableSet.inter hSo.measurableSet
  have hnear : ∀ x ∈ K, t x < δ₁ / 2 → w =ᶠ[𝓝 x] u := fun x hx hxt => by
    filter_upwards [hN₀.mem_nhds (hKN₀ hx), (isOpen_lt t.continuous continuous_const).mem_nhds hxt]
      with y hy hyt
    have : 2 * t y / δ₁ - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_iff₀ hδ₁]; linarith [show t y < δ₁ / 2 from hyt]
    simp [hw, hχ, hχ₀1 y hy, Real.smoothTransition.zero_of_nonpos this]
  -- both densities near the edge are those of `w`, and the rest is compact in `t > 0`
  have split : ∀ P Q : E → ℝ, (∀ x ∈ K, 0 < t x → ContinuousAt P x) →
      (∀ x ∈ K ∩ S, t x < δ₁ / 2 → P x = Q x) → IntegrableOn Q S μ →
      IntegrableOn P (K ∩ S) μ := by
    intro P Q hP hPQ hQ
    have hcover : K ∩ S ⊆ (K ∩ S ∩ {x | t x < δ₁ / 2}) ∪ (K ∩ {x | δ₁ / 2 ≤ t x}) := fun x hx =>
      (lt_or_ge (t x) (δ₁ / 2)).imp (fun h' => ⟨hx, h'⟩) fun h' => ⟨hx.1, h'⟩
    refine IntegrableOn.mono_set (IntegrableOn.union ?_ ?_) hcover
    · exact ((hQ.mono_set inter_subset_right).mono_set inter_subset_left).congr_fun
        (fun x hx => (hPQ x hx.1 hx.2).symm)
        (hKS.inter (isOpen_lt t.continuous continuous_const).measurableSet)
    · exact (continuousOn_of_forall_continuousAt fun x hx =>
        hP x hx.1 ((half_pos hδ₁).trans_le hx.2)).integrableOn_compact
          (hK.inter_right (isClosed_le continuous_const t.continuous))
  refine ⟨split _ _ (fun x hx hx' => (cw _ x hx').mul
    ((hu x (hKW hx) hx').continuousAt.norm.pow 2)) (fun x hx hlt => ?_) i1,
    split _ _ (fun x hx hx' => ?_) (fun x hx hlt => ?_) i2⟩
  · rw [(hnear x hx.1 hlt).eq_of_nhds]
  · have hd : ∀ z, ContinuousAt (fun y => ‖fderiv ℝ u y z‖ ^ 2) x := fun z =>
      ((((hu x (hKW hx) hx').fderiv_right (m := 1) le_rfl).continuousAt).clm_apply
        continuousAt_const).norm.pow 2
    exact (cw _ x hx').mul ((hd e).add (tendsto_finsetSum _ fun i _ => hd (v i)))
  · rw [(hnear x hx.1 hlt).fderiv_eq]

/-- **Regularity at a pole.**  For `m > 1 / 2` let `u` solve `P u + R u = g` on an open set, with a
remainder `R = O(t ^ (ε - 1))` and `u`, `g` square integrable on compact parts.  Then so are
`t⁻¹ u` and the first derivatives of `u`. -/
theorem integrableOn_pole_regularity (h : PoleData t e v A a G m) (hm : 1 / 2 < m) {W : Set E}
    (hW : IsOpen W) {c : ℝ} (hc : 0 < c)
    (hpos : ∀ x ∈ W, ∀ p : ι → F, c * ∑ i, ‖p i‖ ^ 2 ≤ ∑ i, ∑ j, G i j x * ⟪p i, p j⟫)
    {R : E → F →L[ℝ] F} {ε C₀ : ℝ} (hε : 0 < ε)
    (hRb : ∀ x ∈ W, 0 < t x → ‖R x‖ ≤ C₀ * t x ^ (ε - 1)) {u g : E → F}
    (hu : ∀ x ∈ W, 0 < t x → ContDiffAt ℝ 2 u x) (hg : ∀ x ∈ W, 0 < t x → ContinuousAt g x)
    (heq : ∀ x ∈ W, 0 < t x → poleSystem t e v A a u x + R x (u x) = g x)
    (iu : ∀ K, IsCompact K → K ⊆ W → IntegrableOn (fun x => ‖u x‖ ^ 2) (K ∩ {x | 0 < t x}) μ)
    (ig : ∀ K, IsCompact K → K ⊆ W → IntegrableOn (fun x => ‖g x‖ ^ 2) (K ∩ {x | 0 < t x}) μ)
    {K : Set E} (hK : IsCompact K) (hKW : K ⊆ W) :
    IntegrableOn (fun x => (t x ^ 2)⁻¹ * ‖u x‖ ^ 2) (K ∩ {x | 0 < t x}) μ ∧
      IntegrableOn (fun x => ‖fderiv ℝ u x e‖ ^ 2 + ∑ i, ‖fderiv ℝ u x (v i)‖ ^ 2)
        (K ∩ {x | 0 < t x}) μ := by
  have e0 : -2 * (-(1 / 2 : ℝ)) - 1 = 0 := by norm_num
  have e1 : -2 * (1 / 2 : ℝ) + 1 = 0 := by norm_num
  have key := h.integrableOn_pole_gain (μ := μ) (lo := -(1 / 2)) (hi := 1 / 2) (by linarith) hm
    (by norm_num) hW hc hpos hε hRb hu hg heq (by simpa only [e0, Real.rpow_zero, one_mul] using iu)
    (by simpa only [e1, Real.rpow_zero, one_mul] using iu)
    (by simpa only [e1, Real.rpow_zero, one_mul] using ig) hK hKW
  simp only [e1, Real.rpow_zero, one_mul] at key
  refine ⟨key.1.congr_fun (fun x hx => ?_) (hK.measurableSet.inter
    (isOpen_lt continuous_const t.continuous).measurableSet), key.2⟩
  rw [← Real.rpow_natCast, ← Real.rpow_neg hx.2.le]
  norm_num

end PoleData

end NahmPole

end
