/-
Smooth curves close to a continuously differentiable curve, with prescribed values.
-/
import Canon.Lemmas.Manifold.SmoothRetraction
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smoothing curves with prescribed values

A continuously differentiable curve on the unit interval, in a Euclidean space or in a closed
manifold read through an embedding, is the limit of smooth curves that have its values at both
ends and at the middle, the convergence being uniform for the curves and their derivatives.  The
convergence is written as continuous convergence at every parameter, which passes through
compositions with continuous maps.

## Main results

* `Canon.exists_contDiff_seq_interpolating`: smoothing in a normed space.
* `Canon.exists_contMDiff_seq_interpolating`: smoothing in a closed manifold.
* `Canon.tendsto_slope_of_tendsto_deriv`: secants converge to the derivative of the limit.
-/

open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace Canon

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A property that holds near every point of a compact set for late indices holds on the whole
set for late indices. -/
theorem _root_.IsCompact.eventually_forall_of_forall_prod {α Y : Type*} [TopologicalSpace Y]
    {l : Filter α} {K : Set Y} (hK : IsCompact K) {P : α → Y → Prop}
    (hP : ∀ y ∈ K, ∀ᶠ z : α × Y in l ×ˢ 𝓝 y, P z.1 z.2) :
    ∀ᶠ x in l, ∀ y ∈ K, P x y := by
  simp only [← eventually_iSup, ← hK.prod_nhdsSet_eq_biSup] at hP
  exact hP.curry.mono fun _ h => h.self_of_nhdsSet

/-- A continuous function on the line is a uniform limit of smooth ones. -/
theorem exists_contDiff_seq_approx [FiniteDimensional ℝ F] {g : ℝ → F} (hg : Continuous g) :
    ∃ h : ℕ → ℝ → F, (∀ n, ContDiff ℝ ∞ (h n)) ∧
      ∀ n s, dist (h n s) (g s) < 1 / ((n : ℝ) + 1) := by
  have key : ∀ n : ℕ, ∃ h : ℝ → F, ContDiff ℝ ∞ h ∧ ∀ s, dist (h s) (g s) < 1 / ((n : ℝ) + 1) :=
    fun n => by
    obtain ⟨h, hh, hd, -⟩ := hg.exists_contDiff_approx (⊤ : ℕ∞)
      (continuous_const (y := 1 / ((n : ℝ) + 1))) fun _ => by positivity
    exact ⟨h, hh, hd⟩
  choose h hh hd using key
  exact ⟨h, hh, hd⟩

/-- A curve with continuous derivative on the unit interval extends to one on the line and is the
limit of smooth curves with its values at `0`, `1 / 2` and `1`, with convergence of derivatives. -/
theorem exists_contDiff_seq_interpolating [FiniteDimensional ℝ F] {f f' : ℝ → F}
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' s) (Icc 0 1) s)
    (hf' : ContinuousOn f' (Icc 0 1)) :
    ∃ (φ φ' : ℝ → F) (p : ℕ → ℝ → F), Continuous φ ∧ EqOn φ f (Icc 0 1) ∧
      EqOn φ' f' (Icc 0 1) ∧ (∀ n, ContDiff ℝ ∞ (p n)) ∧
      (∀ n, p n 0 = f 0 ∧ p n (1 / 2) = f (1 / 2) ∧ p n 1 = f 1) ∧
      (∀ s, Tendsto (fun q : ℕ × ℝ => p q.1 q.2) (atTop ×ˢ 𝓝 s) (𝓝 (φ s))) ∧
      ∀ s, Tendsto (fun q : ℕ × ℝ => deriv (p q.1) q.2) (atTop ×ˢ 𝓝 s) (𝓝 (φ' s)) := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  set φ' : ℝ → F := IccExtend (zero_le_one' ℝ) ((Icc (0 : ℝ) 1).domRestrict f') with hφ'def
  have hφ'c : Continuous φ' := (continuousOn_iff_continuous_domRestrict.1 hf').Icc_extend'
  have hφ'eq : EqOn φ' f' (Icc 0 1) := fun s hs => by
    rw [hφ'def, IccExtend_of_mem _ _ hs]
    rfl
  set φ : ℝ → F := fun x => f 0 + ∫ t in (0 : ℝ)..x, φ' t with hφdef
  have hφd : ∀ x, HasDerivAt φ (φ' x) x := fun x =>
    (intervalIntegral.integral_hasDerivAt_right (hφ'c.intervalIntegrable _ _)
      hφ'c.stronglyMeasurable.stronglyMeasurableAtFilter hφ'c.continuousAt).const_add (f 0)
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun x => (hφd x).continuousAt
  have hφeq : EqOn φ f (Icc 0 1) := by
    intro y hy
    refine eq_of_derivWithin_eq (fun x _ => (hφd x).differentiableAt.differentiableWithinAt)
      (fun x hx => (hf x hx).differentiableWithinAt) (fun x hx => ?_) (by simp [hφdef]) y hy
    have hu := uniqueDiffOn_Icc (zero_lt_one' ℝ) x (Ico_subset_Icc_self hx)
    rw [(hφd x).hasDerivWithinAt.derivWithin hu,
      (hf x (Ico_subset_Icc_self hx)).derivWithin hu, hφ'eq (Ico_subset_Icc_self hx)]
  obtain ⟨h, hh, hhd⟩ := exists_contDiff_seq_approx hφ'c
  set P : ℕ → ℝ → F := fun n x => f 0 + ∫ t in (0 : ℝ)..x, h n t with hPdef
  have hPd : ∀ n x, HasDerivAt (P n) (h n x) x := fun n x =>
    (intervalIntegral.integral_hasDerivAt_right ((hh n).continuous.intervalIntegrable _ _)
      (hh n).continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      (hh n).continuous.continuousAt).const_add (f 0)
  have hPs : ∀ n, ContDiff ℝ ∞ (P n) := fun n =>
    contDiff_infty_iff_deriv.2 ⟨fun x => (hPd n x).differentiableAt,
      by rw [show deriv (P n) = h n from funext fun x => (hPd n x).deriv]; exact hh n⟩
  have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hPb : ∀ n x, ‖P n x - φ x‖ ≤ 1 / ((n : ℝ) + 1) * |x| := fun n x => by
    rw [hPdef, hφdef]
    simp only [add_sub_add_left_eq_sub]
    rw [← intervalIntegral.integral_sub ((hh n).continuous.intervalIntegrable _ _)
      (hφ'c.intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1 / ((n : ℝ) + 1))
      fun t _ => ?_).trans_eq (by rw [sub_zero])
    rw [← dist_eq_norm]
    exact (hhd n t).le
  have hPt : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 (φ x)) := fun x => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => hPb n x) (by simpa using hε.mul_const |x|)
  -- the correction
  set a : ℕ → F := fun n => (4 : ℝ) • (f (1 / 2) - P n (1 / 2)) - (f 1 - P n 1) with hadef
  set b : ℕ → F := fun n => (2 : ℝ) • (f 1 - P n 1) - (4 : ℝ) • (f (1 / 2) - P n (1 / 2)) with hbdef
  have hh2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have ha : Tendsto a atTop (𝓝 0) := by
    have h₁ := ((hPt (1 / 2)).const_sub (f (1 / 2))).const_smul (4 : ℝ)
    have h₂ := (hPt 1).const_sub (f 1)
    rw [hφeq hh2, sub_self, smul_zero] at h₁
    rw [hφeq (right_mem_Icc.2 zero_le_one), sub_self] at h₂
    simpa [hadef] using h₁.sub h₂
  have hb : Tendsto b atTop (𝓝 0) := by
    have h₁ := ((hPt (1 / 2)).const_sub (f (1 / 2))).const_smul (4 : ℝ)
    have h₂ := ((hPt 1).const_sub (f 1)).const_smul (2 : ℝ)
    rw [hφeq hh2, sub_self, smul_zero] at h₁
    rw [hφeq (right_mem_Icc.2 zero_le_one), sub_self, smul_zero] at h₂
    simpa [hbdef] using h₂.sub h₁
  refine ⟨φ, φ', fun n x => P n x + x • a n + (x ^ 2) • b n, hφc, hφeq, hφ'eq, fun n => ?_,
    fun n => ⟨?_, ?_, ?_⟩, fun s => ?_, fun s => ?_⟩
  · exact ((hPs n).add (contDiff_id.smul contDiff_const)).add
      ((contDiff_id.pow 2).smul contDiff_const)
  · simp [hPdef]
  · simp only [hadef, hbdef]
    module
  · simp only [hadef, hbdef]
    module
  · have hz : Tendsto (fun q : ℕ × ℝ => P q.1 q.2 - φ q.2) (atTop ×ˢ 𝓝 s) (𝓝 0) := by
      refine squeeze_zero_norm (fun q => hPb q.1 q.2) ?_
      simpa using (hε.comp tendsto_fst).mul ((continuous_abs.tendsto s).comp tendsto_snd)
    have h₁ : Tendsto (fun q : ℕ × ℝ => q.2 • a q.1) (atTop ×ˢ 𝓝 s) (𝓝 0) := by
      simpa using (tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 s)).smul (ha.comp tendsto_fst)
    have h₂ : Tendsto (fun q : ℕ × ℝ => (q.2 ^ 2) • b q.1) (atTop ×ˢ 𝓝 s) (𝓝 0) := by
      simpa using ((tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 s)).pow 2).smul
        (hb.comp tendsto_fst)
    simpa using ((hz.add ((hφc.tendsto s).comp tendsto_snd)).add h₁).add h₂
  · have hd : ∀ n x, deriv (fun x => P n x + x • a n + (x ^ 2) • b n) x =
        h n x + a n + (2 * x) • b n := fun n x => by
      refine HasDerivAt.deriv ?_
      simpa using ((hPd n x).fun_add ((hasDerivAt_id x).smul_const (a n))).fun_add
        ((hasDerivAt_pow 2 x).smul_const (b n))
    simp only [hd]
    have hz : Tendsto (fun q : ℕ × ℝ => h q.1 q.2 - φ' q.2) (atTop ×ˢ 𝓝 s) (𝓝 0) := by
      refine squeeze_zero_norm (fun q => ?_) (hε.comp tendsto_fst)
      rw [← dist_eq_norm]
      exact (hhd q.1 q.2).le
    have h₂ : Tendsto (fun q : ℕ × ℝ => (2 * q.2) • b q.1) (atTop ×ˢ 𝓝 s) (𝓝 0) := by
      simpa using ((tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 s)).const_mul 2).smul
        (hb.comp tendsto_fst)
    simpa using ((hz.add ((hφ'c.tendsto s).comp tendsto_snd)).add (ha.comp tendsto_fst)).add h₂

/-- If differentiable curves and their derivatives converge continuously at a parameter of an
interval, their secants from it converge to the limit of the derivatives. -/
theorem tendsto_slope_of_tendsto_deriv {p : ℕ → ℝ → F} {s : ℝ} {v : F}
    (hp : ∀ n, Differentiable ℝ (p n))
    (h : Tendsto (fun q : ℕ × ℝ => deriv (p q.1) q.2) (atTop ×ˢ 𝓝 s) (𝓝 v)) :
    Tendsto (fun q : ℕ × ℝ => slope (p q.1) s q.2) (atTop ×ˢ 𝓝[≠] s) (𝓝 v) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN, δ, hδ, hδN⟩ : ∃ N : ℕ → Prop, (∀ᶠ n in atTop, N n) ∧ ∃ δ > (0 : ℝ),
      ∀ n, N n → ∀ x ∈ Metric.ball s δ, dist (deriv (p n) x) v ≤ ε / 2 := by
    obtain ⟨pn, hpn, ps, hps, hq⟩ :=
      eventually_prod_iff.1 ((Metric.tendsto_nhds.1 h) (ε / 2) (half_pos hε))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hps
    exact ⟨pn, hpn, δ, hδ, fun n hn x hx => (hq hn (hball x hx)).le⟩
  refine eventually_prod_iff.2 ⟨N, hN, fun x => x ∈ Metric.ball s δ ∧ x ≠ s,
    (eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds s hδ)).and
      self_mem_nhdsWithin, fun {n} hn {x} hx => ?_⟩
  have hd : ∀ y ∈ Metric.ball s δ, HasDerivWithinAt (fun y => p n y - y • v)
      (deriv (p n) y - v) (Metric.ball s δ) y := fun y _ => by
    simpa using ((hp n y).hasDerivAt.fun_sub ((hasDerivAt_id y).smul_const v)).hasDerivWithinAt
  have hmv := (convex_ball s δ).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun y hy => by rw [← dist_eq_norm]; exact hδN n hn y hy) (Metric.mem_ball_self hδ) hx.1
  have hne : x - s ≠ 0 := sub_ne_zero.2 hx.2
  have hdiff : p n x - x • v - (p n s - s • v) = (x - s) • (slope (p n) s x - v) := by
    rw [smul_sub, slope_def_module, smul_smul, mul_inv_cancel₀ hne, one_smul]
    module
  rw [hdiff, norm_smul, mul_comm (ε / 2)] at hmv
  rw [dist_eq_norm]
  exact (le_of_mul_le_mul_left hmv (norm_pos_iff.2 hne)).trans_lt (half_lt_self hε)

variable {d N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M]

omit [IsManifold (𝓡 d) ∞ M] in
/-- In a manifold with a smooth retraction of a neighbourhood in a Euclidean space, a curve with
continuous derivative on the unit interval is the limit, with the derivatives, of smooth curves
on the line with its values at `0`, `1 / 2` and `1`. -/
theorem exists_contMDiff_seq_interpolating {ι : M → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin N))} {r : EuclideanSpace ℝ (Fin N) → M}
    (hι : ContMDiff (𝓡 d) (𝓡 N) ∞ ι) (hU : IsOpen U) (hr : ContMDiffOn (𝓡 N) (𝓡 d) ∞ r U)
    (hmem : ∀ x, ι x ∈ U) (hinv : ∀ x, r (ι x) = x) {c : ℝ → M}
    {f' : ℝ → EuclideanSpace ℝ (Fin N)}
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (ι ∘ c) (f' s) (Icc 0 1) s)
    (hf' : ContinuousOn f' (Icc 0 1)) :
    ∃ γ : ℕ → ℝ → M, (∀ n, ContMDiff 𝓘(ℝ, ℝ) (𝓡 d) ∞ (γ n)) ∧
      (∀ n, γ n 0 = c 0 ∧ γ n (1 / 2) = c (1 / 2) ∧ γ n 1 = c 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun q : ℕ × ℝ => γ q.1 q.2) (atTop ×ˢ 𝓝 s) (𝓝 (c s))) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun q : ℕ × ℝ => deriv (ι ∘ γ q.1) q.2) (atTop ×ˢ 𝓝 s)
        (𝓝 (f' s)) := by
  obtain ⟨φ, φ', p, hφc, hφ, hφ', hp, hval, ht, htd⟩ := exists_contDiff_seq_interpolating hc hf'
  have hφU : ∀ s ∈ Icc (0 : ℝ) 1, φ s ∈ U := fun s hs => hφ hs ▸ hmem (c s)
  obtain ⟨δ, hδ, hδU⟩ : ∃ δ > (0 : ℝ), ∀ s ∈ Icc (-δ) (1 + δ), φ s ∈ U := by
    obtain ⟨δ, hδ, h⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_cthickening_subset_open
        (hU.preimage hφc) hφU
    refine ⟨δ, hδ, fun s hs => h ?_⟩
    refine Metric.mem_cthickening_of_dist_le s (max 0 (min s 1)) δ _ ?_ ?_
    · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
    · rw [Real.dist_eq, abs_le]
      rcases le_total s 0 with h0 | h0
      · rw [max_eq_left ((min_le_left _ _).trans h0)]
        constructor <;> linarith [hs.1]
      · rcases le_total s 1 with h1 | h1
        · rw [min_eq_left h1, max_eq_right h0, sub_self]
          constructor <;> linarith
        · rw [min_eq_right h1, max_eq_right zero_le_one]
          constructor <;> linarith [hs.2]
  -- from some index on the curves stay in the domain of the retraction
  have hev : ∀ᶠ n in atTop, ∀ s ∈ Icc (-δ) (1 + δ), p n s ∈ U := by
    exact isCompact_Icc.eventually_forall_of_forall_prod
      fun s hs => (ht s).eventually (hU.mem_nhds (hδU s hs))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
  -- a saturation of the parameter
  let χ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2 + δ / 2, 1 / 2 + δ, by linarith, by linarith⟩
  set σ : ℝ → ℝ := fun s => 1 / 2 + χ s * (s - 1 / 2) with hσdef
  have hσs : ContDiff ℝ ∞ σ :=
    contDiff_const.add (χ.contDiff.mul (contDiff_id.sub contDiff_const))
  have hσmem : ∀ s, σ s ∈ Icc (-δ) (1 + δ) := fun s => by
    by_cases hs : dist s (1 / 2) < χ.rOut
    · rw [Real.dist_eq, abs_lt] at hs
      have h0 := χ.nonneg (x := s)
      have h1 := χ.le_one (x := s)
      change -(1 / 2 + δ) < s - 1 / 2 ∧ s - 1 / 2 < 1 / 2 + δ at hs
      simp only [hσdef, mem_Icc]
      rcases le_total 0 (s - 1 / 2) with h | h
      · constructor <;> nlinarith
      · constructor <;> nlinarith
    · have : χ s = 0 := χ.zero_of_le_dist (not_lt.1 hs)
      simp only [hσdef, this, zero_mul, add_zero, mem_Icc]
      constructor <;> linarith
  have hσid : ∀ s ∈ Icc (0 : ℝ) 1, σ =ᶠ[𝓝 s] id := fun s hs => by
    have : Metric.ball (1 / 2 : ℝ) χ.rIn ∈ 𝓝 s := by
      refine Metric.isOpen_ball.mem_nhds ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      change -(1 / 2 + δ / 2) < s - 1 / 2 ∧ s - 1 / 2 < 1 / 2 + δ / 2
      constructor <;> linarith [hs.1, hs.2]
    filter_upwards [this] with x hx
    simp [hσdef, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)]
  refine ⟨fun n => r ∘ p (n + n₀) ∘ σ, fun n => ?_, fun n => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · exact hr.comp_contMDiff ((hp _).comp hσs).contMDiff fun s =>
      hn₀ _ (Nat.le_add_left _ _) _ (hσmem s)
  · obtain ⟨h0, hhalf, h1⟩ := hval (n + n₀)
    have hmid : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    simp only [Function.comp_apply, (hσid 0 (left_mem_Icc.2 zero_le_one)).eq_of_nhds,
      (hσid _ hmid).eq_of_nhds, (hσid 1 (right_mem_Icc.2 zero_le_one)).eq_of_nhds, id_eq, h0,
      hhalf, h1, hinv, and_self]
  · have hsh : Tendsto (fun q : ℕ × ℝ => (q.1 + n₀, σ q.2)) (atTop ×ˢ 𝓝 s) (atTop ×ˢ 𝓝 s) :=
      ((tendsto_add_atTop_nat n₀).comp tendsto_fst).prodMk
        (((hσid s hs).eq_of_nhds ▸ hσs.continuous.tendsto s).comp tendsto_snd)
    have := ((hr.contMDiffAt (hU.mem_nhds (hφU s hs))).continuousAt.tendsto).comp
      ((ht s).comp hsh)
    rw [hφ hs] at this
    simpa [Function.comp_def, hinv] using this
  · -- derivatives
    have hR : ContDiffOn ℝ ∞ (ι ∘ r) U := contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn hr)
    have hlim : fderiv ℝ (ι ∘ r) (φ s) (φ' s) = f' s := by
      have hd : HasDerivWithinAt ((ι ∘ r) ∘ (ι ∘ c)) (fderiv ℝ (ι ∘ r) (φ s) (f' s)) (Icc 0 1) s :=
        HasFDerivAt.comp_hasDerivWithinAt s (hφ hs ▸
          ((hR.contDiffAt (hU.mem_nhds (hφU s hs))).differentiableAt (by simp)).hasFDerivAt)
          (hc s hs)
      have he : (ι ∘ r) ∘ (ι ∘ c) = ι ∘ c := funext fun x => by simp [hinv]
      rw [he] at hd
      rw [hφ' hs]
      exact (uniqueDiffOn_Icc (zero_lt_one' ℝ) s hs).eq_deriv _ hd (hc s hs)
    have hcont : ContinuousAt (fun z : _ × EuclideanSpace ℝ (Fin N) =>
        fderiv ℝ (ι ∘ r) z.1 z.2) (φ s, φ' s) :=
      ContinuousAt.clm_apply (g := Prod.snd)
        (ContinuousAt.comp (f := Prod.fst) (x := (φ s, φ' s))
          ((hR.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt
            (hU.mem_nhds (hφU s hs))) continuousAt_fst) continuousAt_snd
    have hsh : Tendsto (fun q : ℕ × ℝ => (q.1 + n₀, q.2)) (atTop ×ˢ 𝓝 s) (atTop ×ˢ 𝓝 s) :=
      ((tendsto_add_atTop_nat n₀).comp tendsto_fst).prodMk tendsto_snd
    have hmain := hcont.tendsto.comp (((ht s).comp hsh).prodMk_nhds ((htd s).comp hsh))
    rw [hlim] at hmain
    refine hmain.congr' ?_
    have hev' : ∀ᶠ q : ℕ × ℝ in atTop ×ˢ 𝓝 s, σ =ᶠ[𝓝 q.2] id ∧ q.2 ∈ Ioo (-δ) (1 + δ) := by
      have h₁ := eventually_eventually_nhds.2 (hσid s hs)
      have h₂ : Ioo (-δ) (1 + δ) ∈ 𝓝 s :=
        Ioo_mem_nhds (by linarith [hs.1]) (by linarith [hs.2])
      exact (h₁.and h₂).prod_inr _
    filter_upwards [hev'] with q hq
    simp only [Function.comp_def]
    have he : (fun x => ι (r (p (q.1 + n₀) (σ x)))) =ᶠ[𝓝 q.2]
        fun x => (ι ∘ r) (p (q.1 + n₀) x) := by
      filter_upwards [hq.1] with x hx
      simp [hx]
    rw [he.deriv_eq]
    exact (((hR.contDiffAt (hU.mem_nhds (hn₀ _ (Nat.le_add_left _ _) _
      (Ioo_subset_Icc_self hq.2)))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q.2
        (((hp _).differentiable (by simp)) q.2).hasDerivAt).deriv.symm

end Canon

end
