import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CurveIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Height
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Corners of two crossing curves

Where two transverse curves cross, a chart has them as its axes. The rounded corner joins the
positive half axes by a smooth path which follows them away from a small square.

## Main results

* `Canon.corner`, with `Canon.corner_injective`;
* `Canon.exists_cornerChart`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

/-- The ramp `τ ↦ τ · smoothTransition τ`: zero below `0`, the identity above `1`. -/
def ramp (τ : ℝ) : ℝ := τ * Real.smoothTransition τ

/-- The ramp is smooth. -/
lemma contDiff_ramp : ContDiff ℝ ∞ ramp := contDiff_id.mul Real.smoothTransition.contDiff

/-- The ramp vanishes below zero. -/
lemma ramp_of_nonpos {τ : ℝ} (h : τ ≤ 0) : ramp τ = 0 := by
  simp [ramp, Real.smoothTransition.zero_of_nonpos h]

/-- The ramp is the identity above one. -/
lemma ramp_of_one_le {τ : ℝ} (h : 1 ≤ τ) : ramp τ = τ := by
  simp [ramp, Real.smoothTransition.one_of_one_le h]

/-- The ramp is not negative. -/
lemma ramp_nonneg (τ : ℝ) : 0 ≤ ramp τ := by
  rcases le_total τ 0 with h | h
  · rw [ramp_of_nonpos h]
  · exact mul_nonneg h (Real.smoothTransition.nonneg τ)

/-- The ramp lies below the positive part. -/
lemma ramp_le (τ : ℝ) : ramp τ ≤ |τ| := by
  rcases le_total τ 0 with h | h
  · rw [ramp_of_nonpos h]; exact abs_nonneg τ
  · rw [abs_of_nonneg h]; exact mul_le_of_le_one_right h (Real.smoothTransition.le_one τ)

/-- The ramp is positive above zero. -/
lemma ramp_pos {τ : ℝ} (h : 0 < τ) : 0 < ramp τ :=
  mul_pos h (Real.smoothTransition.pos_of_pos h)

/-- The slope of the ramp is positive above zero. -/
lemma deriv_ramp_pos {τ : ℝ} (h : 0 < τ) : 0 < deriv ramp τ := by
  have hd : HasDerivAt ramp (1 * Real.smoothTransition τ + τ * deriv Real.smoothTransition τ) τ :=
    (hasDerivAt_id' τ).mul
      (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) τ).hasDerivAt)
  rw [hd.deriv, one_mul]
  have := Real.smoothTransition.pos_of_pos h
  have := mul_nonneg h.le (Real.smoothTransition.monotone.deriv_nonneg (x := τ))
  linarith

/-- The ramp increases strictly above zero. -/
lemma strictMonoOn_ramp : StrictMonoOn ramp (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) contDiff_ramp.continuous.continuousOn fun τ hτ => by
    rw [interior_Ici] at hτ
    exact deriv_ramp_pos hτ

/-- The rounded corner of size `ε` between the positive half axes. -/
def corner (ε t : ℝ) : ℝ × ℝ := (ε * ramp (1 + t / ε), ε * ramp (1 - t / ε))

variable {ε t : ℝ}

/-- The corner is smooth. -/
lemma contDiff_corner (ε : ℝ) : ContDiff ℝ ∞ (corner ε) :=
  (contDiff_const.mul (contDiff_ramp.comp (contDiff_const.add (contDiff_id.div_const ε)))).prodMk
    (contDiff_const.mul (contDiff_ramp.comp (contDiff_const.sub (contDiff_id.div_const ε))))

/-- After the corner the path follows the first axis. -/
lemma corner_of_le (hε : 0 < ε) (h : ε ≤ t) : corner ε t = (ε + t, 0) := by
  have h1 : 1 ≤ t / ε := (one_le_div hε).2 h
  rw [corner, ramp_of_one_le (by linarith), ramp_of_nonpos (by linarith)]
  ext
  · field_simp
  · simp

/-- Before the corner the path follows the second axis. -/
lemma corner_of_ge (hε : 0 < ε) (h : t ≤ -ε) : corner ε t = (0, ε - t) := by
  have h1 : t / ε ≤ -1 := by rw [div_le_iff₀ hε]; linarith
  rw [corner, ramp_of_nonpos (τ := 1 + t / ε) (by linarith), ramp_of_one_le (by linarith)]
  ext
  · simp
  · field_simp

/-- Inside the corner both variables are positive. -/
lemma corner_pos (hε : 0 < ε) (h : |t| < ε) : 0 < (corner ε t).1 ∧ 0 < (corner ε t).2 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (show |t / ε| < 1 by
    rw [abs_div, abs_of_pos hε, div_lt_one hε]; exact h)
  exact ⟨mul_pos hε (ramp_pos (by linarith)), mul_pos hε (ramp_pos (by linarith))⟩

/-- The corner stays in the positive quadrant. -/
lemma corner_nonneg (hε : 0 < ε) (t : ℝ) : 0 ≤ (corner ε t).1 ∧ 0 ≤ (corner ε t).2 :=
  ⟨mul_nonneg hε.le (ramp_nonneg _), mul_nonneg hε.le (ramp_nonneg _)⟩

/-- The corner stays within distance `ε + |t|` of the origin. -/
lemma norm_corner_le (hε : 0 < ε) (t : ℝ) : ‖corner ε t‖ ≤ ε + |t| := by
  have hle : ∀ τ : ℝ, |τ| ≤ |t| / ε → ε * ramp (1 + τ) ≤ ε + |t| := fun τ hτ => by
    calc ε * ramp (1 + τ) ≤ ε * (1 + |t| / ε) := by
          gcongr
          exact (ramp_le _).trans ((abs_add_le _ _).trans (by rw [abs_one]; linarith))
      _ = ε + |t| := by field_simp
  obtain ⟨h1, h2⟩ := corner_nonneg hε t
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg h2]
  refine max_le (hle _ (by rw [abs_div, abs_of_pos hε])) ?_
  change ε * ramp (1 - t / ε) ≤ _
  rw [sub_eq_add_neg]
  exact hle _ (by rw [abs_neg, abs_div, abs_of_pos hε])

/-- The corner is injective. -/
lemma corner_injective (hε : 0 < ε) : Injective (corner ε) := by
  intro t s h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  have h₁' := mul_left_cancel₀ hε.ne' h₁
  have h₂' := mul_left_cancel₀ hε.ne' h₂
  rcases le_total 0 (1 + t / ε) with ht | ht <;> rcases le_total 0 (1 + s / ε) with hs | hs
  · have := strictMonoOn_ramp.injOn ht hs h₁'
    field_simp at this
    linarith
  · rw [ramp_of_nonpos hs] at h₁'
    have : 1 + t / ε = 0 := by
      by_contra hne
      exact absurd h₁' (ramp_pos (lt_of_le_of_ne ht (Ne.symm hne))).ne'
    have := strictMonoOn_ramp.injOn (show (1 - t / ε) ∈ Ici (0 : ℝ) from by
      change (0 : ℝ) ≤ _; linarith) (show (1 - s / ε) ∈ Ici (0 : ℝ) from by
      change (0 : ℝ) ≤ _; linarith) h₂'
    field_simp at this
    linarith
  · rw [ramp_of_nonpos ht] at h₁'
    have : 1 + s / ε = 0 := by
      by_contra hne
      exact absurd h₁'.symm (ramp_pos (lt_of_le_of_ne hs (Ne.symm hne))).ne'
    have := strictMonoOn_ramp.injOn (show (1 - t / ε) ∈ Ici (0 : ℝ) from by
      change (0 : ℝ) ≤ _; linarith) (show (1 - s / ε) ∈ Ici (0 : ℝ) from by
      change (0 : ℝ) ≤ _; linarith) h₂'
    field_simp at this
    linarith
  · have := strictMonoOn_ramp.injOn (show (1 - t / ε) ∈ Ici (0 : ℝ) from by
      change (0 : ℝ) ≤ _; linarith) (show (1 - s / ε) ∈ Ici (0 : ℝ) from by
      change (0 : ℝ) ≤ _; linarith) h₂'
    field_simp at this
    linarith

/-- The corner has nonzero velocity. -/
lemma exists_hasDerivAt_corner (hε : 0 < ε) (t : ℝ) :
    ∃ d, d ≠ 0 ∧ HasDerivAt (corner ε) d t := by
  have hr : ∀ τ, HasDerivAt ramp (deriv ramp τ) τ := fun τ =>
    (contDiff_ramp.differentiable (by simp) τ).hasDerivAt
  have hu : HasDerivAt (fun s => 1 + s / ε) (1 / ε) t :=
    ((hasDerivAt_id' t).div_const ε).const_add 1
  have hv : HasDerivAt (fun s => 1 - s / ε) (-(1 / ε)) t :=
    ((hasDerivAt_id' t).div_const ε).const_sub 1
  refine ⟨(ε * (deriv ramp (1 + t / ε) * (1 / ε)), ε * (deriv ramp (1 - t / ε) * -(1 / ε))),
    fun h => ?_, ?_⟩
  swap
  · have h₁ : HasDerivAt (fun s => ε * ramp (1 + s / ε))
        (ε * (deriv ramp (1 + t / ε) * (1 / ε))) t := ((hr _).comp t hu).const_mul ε
    have h₂ : HasDerivAt (fun s => ε * ramp (1 - s / ε))
        (ε * (deriv ramp (1 - t / ε) * -(1 / ε))) t := ((hr _).comp t hv).const_mul ε
    exact h₁.prodMk h₂
  obtain ⟨h₁, h₂⟩ := Prod.mk_eq_zero.1 h
  rcases le_total 0 (t / ε) with hp | hp
  · have : 0 < ε * (deriv ramp (1 + t / ε) * (1 / ε)) :=
      mul_pos hε (mul_pos (deriv_ramp_pos (by linarith)) (by positivity))
    linarith
  · have : ε * (deriv ramp (1 - t / ε) * -(1 / ε)) < 0 :=
      mul_neg_of_pos_of_neg hε
        (mul_neg_of_pos_of_neg (deriv_ramp_pos (by linarith)) (by simpa using hε))
    linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F]

/-- Near a point of a curve only nearby parameters, up to the period, lie. -/
theorem SimpleClosedCurve.eventually_exists_int_abs_sub_lt (γ : SimpleClosedCurve I F) (t₀ : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ x in 𝓝 (γ t₀), ∀ t, γ t = x → ∃ m : ℤ, |t - t₀ - m| < ρ := by
  set K := Icc (t₀ - 1 / 2) (t₀ + 1 / 2) \ Ioo (t₀ - ρ) (t₀ + ρ)
  have hK : IsCompact (γ.toFun '' K) :=
    (isCompact_Icc.diff isOpen_Ioo).image γ.contMDiff_toFun.continuous
  have hnot : γ t₀ ∉ γ.toFun '' K := by
    rintro ⟨t, ⟨ht, htρ⟩, h⟩
    obtain ⟨m, hm⟩ := γ.injective_mod t t₀ h
    have hm1 : |(m : ℝ)| ≤ 1 / 2 := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hm0 : m = 0 := int_eq_zero_of_abs_lt (lt_of_le_of_lt hm1 (by norm_num))
    exact htρ (by rw [hm0, Int.cast_zero, add_zero] at hm; rw [← hm]; constructor <;> linarith)
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hnot] with x hx t htx
  refine ⟨round (t - t₀), not_le.1 fun hle => hx ⟨t - round (t - t₀), ⟨?_, fun hmem => ?_⟩, ?_⟩⟩
  · obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_sub_round (t - t₀))
    constructor <;> linarith
  · refine absurd hle (not_le.2 (abs_lt.2 ⟨?_, ?_⟩)) <;> linarith [hmem.1, hmem.2]
  · rw [← htx]
    simpa using γ.periodic.sub_int_mul_eq (x := t) (round (t - t₀))

section Chart

variable {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]

/-- At a crossing of two transverse curves, inside any given neighbourhood, there is a chart in
which they are the axes. -/
theorem exists_cornerChart (o : ManifoldOrientation (𝓡 2) F)
    {a b : SimpleClosedCurve (𝓡 2) F} (ht : a.IsTransverse b) {x₀ φ₀ : ℝ} (h₀ : a x₀ = b φ₀)
    {N : Set F} (hN : IsOpen N) (hN₀ : a x₀ ∈ N) :
    ∃ κ : ℝ × ℝ → F, ∃ ρ > 0, InjOn κ (Metric.ball 0 ρ) ∧
      (∀ u, |u| < ρ → κ (u, 0) = a (x₀ + u)) ∧ (∀ v, |v| < ρ → κ (0, v) = b (φ₀ + v)) ∧
      ∀ q ∈ Metric.ball (0 : ℝ × ℝ) ρ, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ κ q ∧
        Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ q) ∧ κ q ∈ N ∧
        (∀ t, a t = κ q → q.2 = 0) ∧ ∀ t, b t = κ q → q.1 = 0 := by
  obtain ⟨e, he, hcore⟩ := exists_annularBand o a
  obtain ⟨L, hL, hL0, hLev⟩ := (he.isBandOn (w := 1) one_pos).exists_lift (z := φ₀)
    (mk_zero_mem_strip one_pos x₀) b.contMDiff_toFun (by rw [hcore, h₀])
  -- the height of the lift has nonzero slope
  set L' := deriv L φ₀
  have hLd : HasDerivAt L L' φ₀ := (hL.differentiableAt (by simp)).hasDerivAt
  have hη : L'.2 ≠ 0 := by
    have hy : (fun u => bandHeight e (b u)) =ᶠ[𝓝 φ₀] fun u => (L u).2 := by
      filter_upwards [hLev] with u hu
      rw [← hu.2, he.bandHeight_apply]
    have hd : HasDerivAt (fun u => (L u).2) L'.2 φ₀ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt φ₀ hLd
    have hb0 : b φ₀ ∈ range e := ⟨(x₀, 0), by rw [hcore, h₀]⟩
    have h1 : bandHeight e (b φ₀) = 0 := by rw [← h₀, ← hcore, he.bandHeight_apply]
    have ht' : (he.parallel 0).IsTransverse b := by
      intro s t hst
      have hv : (he.parallel 0).velocity s = a.velocity s := by
        have hfun : (he.parallel 0).toFun = a.toFun := funext hcore
        rw [SimpleClosedCurve.velocity, hfun, SimpleClosedCurve.velocity]
      rw [hv]
      exact ht s t ((hcore s).symm.trans hst)
    have := (he.isTransverse_parallel_iff b 0).1 ht' φ₀ hb0 h1
    rwa [hy.deriv_eq, hd.deriv] at this
  set k : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, 0) + L (φ₀ + q.2) with hk
  have hadd : Tendsto (fun v : ℝ => φ₀ + v) (𝓝 0) (𝓝 φ₀) := by
    simpa using (continuous_const_add φ₀).tendsto (0 : ℝ)
  obtain ⟨W, hWsub, hW, hW0⟩ := mem_nhds_iff.1
    ((hadd.comp (continuous_snd.tendsto' (0 : ℝ × ℝ) 0 rfl)).eventually hLev)
  have hks : ∀ q ∈ W, ContDiffAt ℝ ∞ k q := fun q hq =>
    (contDiffAt_fst.prodMk contDiffAt_const).add
      ((hWsub hq).1.comp q (contDiffAt_const.add contDiffAt_snd))
  set κ := e ∘ k with hκ
  have hκs : ∀ q ∈ W, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ κ q := fun q hq =>
    (he.contMDiff _).comp q (hks q hq).contMDiffAt
  have hκb : Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ 0) := by
    have hd : HasFDerivAt k (((ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0) +
        (ContinuousLinearMap.toSpanSingleton ℝ L').comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
        (0 : ℝ × ℝ) := by
      refine (hasFDerivAt_fst.prodMk (hasFDerivAt_const _ _)).add ?_
      have hL' : HasDerivAt L L' (φ₀ + ((0 : ℝ × ℝ)).2) := by simpa using hLd
      exact hL'.hasFDerivAt.comp (0 : ℝ × ℝ) (hasFDerivAt_snd.const_add φ₀)
    rw [hκ, mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) (0 : ℝ × ℝ)
      (he.contMDiff.mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv, hd.fderiv]
    refine (he.bijective_mfderiv _).comp ?_
    set D : ℝ × ℝ →L[ℝ] ℝ × ℝ := ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0) +
      (ContinuousLinearMap.toSpanSingleton ℝ L').comp (ContinuousLinearMap.snd ℝ ℝ ℝ) with hD
    have happ : ∀ v : ℝ × ℝ, D v = (v.1 + v.2 * L'.1, v.2 * L'.2) := fun v => by
      ext <;> simp [hD]
    change Bijective D
    refine ⟨fun v w h => ?_, fun w => ⟨(w.1 - w.2 / L'.2 * L'.1, w.2 / L'.2), ?_⟩⟩
    · rw [happ, happ, Prod.mk.injEq] at h
      obtain ⟨h₁, h₂⟩ := h
      have h₂' : v.2 = w.2 := mul_right_cancel₀ hη h₂
      exact Prod.ext (by rw [h₂'] at h₁; linarith) h₂'
    · rw [happ]
      ext <;> simp [div_mul_cancel₀ _ hη]
  obtain ⟨V, hV, h0V, hVW, hVinj, hVbij⟩ := exists_isOpen_injOn_bijective hW hκs hW0 hκb
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV 0 h0V
  have haxis₁ : ∀ u, κ (u, 0) = a (x₀ + u) := fun u => by
    simp [hκ, hk, hL0, hcore, add_comm]
  have haxis₂ : ∀ v, |v| < r → κ (0, v) = b (φ₀ + v) := fun v hv => by
    have hmem : ((0, v) : ℝ × ℝ) ∈ W := hVW (hrV (by simpa [Prod.norm_def] using hv))
    simpa [hκ, hk, Prod.add_def] using (hWsub hmem).2
  have hκ0 : κ 0 = a x₀ := by simpa only [Prod.mk_zero_zero, add_zero] using haxis₁ 0
  have hev : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), κ q ∈ N ∧
      (∀ t, a t = κ q → ∃ m : ℤ, |t - x₀ - m| < r) ∧ ∀ t, b t = κ q → ∃ m : ℤ,
        |t - φ₀ - m| < r := by
    have hc : ContinuousAt κ 0 := (hκs 0 hW0).continuousAt
    refine (hc.eventually (hN.mem_nhds (hκ0 ▸ hN₀))).and ((hc.eventually
      (p := fun x => ∀ t, a t = x → ∃ m : ℤ, |t - x₀ - m| < r) ?_).and (hc.eventually
      (p := fun x => ∀ t, b t = x → ∃ m : ℤ, |t - φ₀ - m| < r) ?_))
    · rw [hκ0]; exact a.eventually_exists_int_abs_sub_lt x₀ hr
    · rw [hκ0, h₀]; exact b.eventually_exists_int_abs_sub_lt φ₀ hr
  obtain ⟨r', hr', hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨κ, min r r', lt_min hr hr', hVinj.mono
    ((Metric.ball_subset_ball (min_le_left _ _)).trans hrV),
    fun u _ => haxis₁ u, fun v hv => haxis₂ v (hv.trans_le (min_le_left _ _)), fun q hq => ?_⟩
  have hqV : q ∈ V := hrV (Metric.ball_subset_ball (min_le_left _ _) hq)
  obtain ⟨hqN, hqa, hqb⟩ := hball (lt_of_lt_of_le (Metric.mem_ball.1 hq) (min_le_right _ _))
  refine ⟨hκs q (hVW hqV), hVbij q hqV, hqN, fun t htq => ?_, fun t htq => ?_⟩
  · obtain ⟨m, hm⟩ := hqa t htq
    have h1 : κ (t - x₀ - m, 0) = κ q := by
      rw [haxis₁, show x₀ + (t - x₀ - m) = t - (m : ℤ) * 1 by ring,
        a.periodic.sub_int_mul_eq, htq]
    rw [← hVinj (hrV (by simpa [Prod.norm_def] using hm)) hqV h1]
  · obtain ⟨m, hm⟩ := hqb t htq
    have h1 : κ (0, t - φ₀ - m) = κ q := by
      rw [haxis₂ _ hm, show φ₀ + (t - φ₀ - m) = t - (m : ℤ) * 1 by ring,
        b.periodic.sub_int_mul_eq, htq]
    rw [← hVinj (hrV (by simpa [Prod.norm_def] using hm)) hqV h1]

end Chart

end Canon
