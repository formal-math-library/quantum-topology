/-
Slow phases with given ends.
-/
import Canon.Lemmas.MonopoleFloer.Push.ConstantPhases

/-!
# Slow phases with given ends

Let paths be near a trajectory after gauge transformations which depend slowly on the time.  If each
of them has limits at both ends after fixed gauge transformations, and if these limits tend to those
of the trajectory, then the gauge transformations can be changed far out, so that they do not depend
on the time there and give the limits.

## Main results

* `MonopoleFloer.exists_contDiff_clamp`: the times at which the gauge transformations are stopped.
* `MonopoleFloer.exists_end_phases`: the gauge transformations.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Manifold MeasureTheory MonopoleFloer SmoothConvergence
open FarTopology.InstantonClosed (contMDiff_slice contMDiff_timeDeriv)
open SeibergWitten (direction contMDiff_direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- Functions which are linear far out have bounded derivatives. -/
theorem exists_abs_deriv_le {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {A B : ℝ} (h0 : ∀ s ≤ 0, f s = 0)
    (h1 : ∀ s, 1 ≤ s → f s = A + B * s) : ∃ M, ∀ s, |deriv f s| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (contDiff_infty_iff_deriv.1 hf).2.continuous.continuousOn
  refine ⟨max M |B|, fun s => ?_⟩
  rcases lt_or_ge s 0 with hs | hs
  · have h2 : f =ᶠ[𝓝 s] fun _ => 0 := (eventually_lt_nhds hs).mono fun t ht => h0 t ht.le
    rw [h2.deriv_eq, deriv_const, abs_zero]
    positivity
  rcases lt_or_ge 1 s with hs' | hs'
  · have h2 : f =ᶠ[𝓝 s] fun t => A + B * t := (eventually_gt_nhds hs').mono fun t ht => h1 t ht.le
    rw [h2.deriv_eq, (((hasDerivAt_id' s).const_mul B).const_add A).deriv, mul_one]
    exact le_max_right _ _
  · exact (hM s ⟨hs, hs'⟩).trans (le_max_left _ _)

/-- A smooth function which is constant far out and the identity on a long interval. -/
theorem exists_contDiff_clamp : ∃ K : ℝ, ∀ T : ℝ, 0 ≤ T → ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
    (∀ t, |deriv χ t| ≤ K) ∧ (∀ t, |t| ≤ T → χ t = t) ∧ (∀ t, T ≤ t → T ≤ χ t) ∧
      (∀ t, t ≤ -T → χ t ≤ -T) ∧ (∀ t, T + 1 ≤ t → χ t = T + 1) ∧
        ∀ t, t ≤ -(T + 1) → χ t = -(T + 1) := by
  let φ (s : ℝ) : ℝ := Real.smoothTransition s * (1 - s)
  have hφ : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff.mul (contDiff_const.sub contDiff_id)
  have h0 {s : ℝ} (hs : s ≤ 0) : φ s = 0 := by simp [φ, Real.smoothTransition.zero_of_nonpos hs]
  have h1 {s : ℝ} (hs : 1 ≤ s) : φ s = 1 - s := by
    simp [φ, Real.smoothTransition.one_of_one_le hs]
  have h2 {s : ℝ} (hs : 0 ≤ s) : 0 ≤ s + φ s := by
    rcases le_total 1 s with h | h
    · linarith [h1 h]
    · exact add_nonneg hs (mul_nonneg (Real.smoothTransition.nonneg s) (by linarith))
  obtain ⟨M, hM⟩ := exists_abs_deriv_le hφ (fun s => h0) fun s hs =>
    (h1 hs).trans (show 1 - s = 1 + -1 * s by ring)
  refine ⟨1 + M + M, fun T hT => ⟨fun t => t + φ (t - T) - φ (-t - T), ?_, fun t => ?_,
    fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩⟩
  · exact (contDiff_id.add (hφ.comp (contDiff_id.sub contDiff_const))).sub
      (hφ.comp (contDiff_id.neg.sub contDiff_const))
  · have hd (s : ℝ) : HasDerivAt φ (deriv φ s) s := (hφ.differentiable (by simp) s).hasDerivAt
    have h3 := ((hasDerivAt_id t).add ((hd (t - T)).comp t ((hasDerivAt_id t).sub_const T))).sub
      ((hd (-t - T)).comp t ((hasDerivAt_neg t).sub_const T))
    refine (congrArg abs h3.deriv).trans_le ?_
    rw [mul_one, mul_neg_one, sub_neg_eq_add]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add abs_one.le (hM _))) (hM _))
  · have := abs_le.1 ht
    linarith [h0 (s := t - T) (by linarith), h0 (s := -t - T) (by linarith)]
  · linarith [h0 (s := -t - T) (by linarith), h2 (s := t - T) (by linarith)]
  · linarith [h0 (s := t - T) (by linarith), h2 (s := -t - T) (by linarith)]
  · linarith [h0 (s := -t - T) (by linarith), h1 (s := t - T) (by linarith)]
  · linarith [h0 (s := t - T) (by linarith), h1 (s := -t - T) (by linarith)]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he

/-- The points of a path are near its limit. -/
theorem TendsToPoint.eventually_isNear {l : Filter ℝ} [l.IsCountablyGenerated] {γ : ℝ → BlownUp Y}
    {c : BlownUp Y} (h : TendsToPoint e l γ c) (hγ : ∀ t, IsConfiguration e (γ t))
    (hc : IsConfiguration e c) (m : ℕ) {r : ℝ} (hr : 0 < r) : ∀ᶠ t in l, IsNear e m r c (γ t) := by
  have h1 : Tendsto (fun t => fieldNorm e m ((γ t).form - c.form, (γ t).spinor - c.spinor)) l
      (𝓝 0) := tendsto_of_seq_tendsto fun t ht => (h.tendsToPair he hγ hc ht).tendsto_fieldNorm m
  have h2 := (h.2.1.sub_const c.radius).abs
  rw [sub_self, abs_zero] at h2
  exact (h1.eventually_lt_const hr).and (h2.eventually_lt_const hr)

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
/-- Bounded multiples of functions which tend to zero. -/
theorem isSupClose_smul {κ : ℕ → Y → ℝ} (hκ : ∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (κ n)) {j : ℕ}
    (h : IsSupClose e univ j atTop κ fun _ _ => 0) {σ : ℕ → ℝ} (hσ : ∀ n, |σ n| ≤ 1) :
    IsSupClose e univ j atTop (fun n y => σ n * κ n y) fun _ _ => 0 := by
  refine tendsto_zero_of_le_mul ENNReal.one_ne_top h (.of_forall fun n => ?_)
  have h1 := supSize_clm_le (e := e) (K := univ) (k := j) he (σ n • ContinuousLinearMap.id ℝ ℝ)
    (hκ n)
  have h2 : ‖σ n • ContinuousLinearMap.id ℝ ℝ‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ENNReal.ofReal_le_one, norm_smul, Real.norm_eq_abs]
    exact mul_le_one₀ (hσ n) (norm_nonneg _) ContinuousLinearMap.norm_id_le
  have h3 (f : Y → ℝ) : f - (fun _ => 0) = f := sub_zero f
  rw [h3, h3]
  exact h1.trans (mul_le_mul' h2 le_rfl)

/-- Functions which tend to zero with all derivatives. -/
theorem tendsto_fieldNorm_of_isSupClose [T2Space Y] {κ : ℕ → Y → ℝ}
    (hκ : ∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (κ n)) {m : ℕ}
    (h : IsSupClose e univ m atTop κ fun _ _ => 0) :
    Tendsto (fun n => fieldNorm e m (fun y _ => κ n y, 0)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_supSize_le_fieldNorm he m
  let B : ℝ →L[ℝ] (Fin 3 → ℝ) × ℍ[ℝ] := (ContinuousLinearMap.pi fun _ => .id ℝ ℝ).prod 0
  have h1 := h.clm he hκ (fun _ => contMDiff_const) B
  have h2 : Tendsto (fun n => ENNReal.ofReal (fieldNorm e m (fun y _ => κ n y, 0))) atTop
      (𝓝 0) := by
    refine tendsto_zero_of_le_mul (C := C) ENNReal.coe_ne_top h1 (.of_forall fun n => ?_)
    refine (hC (fun y _ => κ n y, 0) ⟨contMDiff_pi_space.2 fun _ => hκ n,
      contMDiff_const⟩).2.trans (mul_le_mul' le_rfl (le_of_eq (congrArg _ (funext fun y => ?_))))
    simp only [B, ContinuousLinearMap.prod_apply, _root_.zero_apply, map_zero]
    exact (sub_zero _).symm
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
  refine h3.congr fun n => ENNReal.toReal_ofReal (Real.sqrt_nonneg _)

/-- Gauge transforms near points which converge. -/
theorem tendsToPair_of_isNear {γ' : ℕ → ℝ → BlownUp Y} {u : (x : Y) → TangentSpace (𝓡 3) x}
    {v : ℕ → Y → ℂ} (hγ' : ∀ n t, IsConfiguration e ((γ' n t).gauge he u (v n)))
    {c' : ℕ → BlownUp Y} {c : BlownUp Y} (hc' : ∀ n, IsConfiguration e (c' n))
    (hc : IsConfiguration e c) (h : TendsToPair e c' c) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {t : ℕ → ℝ} (ht : ∀ i, IsNear e (n i) (1 / (n i + 1)) (c' (n i))
      ((γ' (n i) (t i)).gauge he u (v (n i)))) :
    TendsToPair e (fun i => (γ' (n i) (t i)).gauge he u (v (n i))) c := by
  refine (h.comp hn).of_isNear he (fun i => hc' _) (fun i => hγ' _ _) hc fun m r hr => ?_
  filter_upwards [hn.eventually (eventually_ge_atTop m), hn.eventually
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hr)] with i h1 h2
  exact ⟨(fieldNorm_mono h1 _).trans_lt ((ht i).1.trans h2), (ht i).2.trans h2⟩

variable [T2Space Y] [PreconnectedSpace Y] {u : (x : Y) → TangentSpace (𝓡 3) x}
  {q : Field Y → Field Y} {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y}

/-- **Slow phases with given ends.**  Paths which are near a trajectory after slow gauge
transformations are near it after slow ones which are fixed far out and give the limits there. -/
theorem exists_end_phases (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hγ : IsTrajectory he u q a b γ) {c d : BlownUp Y} (h₀ : TendsToPoint e atBot γ c)
    (h₁ : TendsToPoint e atTop γ d) (hc₀ : IsConfiguration e c) (hd₀ : IsConfiguration e d)
    {γ' : ℕ → ℝ → BlownUp Y} (hγ' : ∀ n t, IsConfiguration e (γ' n t)) {G : ℕ → Y → ℂ}
    {ζ : ℕ → ℝ → Y → ℝ} (hG : ∀ n, G n ∈ gaugeGroup Y)
    (hζ : ∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => ζ n p.1 p.2)
    (hnear : ∀ m r, 0 < r → ∀ᶠ n in atTop, ∀ t,
      fieldNorm e m (fun y _ => deriv (fun s => ζ n s y) t, 0) < r ∧ IsNear e m r (γ t)
        ((γ' n t).gauge he u fun y => G n y * Complex.exp (ζ n t y * Complex.I)))
    {c' d' : ℕ → BlownUp Y} (hc' : ∀ n, IsConfiguration e (c' n))
    (hd' : ∀ n, IsConfiguration e (d' n)) (hcc : TendsToPair e c' c) (hdd : TendsToPair e d' d)
    {v w : ℕ → Y → ℂ} (hv : ∀ n, v n ∈ gaugeGroup Y) (hw : ∀ n, w n ∈ gaugeGroup Y)
    (hvc : ∀ n, TendsToPoint e atBot (fun t => (γ' n t).gauge he u (v n)) (c' n))
    (hwd : ∀ n, TendsToPoint e atTop (fun t => (γ' n t).gauge he u (w n)) (d' n)) :
    ∃ (η : ℕ → ℝ → Y → ℝ) (L : ℕ → Y → ℝ),
      (∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => η n p.1 p.2) ∧
        (∀ᶠ t in atBot, η n t = 0) ∧ ∀ᶠ t in atTop, η n t = L n) ∧
      (∀ᶠ n in atTop, (fun y => v n y * Complex.exp (L n y * Complex.I)) = w n) ∧
      ∀ m r, 0 < r → ∀ᶠ n in atTop, ∀ t,
        fieldNorm e m (fun y _ => deriv (fun s => η n s y) t, 0) < r ∧ IsNear e m r (γ t)
          ((γ' n t).gauge he u fun y => v n y * Complex.exp (η n t y * Complex.I)) := by
  have hn := contMDiff_direction he u hu hu0
  have hexp {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      (fun y => Complex.exp (f y * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup hf 1
  let gg (n : ℕ) (t : ℝ) (y : Y) : ℂ := G n y * Complex.exp (ζ n t y * Complex.I)
  have hgg (n : ℕ) (t : ℝ) : gg n t ∈ gaugeGroup Y :=
    mul_mem_gaugeGroup (hG n) (hexp (contMDiff_slice (hζ n) t))
  have hv' (n : ℕ) (t : ℝ) := (hγ' n t).gauge hn (hv n) hu0
  have hw' (n : ℕ) (t : ℝ) := (hγ' n t).gauge hn (hw n) hu0
  -- beyond the times `T n` the paths are near their limits
  have hT (n : ℕ) : ∃ T : ℝ, (n : ℝ) ≤ T ∧
      (∀ t, t ≤ -T → IsNear e n (1 / (n + 1)) (c' n) ((γ' n t).gauge he u (v n))) ∧
        ∀ t, T ≤ t → IsNear e n (1 / (n + 1)) (d' n) ((γ' n t).gauge he u (w n)) := by
    obtain ⟨A, hA⟩ := eventually_atBot.1 ((hvc n).eventually_isNear he (hv' n) (hc' n) n
      (Nat.one_div_pos_of_nat (n := n)))
    obtain ⟨B, hB⟩ := eventually_atTop.1 ((hwd n).eventually_isNear he (hw' n) (hd' n) n
      (Nat.one_div_pos_of_nat (n := n)))
    exact ⟨max n (max (-A) B), le_max_left _ _, fun t ht => hA t (by
      linarith [le_max_left (-A) B, le_max_right (n : ℝ) (max (-A) B)]), fun t ht =>
        hB t (((le_max_right _ _).trans (le_max_right _ _)).trans ht)⟩
  choose T hTn hTc hTd using hT
  have hT0 (n : ℕ) : 0 ≤ T n := n.cast_nonneg.trans (hTn n)
  have hmul {v g : Y → ℂ} (hv : v ∈ gaugeGroup Y) (hg : g ∈ gaugeGroup Y) (c : BlownUp Y) :
      (c.gauge he u v).gauge he u (fun y => (v y)⁻¹ * g y) = c.gauge he u g := by
    rw [gauge_gauge_point hu0 (mul_mem_gaugeGroup (inv_mem_gaugeGroup hv) hg) hv]
    refine congrArg (fun g => c.gauge he u g) (funext fun y => ?_)
    rw [mul_inv_cancel_left₀ (norm_ne_zero_iff.1 (by simp [hv.2 y]))]
  -- there the gauge transformations tend to those which give the limits
  have hone {v : ℕ → Y → ℂ} {c' : ℕ → BlownUp Y} {c : BlownUp Y} (hv : ∀ n, v n ∈ gaugeGroup Y)
      (hc' : ∀ n, IsConfiguration e (c' n)) (hc : IsConfiguration e c) (h : TendsToPair e c' c)
      {n : ℕ → ℕ} (hn' : Tendsto n atTop atTop) {s : ℕ → ℝ}
      (hs : ∀ i, IsNear e (n i) (1 / (n i + 1)) (c' (n i)) ((γ' (n i) (s i)).gauge he u (v (n i))))
      (hγs : TendsToPair e (fun i => γ (s i)) c) (j : ℕ) :
      IsSupClose e univ j atTop (fun i y => (v (n i) y)⁻¹ * gg (n i) (s i) y) fun _ _ => 1 := by
    have h1 := tendsToPair_of_isNear he (fun n t => (hγ' n t).gauge hn (hv n) hu0) hc' hc h hn' hs
    have h2 := hγs.of_isNear he (fun i => hγ.2.1 _)
      (fun i => (hγ' (n i) (s i)).gauge hn (hgg _ _) hu0) hc fun m r hr =>
        (hn'.eventually (hnear m r hr)).mono fun i hi => (hi (s i)).2
    refine h1.isSupClose_one (he := he) hu hu0
      (g := fun i y => (v (n i) y)⁻¹ * gg (n i) (s i) y) ?_ hc
        (.of_forall fun i => ⟨((hγ' _ _).gauge hn (hv _) hu0).1,
          mul_mem_gaugeGroup (inv_mem_gaugeGroup (hv _)) (hgg _ _)⟩) j
    simpa only [hmul (hv _) (hgg _ _)] using h2
  have hmove {v : ℕ → Y → ℂ} {c' : ℕ → BlownUp Y} {c : BlownUp Y} (hv : ∀ n, v n ∈ gaugeGroup Y)
      (hc' : ∀ n, IsConfiguration e (c' n)) (hc : IsConfiguration e c) (h : TendsToPair e c' c)
      {n : ℕ → ℕ} (hn' : Tendsto n atTop atTop) {s t : ℕ → ℝ}
      (hs : ∀ i, IsNear e (n i) (1 / (n i + 1)) (c' (n i)) ((γ' (n i) (s i)).gauge he u (v (n i))))
      (ht : ∀ i, IsNear e (n i) (1 / (n i + 1)) (c' (n i)) ((γ' (n i) (t i)).gauge he u (v (n i))))
      (hγs : TendsToPair e (fun i => γ (s i)) c) {μ : ℕ → Y → ℝ}
      (hμ : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (μ i))
      (hμ0 : ∀ j, IsSupClose e univ j atTop μ fun _ _ => 0) :
      TendsToPair e (fun i => (γ' (n i) (t i)).gauge he u fun y =>
        gg (n i) (s i) y * Complex.exp (μ i y * Complex.I)) c := by
    have h1 := tendsToPair_of_isNear he (fun n t => (hγ' n t).gauge hn (hv n) hu0) hc' hc h hn' ht
    have h2 := h1.gauge_of_isSupClose (he := he) hu hu0
      (fun i => ((hγ' _ _).gauge hn (hv _) hu0).1) hc.1
        (fun i => mul_mem_gaugeGroup (inv_mem_gaugeGroup (hv _)) (hgg (n i) (s i)))
          (const_mem_gaugeGroup norm_one) (hone hv hc' hc h hn' hs hγs)
    simp only [hmul (hv _) (hgg _ _)] at h2
    rw [show c.gauge he u (fun _ => 1) = c from c.gauge_one] at h2
    have h3 := h2.gauge_of_isSupClose (he := he) hu hu0
      (fun i => ((hγ' _ _).gauge hn (hgg _ _) hu0).1) hc.1 (fun i => hexp (hμ i))
        (const_mem_gaugeGroup norm_one) fun j => by
          simpa using isSupClose_exp he hμ contMDiff_const hμ0 j
    rw [show c.gauge he u (fun _ => 1) = c from c.gauge_one] at h3
    simpa only [gauge_gauge_point hu0 (hexp (hμ _)) (hgg _ _)] using h3
  -- the phases at both ends
  have htop : Tendsto (fun n => T n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => (hTn n).trans (le_add_of_nonneg_right zero_le_one))
      tendsto_natCast_atTop_atTop
  have hbot : Tendsto (fun n => -(T n + 1)) atTop atBot := tendsto_neg_atTop_atBot.comp htop
  obtain ⟨κ, hκ, hκ0, hκe⟩ := exists_phase_of_isSupClose (he := he) (.of_forall fun n =>
    mul_mem_gaugeGroup (inv_mem_gaugeGroup (hv n)) (hgg n (-(T n + 1))))
      (hone hv hc' hc₀ hcc tendsto_id (fun n => hTc n _ (by simp))
        (h₀.tendsToPair he hγ.2.1 hc₀ hbot))
  obtain ⟨κ', hκ', hκ0', hκe'⟩ := exists_phase_of_isSupClose (he := he) (.of_forall fun n =>
    mul_mem_gaugeGroup (inv_mem_gaugeGroup (hw n)) (hgg n (T n + 1)))
      (hone hw hd' hd₀ hdd tendsto_id (fun n => hTd n _ (by simp))
        (h₁.tendsToPair he hγ.2.1 hd₀ htop))
  obtain ⟨K, hK⟩ := exists_contDiff_clamp
  choose χ hχ hχ1 hχ2 hχ3 hχ4 hχ5 hχ6 using fun n => hK (T n) (hT0 n)
  let η (n : ℕ) (t : ℝ) (y : Y) : ℝ := ζ n (χ n t) y - ζ n (-(T n + 1)) y +
    Real.smoothTransition (t + T n + 1) * κ n y - Real.smoothTransition (t - T n) * κ' n y
  let L (n : ℕ) (y : Y) : ℝ := ζ n (T n + 1) y - ζ n (-(T n + 1)) y + κ n y - κ' n y
  refine ⟨η, L, fun n => ⟨?_, ?_, ?_⟩, ?_, fun m r hr => ?_⟩
  · have h1 {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {κ : Y → ℝ} (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ κ) :
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y =>
          Real.smoothTransition (f p.1) * κ p.2 :=
      ((Real.smoothTransition.contDiff.comp hf).contMDiff.comp contMDiff_fst).mul
        (hκ.comp contMDiff_snd)
    have h2 := ((hζ n).comp (((hχ n).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).sub
      ((contMDiff_slice (hζ n) (-(T n + 1))).comp contMDiff_snd)
    exact (h2.add (h1 ((contDiff_id.add contDiff_const).add contDiff_const) (hκ n))).sub
      (h1 (contDiff_id.sub contDiff_const) (hκ' n))
  · filter_upwards [eventually_le_atBot (-(T n + 1))] with t ht
    funext y
    simp only [η]
    rw [hχ6 n t ht, Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith [hT0 n])]
    simp
  · filter_upwards [eventually_ge_atTop (T n + 1)] with t ht
    funext y
    simp only [η, L]
    rw [hχ5 n t ht, Real.smoothTransition.one_of_one_le (by linarith [hT0 n]),
      Real.smoothTransition.one_of_one_le (by linarith [hT0 n]), one_mul, one_mul]
  · filter_upwards [hκe, hκe'] with n h1 h2
    funext y
    have h3 := h1 y
    have h4 := h2 y
    have h5 : Complex.exp (L n y * Complex.I) * Complex.exp (κ' n y * Complex.I) *
        Complex.exp (ζ n (-(T n + 1)) y * Complex.I) =
          Complex.exp (κ n y * Complex.I) * Complex.exp (ζ n (T n + 1) y * Complex.I) := by
      simp only [L, ← Complex.exp_add]
      push_cast
      ring_nf
    have h6 {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) : g y ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.2 y])
    have h7 := h6 (hv n)
    have h8 := h6 (hw n)
    have h9 := h6 (hG n)
    rw [h3, h4] at h5
    simp only [gg] at h5
    field_simp at h5
    exact (mul_comm _ _).trans h5
  -- all gauge transformations are those of the first phases up to small ones
  let σ (n : ℕ) (t : ℝ) : ℝ := Real.smoothTransition (t + T n + 1) - 1
  let τ (n : ℕ) (t : ℝ) : ℝ := -Real.smoothTransition (t - T n)
  have h1 : ∀ᶠ n in atTop, ∀ t, (fun y => v n y * Complex.exp (η n t y * Complex.I)) = fun y =>
      gg n (χ n t) y * Complex.exp ((σ n t * κ n y + τ n t * κ' n y : ℝ) * Complex.I) := by
    filter_upwards [hκe] with n h1 t
    funext y
    have h2 : Complex.exp (η n t y * Complex.I) * Complex.exp (ζ n (-(T n + 1)) y * Complex.I) =
        Complex.exp (κ n y * Complex.I) * Complex.exp (ζ n (χ n t) y * Complex.I) *
          Complex.exp ((σ n t * κ n y + τ n t * κ' n y : ℝ) * Complex.I) := by
      simp only [η, σ, τ, ← Complex.exp_add]
      push_cast
      ring_nf
    have h3 : v n y ≠ 0 := norm_ne_zero_iff.1 (by simp [(hv n).2 y])
    rw [h1] at h2
    simp only [gg] at h2 ⊢
    field_simp at h2
    rw [mul_comm (v n y), h2, mul_comm Complex.I, mul_comm Complex.I]
  have h2 : ∀ᶠ n in atTop, ∀ t, fieldNorm e m (fun y _ => deriv (fun s => η n s y) t, 0) < r := by
    obtain ⟨M, hM⟩ := exists_abs_deriv_le Real.smoothTransition.contDiff (A := 1) (B := 0)
      (fun s => Real.smoothTransition.zero_of_nonpos) fun s hs => by
        rw [Real.smoothTransition.one_of_one_le hs, zero_mul, add_zero]
    have hK0 := (abs_nonneg _).trans (hχ1 0 0)
    have hM0 := (abs_nonneg _).trans (hM 0)
    have hε : 0 < r / (K + M + M + 1) := by positivity
    filter_upwards [hnear m _ hε,
      (tendsto_fieldNorm_of_isSupClose he hκ (hκ0 m)).eventually_lt_const hε,
      (tendsto_fieldNorm_of_isSupClose he hκ' (hκ0' m)).eventually_lt_const hε] with n h3 h4 h5 t
    have h6 : ((fun y _ => deriv (fun s => η n s y) t, 0) : Field Y) =
        deriv (χ n) t • (fun y _ => deriv (fun s => ζ n s y) (χ n t), 0) +
          (deriv Real.smoothTransition (t + T n + 1) • (fun y _ => κ n y, 0) +
            -deriv Real.smoothTransition (t - T n) • (fun y _ => κ' n y, 0)) := by
      refine Prod.ext (funext fun y => funext fun _ => ?_) (by simp)
      have hd (s : ℝ) : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition s) s :=
        (Real.smoothTransition.contDiff.differentiable one_ne_zero s).hasDerivAt
      have h7 : HasDerivAt (fun s => ζ n s y) (deriv (fun s => ζ n s y) (χ n t)) (χ n t) :=
        (((hζ n).comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp)
          _).hasDerivAt
      have h8 := (((h7.comp t ((hχ n).differentiable (by simp) t).hasDerivAt).sub_const
        (ζ n (-(T n + 1)) y)).add (((hd _).comp t (((hasDerivAt_id t).add_const (T n)).add_const
          1)).mul_const (κ n y))).sub (((hd _).comp t ((hasDerivAt_id t).sub_const (T n))).mul_const
            (κ' n y))
      refine h8.deriv.trans ?_
      simp
      ring
    have hs {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
        IsSmoothField ((fun y _ => f y, 0) : Field Y) :=
      ⟨contMDiff_pi_space.2 fun _ => hf, contMDiff_const⟩
    have hζ' := hs (contMDiff_slice (contMDiff_timeDeriv (hζ n)) (χ n t))
    have h7 := isSmoothField_smul (hs (hκ n)) (deriv Real.smoothTransition (t + T n + 1))
    have h8 := isSmoothField_smul (hs (hκ' n)) (-deriv Real.smoothTransition (t - T n))
    rw [h6]
    refine (fieldNorm_add_le he m (isSmoothField_smul hζ' _)
      ⟨h7.1.add h8.1, h7.2.add h8.2⟩).trans_lt
        ((add_le_add_right (fieldNorm_add_le he m h7 h8) _).trans_lt ?_)
    rw [fieldNorm_smul he m hζ', fieldNorm_smul he m (hs (hκ n)), fieldNorm_smul he m (hs (hκ' n)),
      abs_neg]
    have h9 := mul_le_mul (hχ1 n t) (h3 (χ n t)).1.le (Real.sqrt_nonneg _) hK0
    have h10 := mul_le_mul (hM (t + T n + 1)) h4.le (Real.sqrt_nonneg _) hM0
    have h11 := mul_le_mul (hM (t - T n)) h5.le (Real.sqrt_nonneg _) hM0
    have h12 : (K + M + M + 1) * (r / (K + M + M + 1)) = r := mul_div_cancel₀ _ (by positivity)
    linarith
  have hσ (n : ℕ) (t : ℝ) : |σ n t| ≤ 1 := abs_le.2 ⟨by
    linarith [Real.smoothTransition.nonneg (t + T n + 1)], by
    linarith [Real.smoothTransition.le_one (t + T n + 1)]⟩
  have hτ (n : ℕ) (t : ℝ) : |τ n t| ≤ 1 := by
    rw [abs_neg, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hμ (n n' : ℕ) (t : ℝ) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => σ n t * κ n' y + τ n t * κ' n' y :=
    (contMDiff_const.mul (hκ n')).add (contMDiff_const.mul (hκ' n'))
  have hreg {v : ℕ → Y → ℂ} {c' : ℕ → BlownUp Y} {c : BlownUp Y} (hv : ∀ n, v n ∈ gaugeGroup Y)
      (hc' : ∀ n, IsConfiguration e (c' n)) (hc : IsConfiguration e c) (h : TendsToPair e c' c)
      {S : ℕ → ℝ → Prop} (hS : ∀ n t, S n t →
        IsNear e n (1 / (n + 1)) (c' n) ((γ' n t).gauge he u (v n)))
      (hSχ : ∀ n t, S n t → S n (χ n t)) (hSγ : ∀ (n : ℕ → ℕ) (t : ℕ → ℝ), StrictMono n →
        (∀ i, S (n i) (t i)) → TendsToPair e (fun i => γ (t i)) c) :
      ∀ᶠ n in atTop, ∀ t, S n t → IsNear e m r (γ t) ((γ' n t).gauge he u fun y =>
        gg n (χ n t) y * Complex.exp ((σ n t * κ n y + τ n t * κ' n y : ℝ) * Complex.I)) := by
    refine hγ.eventually_forall (E := fun _ => True) (.of_forall fun _ => trivial)
      fun n t _ hn' _ _ _ => ?_
    by_cases hall : ∀ i, S (n i) (t i)
    · have hχS (i : ℕ) := hSχ _ _ (hall i)
      have h3 := hmove hv hc' hc h hn'.tendsto_atTop (s := fun i => χ (n i) (t i)) (t := t)
        (fun i => hS _ _ (hχS i)) (fun i => hS _ _ (hall i)) (hSγ n _ hn' hχS)
          (μ := fun i y => σ (n i) (t i) * κ (n i) y + τ (n i) (t i) * κ' (n i) y)
            (fun i => hμ _ _ _) fun j => ?_
      · obtain ⟨i, hi⟩ := ((hSγ n t hn' hall).eventually_isNear (he := he) h3
          (fun i => (hγ.2.1 _).1) (fun i => ((hγ' _ _).gauge hn (mul_mem_gaugeGroup (hgg _ _)
            (hexp (hμ _ _ _))) hu0).1) hc.1 m hr).exists
        exact ⟨i, fun _ => hi⟩
      · have h4 := (isSupClose_smul he (fun i => hκ (n i)) ((hκ0 j).comp hn'.tendsto_atTop)
          fun i => hσ (n i) (t i)).add he (fun i => contMDiff_const.mul (hκ (n i)))
            (fun _ => contMDiff_const) (fun i => contMDiff_const.mul (hκ' (n i)))
              (fun _ => contMDiff_const) (isSupClose_smul he (fun i => hκ' (n i))
                ((hκ0' j).comp hn'.tendsto_atTop) fun i => hτ (n i) (t i))
        simp only [add_zero] at h4
        exact h4
    · obtain ⟨i, hi⟩ := not_forall.1 hall
      exact ⟨i, fun h => absurd h hi⟩
  have hseq {n : ℕ → ℕ} (hn' : StrictMono n) : Tendsto (fun i => T (n i)) atTop atTop :=
    tendsto_atTop_mono (fun i => hTn (n i)) (tendsto_natCast_atTop_atTop.comp hn'.tendsto_atTop)
  have h3 := hreg hv hc' hc₀ hcc (S := fun n t => t ≤ -T n) hTc hχ4 fun n t hn' ht =>
    h₀.tendsToPair he hγ.2.1 hc₀ (tendsto_atBot_mono ht (tendsto_neg_atTop_atBot.comp (hseq hn')))
  have h4 := hreg hw hd' hd₀ hdd (S := fun n t => T n ≤ t) hTd hχ3 fun n t hn' ht =>
    h₁.tendsToPair he hγ.2.1 hd₀ (tendsto_atTop_mono ht (hseq hn'))
  filter_upwards [h1, h2, hnear m r hr, h3, h4] with n h5 h6 h7 h8 h9 t
  refine ⟨h6 t, ?_⟩
  rw [h5]
  rcases le_total t (-T n) with ht | ht
  · exact h8 t ht
  rcases le_total (T n) t with ht' | ht'
  · exact h9 t ht'
  · have h10 : (fun y => gg n (χ n t) y *
        Complex.exp ((σ n t * κ n y + τ n t * κ' n y : ℝ) * Complex.I)) = gg n t := by
      funext y
      rw [hχ2 n t (abs_le.2 ⟨ht, ht'⟩)]
      simp only [σ, τ]
      rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith)]
      simp
    rw [h10]
    exact (h7 t).2

end MonopoleFloer
