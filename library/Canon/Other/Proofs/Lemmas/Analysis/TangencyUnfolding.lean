import Canon.Other.Proofs.Lemmas.Analysis.CuspUnfolding

/-!
# Unfolding of a tangency

Two moving plane curves that touch to first order at time `τ₀` meet, near the point of contact and
at nearby times, nowhere on one side in time and exactly twice on the other, crossing there in
opposite senses.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon

/-- A function that is strictly convex, negative inside and positive at both ends has exactly two
zeros, and it falls at the first and rises at the second. -/
theorem existsUnique_two_zeros {l c r : ℝ} {h h₁ h₂ : ℝ → ℝ} (hc : c ∈ Ioo l r)
    (hh : ∀ t ∈ Icc l r, HasDerivAt h (h₁ t) t) (hh₁ : ∀ t ∈ Icc l r, HasDerivAt h₁ (h₂ t) t)
    (hpos : ∀ t ∈ Icc l r, 0 < h₂ t) (hl : 0 < h l) (hr : 0 < h r) (hneg : h c < 0) :
    ∃ a b, l ≤ a ∧ a < b ∧ b ≤ r ∧ h a = 0 ∧ h b = 0 ∧ h₁ a < 0 ∧ 0 < h₁ b ∧
      ∀ t ∈ Icc l r, h t = 0 → t = a ∨ t = b := by
  have hcont : ContinuousOn h (Icc l r) := fun t ht => (hh t ht).continuousAt.continuousWithinAt
  obtain ⟨a, ha, ha0⟩ := intermediate_value_Ioo' hc.1.le
    (hcont.mono (Icc_subset_Icc_right hc.2.le)) ⟨hneg, hl⟩
  obtain ⟨b, hb, hb0⟩ := intermediate_value_Ioo hc.2.le
    (hcont.mono (Icc_subset_Icc_left hc.1.le)) ⟨hneg, hr⟩
  have hm : StrictMonoOn h₁ (Icc l r) := strictMonoOn_of_deriv_pos (convex_Icc l r)
    (fun u hu => (hh₁ u hu).continuousAt.continuousWithinAt) fun u hu => by
      rw [(hh₁ u (interior_subset hu)).deriv]
      exact hpos u (interior_subset hu)
  have hmean : ∀ u v, l ≤ u → u < v → v ≤ r → ∃ ξ ∈ Ioo u v, h₁ ξ = (h v - h u) / (v - u) :=
    fun u v hu huv hv => exists_hasDerivAt_eq_slope h h₁ huv
      (hcont.mono (Icc_subset_Icc hu hv)) fun x hx => hh x ⟨hu.trans hx.1.le, hx.2.le.trans hv⟩
  have hthree : ∀ u v w, l ≤ u → u < v → v < w → w ≤ r →
      h u = 0 → h v = 0 → h w = 0 → False := by
    intro u v w hu huv hvw hw h1 h2 h3
    obtain ⟨ξ, hξ, e₁⟩ := hmean u v hu huv (by linarith)
    obtain ⟨η, hη, e₂⟩ := hmean v w (by linarith) hvw hw
    rw [h1, h2, sub_self, zero_div] at e₁
    rw [h2, h3, sub_self, zero_div] at e₂
    have := hm ⟨by linarith [hξ.1], by linarith [hξ.2]⟩ ⟨by linarith [hη.1], by linarith [hη.2]⟩
      (show ξ < η by linarith [hξ.2, hη.1])
    linarith
  refine ⟨a, b, ha.1.le, ha.2.trans hb.1, hb.2.le, ha0, hb0, ?_, ?_, fun t ht h0 => ?_⟩
  · obtain ⟨ξ, hξ, e⟩ := hmean a c ha.1.le ha.2 hc.2.le
    refine (hm ⟨ha.1.le, by linarith [ha.2, hc.2]⟩
      ⟨by linarith [ha.1, hξ.1], by linarith [hξ.2, hc.2]⟩ hξ.1).trans ?_
    rw [e, ha0, sub_zero]
    exact div_neg_of_neg_of_pos hneg (sub_pos.2 ha.2)
  · obtain ⟨ξ, hξ, e⟩ := hmean c b hc.1.le hb.1 hb.2.le
    refine lt_trans ?_ (hm ⟨by linarith [hc.1, hξ.1], by linarith [hξ.2, hb.2]⟩
      ⟨by linarith [hc.1, hb.1], hb.2.le⟩ hξ.2)
    rw [e, hb0, zero_sub]
    exact div_pos (neg_pos.2 hneg) (sub_pos.2 hb.1)
  · by_contra hne
    rw [not_or] at hne
    rcases lt_or_gt_of_ne hne.1 with h1 | h1
    · exact hthree t a b ht.1 h1 (ha.2.trans hb.1) hb.2.le h0 ha0 hb0
    rcases lt_or_gt_of_ne hne.2 with h2 | h2
    · exact hthree a t b ha.1.le h1 h2 hb.2.le ha0 h0 hb0
    · exact hthree a b t ha.1.le (ha.2.trans hb.1) h2 ht.2 ha0 hb0 h0

/-- A function that vanishes at `τ₀` with slope `κ` has the sign of `κ (τ - τ₀)` near `τ₀`, by a
margin. -/
lemma eventually_margin_of_hasDerivAt {β : ℝ → ℝ} {κ τ₀ : ℝ} (hκ : κ ≠ 0)
    (hd : HasDerivAt β κ τ₀) (h0 : β τ₀ = 0) :
    ∀ᶠ τ in 𝓝 τ₀, (0 < κ * (τ - τ₀) → |κ| * |τ - τ₀| ≤ 2 * β τ) ∧
      (κ * (τ - τ₀) < 0 → β τ < 0) := by
  have hlo : ∀ᶠ τ in 𝓝 τ₀, |β τ - (τ - τ₀) * κ| ≤ |κ| / 2 * |τ - τ₀| :=
    ((hasDerivAt_iff_isLittleO.1 hd).def (by positivity : 0 < |κ| / 2)).mono fun τ h => by
      simpa [h0] using h
  filter_upwards [hlo] with τ h
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · have : |κ| * |τ - τ₀| = κ * (τ - τ₀) := by rw [← abs_mul, abs_of_pos hs]
    linarith
  · have : |κ| * |τ - τ₀| = -(κ * (τ - τ₀)) := by rw [← abs_mul, abs_of_neg hs]
    linarith

/-- A function that vanishes at `τ₀` and is differentiable there has a square that is eventually
below any positive multiple of `|τ - τ₀|`. -/
lemma eventually_sq_lt_of_differentiableAt {η : ℝ → ℝ} {τ₀ k : ℝ} (hk : 0 < k)
    (hd : DifferentiableAt ℝ η τ₀) (h0 : η τ₀ = 0) :
    ∀ᶠ τ in 𝓝 τ₀, τ ≠ τ₀ → η τ ^ 2 < k * |τ - τ₀| := by
  obtain ⟨C, hC, hev⟩ := hd.isBigO_sub.exists_pos
  have hsmall : ∀ᶠ τ in 𝓝 τ₀, C ^ 2 * |τ - τ₀| < k := by
    have : Tendsto (fun τ => C ^ 2 * |τ - τ₀|) (𝓝 τ₀) (𝓝 (C ^ 2 * |τ₀ - τ₀|)) :=
      (continuous_const.mul ((continuous_id.sub continuous_const).abs)).tendsto τ₀
    exact this.eventually (gt_mem_nhds (by simpa using hk))
  filter_upwards [hev.bound, hsmall] with τ hη hs hne
  have hη' : |η τ| ≤ C * |τ - τ₀| := by simpa [h0] using hη
  calc η τ ^ 2 = |η τ| ^ 2 := (sq_abs _).symm
    _ ≤ (C * |τ - τ₀|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hη' 2
    _ = C ^ 2 * |τ - τ₀| * |τ - τ₀| := by ring
    _ < k * |τ - τ₀| := mul_lt_mul_of_pos_right hs (abs_pos.2 (sub_ne_zero.2 hne))

/-- Near a point where two moving curves touch to first order and are pulled apart by the time,
they meet nowhere on one side in time and twice, in opposite senses, on the other. -/
theorem exists_tangency_unfolding {f g : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {τ₀ s₀ t₀ c : ℝ} {v : ℝ × ℝ} (h₀ : f (τ₀, s₀) = g (τ₀, t₀))
    (hv : v = partialParam g (τ₀, t₀)) (hv0 : v ≠ 0) (hc : partialParam f (τ₀, s₀) = c • v)
    (h₂ : v.1 * ((partialParam (partialParam f) (τ₀, s₀)).2 -
        c ^ 2 * (partialParam (partialParam g) (τ₀, t₀)).2) -
      v.2 * ((partialParam (partialParam f) (τ₀, s₀)).1 -
        c ^ 2 * (partialParam (partialParam g) (τ₀, t₀)).1) ≠ 0)
    (hτ : v.1 * ((partialTime f (τ₀, s₀)).2 - (partialTime g (τ₀, t₀)).2) -
      v.2 * ((partialTime f (τ₀, s₀)).1 - (partialTime g (τ₀, t₀)).1) ≠ 0) :
    ∀ ε > 0, ∃ δ ρ κ : ℝ, 0 < δ ∧ δ ≤ ε ∧ 0 < ρ ∧ ρ ≤ ε ∧ κ ≠ 0 ∧ ∀ᶠ τ in 𝓝 τ₀,
      (0 < κ * (τ - τ₀) → ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ),
        f (τ, s) ≠ g (τ, t)) ∧
      (τ = τ₀ → ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ),
        f (τ, s) = g (τ, t) → s = s₀ ∧ t = t₀) ∧
      (κ * (τ - τ₀) < 0 → ∃ a b a' b', a ∈ Icc (s₀ - δ) (s₀ + δ) ∧ b ∈ Icc (s₀ - δ) (s₀ + δ) ∧
        a' ∈ Icc (t₀ - ρ) (t₀ + ρ) ∧ b' ∈ Icc (t₀ - ρ) (t₀ + ρ) ∧ a < b ∧
        f (τ, a) = g (τ, a') ∧ f (τ, b) = g (τ, b') ∧
        ((partialParam f (τ, a)).1 * (partialParam g (τ, a')).2 -
            (partialParam f (τ, a)).2 * (partialParam g (τ, a')).1) *
          ((partialParam f (τ, b)).1 * (partialParam g (τ, b')).2 -
            (partialParam f (τ, b)).2 * (partialParam g (τ, b')).1) < 0 ∧
        ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ),
          f (τ, s) = g (τ, t) → s = a ∧ t = a' ∨ s = b ∧ t = b') := by
  intro ε hε
  set f₁ := partialParam f
  set g₁ := partialParam g
  set f₂ := partialParam f₁
  set g₂ := partialParam g₁
  have hf₁ : ContDiff ℝ ∞ f₁ := contDiff_partialParam hf
  have hg₁ : ContDiff ℝ ∞ g₁ := contDiff_partialParam hg
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, 0 < σ * (v.1 * ((f₂ (τ₀, s₀)).2 - c ^ 2 * (g₂ (τ₀, t₀)).2) -
      v.2 * ((f₂ (τ₀, s₀)).1 - c ^ 2 * (g₂ (τ₀, t₀)).1)) := ⟨_, mul_self_pos.2 h₂⟩
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  -- coordinates along and across the common tangent
  let X : ℝ × ℝ →L[ℝ] ℝ :=
    v.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  let Y : ℝ × ℝ →L[ℝ] ℝ :=
    σ • (v.1 • ContinuousLinearMap.snd ℝ ℝ ℝ - v.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hX : ∀ w, X w = v.1 * w.1 + v.2 * w.2 := fun w => by simp [X]
  have hY : ∀ w, Y w = σ * (v.1 * w.2 - v.2 * w.1) := fun w => by simp [Y]
  have hcomb : ∀ p q : ℝ × ℝ, X p = X q → Y p = Y q → p = q := fun p q e₁ e₂ => sub_eq_zero.1 <|
    eq_zero_of_clm_eq_zero hv0 (by rw [← hX, map_sub, e₁, sub_self])
      ((mul_eq_zero.1 (show σ * _ = 0 by rw [← hY, map_sub, e₂, sub_self])).resolve_left hσ0)
  have hXv : 0 < X v := by
    rw [hX]
    rcases not_and_or.1 (fun h : v.1 = 0 ∧ v.2 = 0 => hv0 (Prod.ext h.1 h.2)) with h | h
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg v.2]
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg v.1]
  have hYv : Y v = 0 := by rw [hY]; ring
  -- the parameter of the second curve below a point of the first
  let G : (ℝ × ℝ) × ℝ → ℝ := fun z => X (g (z.1.1, z.2)) - X (f z.1)
  have hG : ContDiff ℝ ∞ G := (X.contDiff.comp (hg.comp
    ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))).sub
    (X.contDiff.comp (hf.comp contDiff_fst))
  have hG₀ : G ((τ₀, s₀), t₀) = 0 := by simp [G, h₀]
  have hGat : ContDiffAt ℝ ∞ G ((τ₀, s₀), t₀) := hG.contDiffAt
  have hGd : fderiv ℝ G ((τ₀, s₀), t₀) ((0 : ℝ × ℝ), (1 : ℝ)) = X v := by
    have h1 : HasDerivAt (fun u => G ((τ₀, s₀), t₀ + u)) (fderiv ℝ G ((τ₀, s₀), t₀) ((0 : ℝ × ℝ), (1 : ℝ)))
        0 := by
      have hF := (hG.differentiable (by simp) ((τ₀, s₀), t₀ + 0)).hasFDerivAt
      have hline : HasDerivAt (fun u : ℝ => (((τ₀, s₀), t₀ + u) : (ℝ × ℝ) × ℝ))
          ((0 : ℝ × ℝ), (1 : ℝ)) 0 :=
        (hasDerivAt_const (0 : ℝ) (τ₀, s₀)).prodMk ((hasDerivAt_id (0 : ℝ)).const_add t₀)
      simpa [Function.comp_def] using hF.comp_hasDerivAt (0 : ℝ) hline
    have h2 : HasDerivAt (fun u => G ((τ₀, s₀), t₀ + u)) (X v) 0 := by
      have h3 : HasDerivAt (fun u => X (g (τ₀, t₀ + u))) (X v) 0 := by
        simpa [hv, Function.comp_def] using (hasDerivAt_clm_param hg X τ₀ (t₀ + 0)).comp (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).const_add t₀)
      exact h3.sub_const (X (f (τ₀, s₀)))
    exact h1.unique h2
  have hinv : (fderiv ℝ G ((τ₀, s₀), t₀) ∘L .inr ℝ (ℝ × ℝ) ℝ).IsInvertible :=
    ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (X v) hXv.ne'), by
      ext
      simp [← hGd]⟩
  set T := hGat.implicitFunction (by simp) hinv
  have hT₀ : T (τ₀, s₀) = t₀ := hGat.implicitFunction_apply_self (by simp) hinv
  have hTc : ContDiffAt ℝ ∞ T (τ₀, s₀) := hGat.contDiffAt_implicitFunction (by simp) hinv
  have hTeq : ∀ᶠ q in 𝓝 (τ₀, s₀), X (g (q.1, T q)) = X (f q) :=
    (hGat.eventually_apply_implicitFunction (by simp) hinv).mono fun q h =>
      sub_eq_zero.1 (h.trans hG₀)
  have hTd : ∀ᶠ q in 𝓝 (τ₀, s₀), DifferentiableAt ℝ T q :=
    ((hTc.of_le (show ((1 : ℕ) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)).eventually (by simp)).mono
      fun q hq => hq.differentiableAt (by simp)
  -- the height of the first curve over the second, with its derivatives
  let h : ℝ × ℝ → ℝ := fun q => Y (f q) - Y (g (q.1, T q))
  let p : ℝ × ℝ → ℝ := fun q => X (f₁ q) / X (g₁ (q.1, T q))
  let D₁ : ℝ × ℝ → ℝ := fun q => Y (f₁ q) - Y (g₁ (q.1, T q)) * p q
  let D₂ : ℝ × ℝ → ℝ := fun q => Y (f₂ q) - (Y (g₂ (q.1, T q)) * p q * p q +
    Y (g₁ (q.1, T q)) * ((X (f₂ q) * X (g₁ (q.1, T q)) -
      X (f₁ q) * (X (g₂ (q.1, T q)) * p q)) / X (g₁ (q.1, T q)) ^ 2))
  have hqT : ContinuousAt (fun q : ℝ × ℝ => (q.1, T q)) (τ₀, s₀) :=
    continuousAt_fst.prodMk hTc.continuousAt
  have hXg₁ : Continuous fun q => X (g₁ q) := X.continuous.comp hg₁.continuous
  have hp₀ : p (τ₀, s₀) = c := by
    simp only [p, hT₀, hc, ← hv, map_smul, smul_eq_mul]
    field_simp
  have hD₂ : 0 < D₂ (τ₀, s₀) := by
    have : D₂ (τ₀, s₀) = Y (f₂ (τ₀, s₀)) - c * c * Y (g₂ (τ₀, t₀)) := by
      simp only [D₂, hT₀, hp₀, ← hv, hYv, zero_mul, add_zero]
      ring
    rw [this, hY, hY]
    linarith
  have hD₂c : ContinuousAt D₂ (τ₀, s₀) := by
    have hne : X (g₁ ((τ₀, s₀).1, T (τ₀, s₀))) ≠ 0 := by
      simp only [hT₀, ← hv]
      exact hXv.ne'
    have hY₂ : Continuous fun q => Y (g₂ q) :=
      Y.continuous.comp (contDiff_partialParam hg₁).continuous
    have hX₂ : Continuous fun q => X (g₂ q) :=
      X.continuous.comp (contDiff_partialParam hg₁).continuous
    have hY₁ : Continuous fun q => Y (g₁ q) := Y.continuous.comp hg₁.continuous
    have hX1 : Continuous fun q => X (f₁ q) := X.continuous.comp hf₁.continuous
    have hX2 : Continuous fun q => X (f₂ q) :=
      X.continuous.comp (contDiff_partialParam hf₁).continuous
    have hY2 : Continuous fun q => Y (f₂ q) :=
      Y.continuous.comp (contDiff_partialParam hf₁).continuous
    have hpc : ContinuousAt p (τ₀, s₀) :=
      hX1.continuousAt.div (hXg₁.continuousAt.comp hqT) hne
    refine hY2.continuousAt.sub ((((hY₂.continuousAt.comp hqT).mul hpc).mul hpc).add
      ((hY₁.continuousAt.comp hqT).mul (ContinuousAt.div ?_ ?_ (pow_ne_zero 2 hne))))
    · exact (hX2.continuousAt.mul (hXg₁.continuousAt.comp hqT)).sub
        (hX1.continuousAt.mul ((hX₂.continuousAt.comp hqT).mul hpc))
    · exact (hXg₁.continuousAt.comp hqT).pow 2
  set m := D₂ (τ₀, s₀) / 2 with hmdef
  have hm : 0 < m := half_pos hD₂
  -- windows
  obtain ⟨ρ, hρ, hρε, hgX⟩ : ∃ ρ > 0, ρ ≤ ε ∧ ∀ᶠ τ in 𝓝 τ₀,
      ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ), 0 < X (g₁ (τ, t)) := by
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
      (hXg₁.continuousAt.eventually (lt_mem_nhds (show 0 < X (g₁ (τ₀, t₀)) from hv ▸ hXv)))
    refine ⟨min ε (r / 2), lt_min hε (half_pos hr), min_le_left _ _, ?_⟩
    filter_upwards [Metric.ball_mem_nhds τ₀ hr] with τ hτ t ht
    refine hball _ ?_
    rw [← ball_prod_same]
    refine ⟨hτ, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, min_le_right ε (r / 2)]
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (show ∀ᶠ q in 𝓝 (τ₀, s₀), T q ∈ Ioo (t₀ - ρ) (t₀ + ρ) ∧ X (g (q.1, T q)) = X (f q) ∧
      DifferentiableAt ℝ T q ∧ m ≤ D₂ q ∧ 0 < X (g₁ (q.1, T q)) from
      (hTc.continuousAt.eventually (isOpen_Ioo.mem_nhds (by
        simp only [hT₀, mem_Ioo]; constructor <;> linarith))).and (hTeq.and (hTd.and
      ((hD₂c.eventually (eventually_ge_nhds (by linarith))).and
        ((hXg₁.continuousAt.comp hqT).eventually (lt_mem_nhds (by
          show 0 < X (g₁ (τ₀, T (τ₀, s₀)))
          rw [hT₀, ← hv]; exact hXv)))))))
  obtain ⟨δ, hδ, hδε, hδr⟩ : ∃ δ > 0, δ ≤ ε ∧ δ < r :=
    ⟨min ε (r / 2), lt_min hε (half_pos hr), min_le_left _ _,
      (min_le_right _ _).trans_lt (half_lt_self hr)⟩
  set κ := Y (partialTime f (τ₀, s₀)) - Y (partialTime g (τ₀, t₀)) with hκdef
  have hκ : κ ≠ 0 := by
    rw [hκdef, hY, hY]
    intro h
    exact hτ ((mul_eq_zero.1 (show σ * _ = 0 by rw [← h]; ring)).resolve_left hσ0)
  refine ⟨δ, ρ, κ, hδ, hδε, hρ, hρε, hκ, ?_⟩
  -- derivatives inside the box
  have hderiv : ∀ q ∈ Metric.ball (τ₀, s₀) r,
      HasDerivAt (fun u => T (q.1, u)) (p q) q.2 ∧
      HasDerivAt (fun u => h (q.1, u)) (D₁ q) q.2 ∧
      HasDerivAt (fun u => D₁ (q.1, u)) (D₂ q) q.2 := by
    rintro ⟨τ, s⟩ hq
    obtain ⟨-, -, hTq, -, hpos⟩ := hball _ hq
    have hnear : ∀ᶠ u in 𝓝 s, (τ, u) ∈ Metric.ball (τ₀, s₀) r :=
      (Continuous.prodMk_right τ).continuousAt.eventually (Metric.isOpen_ball.mem_nhds hq)
    have hT' := hasDerivAt_param hTq
    have hgT : ∀ (L : ℝ × ℝ →L[ℝ] ℝ) {k : ℝ × ℝ → ℝ × ℝ}, ContDiff ℝ ∞ k →
        HasDerivAt (fun u => L (k (τ, T (τ, u))))
          (L (partialParam k (τ, T (τ, s))) * partialParam T (τ, s)) s :=
      fun L k hk => HasDerivAt.comp (h₂ := fun u => L (k (τ, u))) (h := fun u => T (τ, u)) s
        (hasDerivAt_clm_param hk L τ (T (τ, s))) hT'
    have hTp : partialParam T (τ, s) = p (τ, s) := by
      have e := ((hgT X hg).congr_of_eventuallyEq (hnear.mono fun u hu =>
        ((hball _ hu).2.1).symm)).unique (hasDerivAt_clm_param hf X τ s)
      simp only [p]
      rw [eq_div_iff hpos.ne', mul_comm]
      exact e
    rw [hTp] at hT'
    refine ⟨hT', ?_, ?_⟩
    · exact (hasDerivAt_clm_param hf Y τ s).sub (hTp ▸ hgT Y hg)
    · have hp' : HasDerivAt (fun u => p (τ, u)) ((X (f₂ (τ, s)) * X (g₁ (τ, T (τ, s))) -
          X (f₁ (τ, s)) * (X (g₂ (τ, T (τ, s))) * p (τ, s))) / X (g₁ (τ, T (τ, s))) ^ 2) s :=
        (hasDerivAt_clm_param hf₁ X τ s).div (hTp ▸ hgT X hg₁) hpos.ne'
      exact (hasDerivAt_clm_param hf₁ Y τ s).sub ((hTp ▸ hgT Y hg₁).mul hp')
  have hbox : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), (τ₀, s) ∈ Metric.ball (τ₀, s₀) r := fun s hs => by
    rw [← ball_prod_same]
    refine ⟨Metric.mem_ball_self hr, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  have hboxev : ∀ᶠ τ in 𝓝 τ₀, ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), (τ, s) ∈ Metric.ball (τ₀, s₀) r := by
    filter_upwards [Metric.ball_mem_nhds τ₀ hr] with τ hτ s hs
    rw [← ball_prod_same]
    refine ⟨hτ, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  have hmem : s₀ ∈ Icc (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
  -- values and slopes at the middle of the window
  have hTτ : HasDerivAt (fun τ => T (τ, s₀)) (partialTime T (τ₀, s₀)) τ₀ := by
    simpa using hasDerivAt_along (hasDerivAt_const τ₀ s₀) (hTc.differentiableAt (by simp))
  have hb : HasDerivAt (fun τ => h (τ, s₀)) κ τ₀ := by
    refine ((Y.hasFDerivAt.comp_hasDerivAt τ₀
      (hasDerivAt_along (hasDerivAt_const τ₀ s₀) (hf.differentiable (by simp) _))).sub
      (Y.hasFDerivAt.comp_hasDerivAt τ₀
      (hasDerivAt_along hTτ (hg.differentiable (by simp) _)))).congr_deriv ?_
    rw [hT₀, zero_smul, add_zero, map_add, map_smul, show partialParam g (τ₀, t₀) = v from hv.symm,
      hYv]
    simp [κ]
  have hb₀ : h (τ₀, s₀) = 0 := by simp [h, hT₀, h₀]
  have he₀ : D₁ (τ₀, s₀) = 0 := by
    simp only [D₁, hT₀, hc, map_smul, ← hv, hYv]
    simp
  have he : DifferentiableAt ℝ (fun τ => D₁ (τ, s₀)) τ₀ := by
    have hd : ∀ (L : ℝ × ℝ →L[ℝ] ℝ),
        DifferentiableAt ℝ (fun τ => L (f₁ (τ, s₀))) τ₀ ∧
        DifferentiableAt ℝ (fun τ => L (g₁ (τ, T (τ, s₀)))) τ₀ := fun L =>
      ⟨(L.hasFDerivAt.comp_hasDerivAt τ₀ (hasDerivAt_along (hasDerivAt_const τ₀ s₀)
        (hf₁.differentiable (by simp) _))).differentiableAt,
       (L.hasFDerivAt.comp_hasDerivAt τ₀ (hasDerivAt_along hTτ
        (hg₁.differentiable (by simp) _))).differentiableAt⟩
    refine (hd Y).1.sub ((hd Y).2.mul ((hd X).1.div (hd X).2 ?_))
    simp only [hT₀, ← hv]
    exact hXv.ne'
  -- at the ends of the window the first curve lies above
  have hlow₀ : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), m / 2 * (s - s₀) ^ 2 ≤ h (τ₀, s) := by
    intro s hs
    have hd₀ : ∀ u ∈ Icc (s₀ - δ) (s₀ + δ), HasDerivAt (fun u => h (τ₀, u)) (D₁ (τ₀, u)) u :=
      fun u hu => (hderiv _ (hbox u hu)).2.1
    have hd₁ : ∀ u ∈ Icc (s₀ - δ) (s₀ + δ), HasDerivAt (fun u => D₁ (τ₀, u)) (D₂ (τ₀, u)) u :=
      fun u hu => (hderiv _ (hbox u hu)).2.2
    have := le_of_le_secondDeriv hmem hd₀ hd₁ (fun u hu => (hball _ (hbox u hu)).2.2.2.1) hs
    rw [hb₀, he₀] at this
    linarith
  have hends : ∀ s ∈ ({s₀ - δ, s₀ + δ} : Set ℝ), ∀ᶠ τ in 𝓝 τ₀, 0 < h (τ, s) := by
    intro s hs
    have hs' : s ∈ Icc (s₀ - δ) (s₀ + δ) := by
      rcases hs with rfl | rfl <;> constructor <;> linarith
    have hpos : 0 < h (τ₀, s) := lt_of_lt_of_le (by
      rcases hs with rfl | rfl <;> simp <;> positivity) (hlow₀ s hs')
    have hTs : ContinuousAt (fun τ => T (τ, s)) τ₀ :=
      (hball _ (hbox s hs')).2.2.1.continuousAt.comp (f := fun τ => (τ, s))
        (continuousAt_id.prodMk continuousAt_const)
    exact (((Y.continuous.comp hf.continuous).continuousAt.comp (f := fun τ => (τ, s))
      (continuousAt_id.prodMk continuousAt_const)).sub
      ((Y.continuous.comp hg.continuous).continuousAt.comp (f := fun τ => (τ, T (τ, s)))
      (continuousAt_id.prodMk hTs))).eventually (lt_mem_nhds hpos)
  filter_upwards [hboxev, hgX, eventually_margin_of_hasDerivAt hκ hb hb₀,
    eventually_sq_lt_of_differentiableAt (mul_pos hm (abs_pos.2 hκ)) he he₀,
    hends _ (Or.inl rfl), hends _ (Or.inr rfl)] with τ hbx hgX hmar hsq hl hr'
  -- meetings are the zeros of the height
  have hgm : StrictMonoOn (fun t => X (g (τ, t))) (Icc (t₀ - ρ) (t₀ + ρ)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun u _ => (hasDerivAt_clm_param hg X τ u).continuousAt.continuousWithinAt) fun u hu => by
        rw [(hasDerivAt_clm_param hg X τ u).deriv]
        exact hgX u (interior_subset hu)
  have hiff : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ),
      f (τ, s) = g (τ, t) ↔ t = T (τ, s) ∧ h (τ, s) = 0 := by
    intro s hs t ht
    obtain ⟨hTm, hTe, -⟩ := hball _ (hbx s hs)
    constructor
    · intro heq
      have : t = T (τ, s) := hgm.injOn ht (Ioo_subset_Icc_self hTm) (by simp [hTe, heq])
      subst this
      exact ⟨rfl, by simp [h, heq]⟩
    · rintro ⟨rfl, h0⟩
      exact hcomb _ _ hTe.symm (sub_eq_zero.1 h0)
  have hh : ∀ u ∈ Icc (s₀ - δ) (s₀ + δ), HasDerivAt (fun u => h (τ, u)) (D₁ (τ, u)) u :=
    fun u hu => (hderiv _ (hbx u hu)).2.1
  have hh₁ : ∀ u ∈ Icc (s₀ - δ) (s₀ + δ), HasDerivAt (fun u => D₁ (τ, u)) (D₂ (τ, u)) u :=
    fun u hu => (hderiv _ (hbx u hu)).2.2
  refine ⟨fun hside s hs t ht heq => ?_, fun hτeq s hs t ht heq => ?_, fun hside => ?_⟩
  · have hne : τ ≠ τ₀ := fun e => by simp [e] at hside
    have h0 := ((hiff s hs t ht).1 heq).2
    have hlow := le_of_le_secondDeriv hmem hh hh₁
      (fun u hu => (hball _ (hbx u hu)).2.2.2.1) hs
    have hkey : m * (|κ| * |τ - τ₀|) ≤ m * (2 * h (τ, s₀)) :=
      mul_le_mul_of_nonneg_left (hmar.1 hside) hm.le
    have := pos_of_quadratic_le hm hlow ((hsq hne).trans_le (by linarith))
    linarith
  · subst hτeq
    obtain ⟨ht', h0⟩ := (hiff s hs t ht).1 heq
    have hlow := hlow₀ s hs
    rw [h0] at hlow
    have hs0 : s = s₀ := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (nonpos_of_mul_nonpos_right hlow (half_pos hm)) (sq_nonneg _)))
    exact ⟨hs0, by rw [ht', hs0, hT₀]⟩
  · obtain ⟨a, b, ha₀, hab, hb₀', hza, hzb, hda, hdb, huniq⟩ := existsUnique_two_zeros
      (c := s₀) ⟨by linarith, by linarith⟩ hh hh₁
      (fun u hu => hm.trans_le (hball _ (hbx u hu)).2.2.2.1) hl hr' (hmar.2 hside)
    have ha : a ∈ Icc (s₀ - δ) (s₀ + δ) := ⟨ha₀, by linarith⟩
    have hbm : b ∈ Icc (s₀ - δ) (s₀ + δ) := ⟨by linarith, hb₀'⟩
    have hTa := Ioo_subset_Icc_self (hball _ (hbx a ha)).1
    have hTb := Ioo_subset_Icc_self (hball _ (hbx b hbm)).1
    refine ⟨a, b, T (τ, a), T (τ, b), ha, hbm, hTa, hTb, hab, (hiff a ha _ hTa).2 ⟨rfl, hza⟩,
      (hiff b hbm _ hTb).2 ⟨rfl, hzb⟩, ?_, fun s hs t ht heq => ?_⟩
    · have key : ∀ u ∈ Icc (s₀ - δ) (s₀ + δ), σ * X v *
          ((f₁ (τ, u)).1 * (g₁ (τ, T (τ, u))).2 - (f₁ (τ, u)).2 * (g₁ (τ, T (τ, u))).1) =
          -(X (g₁ (τ, T (τ, u))) * D₁ (τ, u)) := by
        intro u hu
        have hne := (hball _ (hbx u hu)).2.2.2.2.ne'
        simp only [D₁, p]
        field_simp
        simp only [hX, hY]
        ring
      have hxa := (hball _ (hbx a ha)).2.2.2.2
      have hxb := (hball _ (hbx b hbm)).2.2.2.2
      have hprod : -(X (g₁ (τ, T (τ, a))) * D₁ (τ, a)) * -(X (g₁ (τ, T (τ, b))) * D₁ (τ, b)) < 0 :=
        mul_neg_of_pos_of_neg (neg_pos.2 (mul_neg_of_pos_of_neg hxa hda))
          (neg_neg_of_pos (mul_pos hxb hdb))
      rw [← key a ha, ← key b hbm] at hprod
      by_contra hcon
      have := mul_nonneg (mul_self_nonneg (σ * X v)) (not_lt.1 hcon)
      linarith
    · obtain ⟨rfl, h0⟩ := (hiff s hs t ht).1 heq
      exact (huniq s hs h0).imp (fun e => ⟨e, e ▸ rfl⟩) fun e => ⟨e, e ▸ rfl⟩

end Canon
