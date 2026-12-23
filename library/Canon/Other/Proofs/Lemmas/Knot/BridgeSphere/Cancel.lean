import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Cancel.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Cancelling a saddle against the maximum of its lobe

On a region where a function of the plane has only two critical points, a saddle and the maximum
of a compact lobe at it, while a second component of the values above that at the saddle reaches
the saddle, the function can be lowered on a compact part of the region so that no critical point
is left: it is replaced by its smooth minimum with a slope falling from the second component
through the lobe.

## Main statements

* `Canon.BridgeSphere.exists_cancellation`
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Metric Real

namespace Canon.BridgeSphere

/-- A smooth ramp: zero up to `0`, of slope one from `κ` on, and below the positive part. -/
lemma exists_ramp {κ : ℝ} (hκ : 0 < κ) :
    ∃ Ψ : ℝ → ℝ, ContDiff ℝ ∞ Ψ ∧ (∀ u ≤ 0, Ψ u = 0) ∧ (∀ u, 0 ≤ Ψ u ∧ Ψ u ≤ max u 0) ∧
      ∀ u, ∃ w ∈ Icc (0 : ℝ) 1, HasDerivAt Ψ w u ∧ (u ≤ 0 → w = 0) ∧ (κ ≤ u → w = 1) := by
  set g : ℝ → ℝ := fun v => smoothTransition (v / κ)
  have hg : ContDiff ℝ ∞ g := smoothTransition.contDiff.comp (contDiff_id.div_const κ)
  set Ψ : ℝ → ℝ := fun u => ∫ v in (0 : ℝ)..u, g v
  have hd : ∀ u, HasDerivAt Ψ (g u) u := fun u => hg.continuous.integral_hasStrictDerivAt 0 u
    |>.hasDerivAt
  have hΨ0 : Ψ 0 = 0 := intervalIntegral.integral_same
  have hz : ∀ v ≤ 0, g v = 0 := fun v hv =>
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hv hκ.le)
  have hneg : ∀ u ≤ 0, Ψ u = 0 := fun u hu => by
    have : ∫ v in (0 : ℝ)..u, g v = ∫ _ in (0 : ℝ)..u, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun v hv => hz v ?_
      rw [uIcc_of_ge hu] at hv
      exact hv.2
    simpa using this
  have hmono : Monotone Ψ := monotone_of_hasDerivAt_nonneg hd fun u => smoothTransition.nonneg _
  have hmono' : Monotone fun u => u - Ψ u :=
    monotone_of_hasDerivAt_nonneg (fun u => (hasDerivAt_id u).sub (hd u))
      fun u => sub_nonneg.2 (smoothTransition.le_one _)
  refine ⟨Ψ, contDiff_infty_iff_deriv.2 ⟨fun u => (hd u).differentiableAt, ?_⟩, hneg,
    fun u => ?_, fun u => ⟨g u, ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩, hd u,
      hz u, fun hu => smoothTransition.one_of_one_le ((one_le_div hκ).2 hu)⟩⟩
  · rwa [show deriv Ψ = g from funext fun u => (hd u).deriv]
  · rcases le_total u 0 with hu | hu
    · simp [hneg u hu, hu]
    · refine ⟨hΨ0 ▸ hmono hu, ?_⟩
      have := hmono' hu
      simp only [hΨ0, sub_zero] at this
      exact le_max_of_le_left (by linarith)

variable {P : ℝ × ℝ → ℝ} {Om Dl : Set (ℝ × ℝ)} {m : ℝ × ℝ} {r : ℝ} {x : ℝ × ℝ}

namespace IsSaddleLobe

variable (h : IsSaddleLobe P Om Dl m r)
include h

lemma exists_rising (hx : x ∈ Om) (h0 : x ≠ 0) (hm : x ≠ m) :
    ∃ v ρ, 0 < ρ ∧ ball x ρ ⊆ Om ∧ ∀ y ∈ ball x ρ, 0 < fderiv ℝ P y v := by
  obtain ⟨v, hv⟩ : ∃ v, 0 < fderiv ℝ P x v := by
    by_contra! hle
    refine ((h.critical x hx).1 (ContinuousLinearMap.ext fun v => ?_)).elim h0 hm
    have h1 := hle v
    have h2 := hle (-v)
    rw [map_neg] at h2
    exact le_antisymm h1 (by simpa using h2)
  obtain ⟨ρ, hρ, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem (h.isOpen_domain.mem_nhds hx)
    (((h.chart.smooth.continuous_fderiv (by simp)).clm_apply continuous_const).continuousAt
      |>.eventually_const_lt hv))
  exact ⟨v, ρ, hρ, fun y hy => (hb hy).1, fun y hy => (hb hy).2⟩

/-- Values at the level of the saddle, off it, are limits of values above it. -/
lemma mem_closure_above (hx : x ∈ Om) (h0 : x ≠ 0) (hge : P 0 ≤ P x) :
    x ∈ closure {y ∈ Om | P 0 < P y} := by
  rcases hge.eq_or_lt with heq | hlt
  · have hm : x ≠ m := fun e => h.top_lt.ne (e ▸ heq)
    obtain ⟨v, ρ, hρ, hsub, hd⟩ := h.exists_rising hx h0 hm
    have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • v) v s := fun s => by
      simpa using ((hasDerivAt_id s).smul_const v).const_add x
    have hp : HasDerivAt (fun s : ℝ => P (x + s • v)) (fderiv ℝ P x v) 0 :=
      (h.chart.smooth.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        (hl 0) (by simp)
    have hev := (hasDerivAt_iff_tendsto_slope_zero.1 hp).eventually_const_lt (hd x (mem_ball_self hρ))
    rw [eventually_nhdsWithin_iff] at hev
    have ht : Tendsto (fun s : ℝ => x + s • v) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      simpa using (hl 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin, hev.filter_mono nhdsWithin_le_nhds,
      ht.eventually (ball_mem_nhds x hρ)] with s hs hs' hball
    refine ⟨hsub hball, ?_⟩
    have := hs' (ne_of_gt hs)
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at this
    rw [← heq] at this
    linarith [pos_of_mul_pos_right this (inv_nonneg.2 (le_of_lt hs))]
  · exact subset_closure ⟨hx, hlt⟩

/-- No other component of the values above that at the saddle reaches the closed lobe off it. -/
lemma notMem_closure_other (hx : x ∈ closure Dl) (h0 : x ≠ 0) :
    x ∉ closure ({y ∈ Om | P 0 < P y} \ closure Dl) := by
  intro hxO
  set S := {y ∈ Om | P 0 < P y}
  rcases (h.le_of_mem_closure hx).eq_or_lt with heq | hlt
  · have hxm : x ≠ m := fun e => h.top_lt.ne (e ▸ heq)
    obtain ⟨v, ρ, hρ, hsub, hd⟩ := h.exists_rising (h.closure_subset hx) h0 hxm
    -- shift a little along `v`
    set τ := ρ / (4 * (‖v‖ + 1))
    have hτ : 0 < τ := by positivity
    have hτv : ‖τ • v‖ ≤ ρ / 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg v]
    have hup : ∀ y, dist y x < ρ / 2 → ∀ u ∈ Icc (0 : ℝ) 1,
        y + u • (τ • v) ∈ ball x ρ := fun y hy u hu => by
      rw [mem_ball, dist_eq_norm]
      calc ‖y + u • (τ • v) - x‖ = ‖(y - x) + u • (τ • v)‖ := by abel_nf
        _ ≤ ‖y - x‖ + ‖u • (τ • v)‖ := norm_add_le _ _
        _ < ρ := by
          have : ‖u • (τ • v)‖ ≤ ‖τ • v‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
            exact mul_le_of_le_one_left (norm_nonneg _) hu.2
          rw [dist_eq_norm] at hy
          linarith
    have hinc : ∀ y, dist y x < ρ / 2 → StrictMonoOn (fun u : ℝ => P (y + u • (τ • v))) (Icc 0 1) :=
      fun y hy => by
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
        (h.chart.smooth.continuous.comp (by fun_prop)).continuousOn
        (f' := fun u => fderiv ℝ P (y + u • (τ • v)) (τ • v)) (fun u _ => ?_) fun u hu => ?_
      · exact ((h.chart.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
          (by simpa using ((hasDerivAt_id u).smul_const (τ • v)).const_add y)).hasDerivWithinAt
      · rw [interior_Icc] at hu
        rw [map_smul, smul_eq_mul]
        exact mul_pos hτ (hd _ (hup y hy u (Ioo_subset_Icc_self hu)))
    have hlt' : P 0 < P (x + τ • v) := by
      have := hinc x (by simpa using half_pos hρ) (left_mem_Icc.2 zero_le_one)
        (right_mem_Icc.2 zero_le_one) zero_lt_one
      simp only [zero_smul, add_zero, one_smul] at this
      linarith
    obtain ⟨ρ', hρ', hb'⟩ := Metric.mem_nhds_iff.1
      ((h.isOpen_domain.inter (isOpen_lt continuous_const h.chart.smooth.continuous)).mem_nhds
        (show x + τ • v ∈ Om ∩ {y | P 0 < P y} from
          ⟨hsub (by simpa using hup x (by simpa using half_pos hρ) 1 (right_mem_Icc.2 zero_le_one)),
            hlt'⟩))
    have hseg : ∀ y, dist y x < ρ / 2 → y ∈ S →
        IsPreconnected ((fun u : ℝ => y + u • (τ • v)) '' Icc 0 1) ∧
        (fun u : ℝ => y + u • (τ • v)) '' Icc 0 1 ⊆ S := fun y hy hyS => by
      refine ⟨isPreconnected_Icc.image _ (by fun_prop), ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨hsub (hup y hy u hu), hyS.2.trans_le ?_⟩
      have := (hinc y hy).monotoneOn (left_mem_Icc.2 zero_le_one) hu hu.1
      simpa using this
    obtain ⟨y, hyD, hy⟩ := Metric.mem_closure_iff.1 hx _ (lt_min (half_pos hρ) hρ')
    obtain ⟨z, ⟨hzS, hzD⟩, hz⟩ := Metric.mem_closure_iff.1 hxO _ (lt_min (half_pos hρ) hρ')
    rw [dist_comm] at hy hz
    obtain ⟨hy1, hy2⟩ := lt_min_iff.1 hy
    obtain ⟨hz1, hz2⟩ := lt_min_iff.1 hz
    obtain ⟨hTy, hTyS⟩ := hseg y hy1 (h.lobe_subset hyD)
    obtain ⟨hTz, hTzS⟩ := hseg z hz1 hzS
    have hyend : y + τ • v ∈ Dl := by
      refine h.component _ hTy hTyS ⟨y, ⟨0, left_mem_Icc.2 zero_le_one, by simp⟩, hyD⟩ ?_
      exact ⟨1, right_mem_Icc.2 zero_le_one, by simp⟩
    have hzend : z + τ • v ∈ Dl := by
      refine h.component _ (convex_ball (x + τ • v) ρ').isPreconnected hb'
        ⟨y + τ • v, by simpa [mem_ball, dist_add_right] using hy2, hyend⟩ ?_
      simpa [mem_ball, dist_add_right] using hz2
    refine hzD (subset_closure (h.component _ hTz hTzS
      ⟨z + τ • v, ⟨1, right_mem_Icc.2 zero_le_one, by simp⟩, hzend⟩ ?_))
    exact ⟨0, left_mem_Icc.2 zero_le_one, by simp⟩
  · obtain ⟨z, hzO, hzD⟩ := mem_closure_iff.1 hxO Dl h.isOpen_lobe (h.mem_of_lt hx hlt)
    exact hzD.2 (subset_closure hzO)

lemma mem_or_mem_closure_other (hx : x ∈ Om) (h0 : x ≠ 0) (hge : P 0 ≤ P x) :
    x ∈ closure Dl ∨ x ∈ closure ({y ∈ Om | P 0 < P y} \ closure Dl) := by
  have := closure_mono (show {y ∈ Om | P 0 < P y} ⊆
    closure Dl ∪ ({y ∈ Om | P 0 < P y} \ closure Dl) by
      rw [union_sdiff_self]; exact subset_union_right) (h.mem_closure_above hx h0 hge)
  rw [closure_union, closure_closure] at this
  exact this

/-- A lobe can be lowered away. -/
theorem exists_lowering {lo : ℝ} (hlo : ∀ x ∈ Om, lo < P x) :
    ∃ d : ℝ × ℝ → ℝ, ContDiff ℝ ∞ d ∧ HasCompactSupport d ∧ tsupport d ⊆ Om ∧ (∀ x, d x ≤ 0) ∧
      (∀ x ∈ Om, lo < P x + d x) ∧ ∀ x ∈ Om, fderiv ℝ (P + d) x ≠ 0 := by
  obtain ⟨U₀, G, r₀, hr₀, hr₀r, hU₀, hKU₀, hBU₀, hGs, hGfst, hGne, hGanti⟩ := h.exists_slope
  have hP := h.chart.smooth
  set r₁ := r₀ / 2
  have hr₁ : 0 < r₁ := half_pos hr₀
  have hr₁r : r₁ < r := by simp only [r₁]; linarith
  have hr₁₀ : r₁ ≤ r₀ := by simp only [r₁]; linarith
  have hG0 : ∀ x ∈ closedBall (0 : ℝ × ℝ) r₀, G x = x.1 ∧ fderiv ℝ G x ≠ 0 := fun x hx => by
    refine ⟨(hGfst x hx).eq_of_nhds, ?_⟩
    rw [(hGfst x hx).fderiv_eq, fderiv_fst]
    intro e
    simpa using DFunLike.congr_fun e (1, 0)
  have hdGc := hGs.continuousOn_fderiv_of_isOpen hU₀ (by simp)
  set U := (U₀ ∩ (fderiv ℝ G) ⁻¹' {0}ᶜ) ∩ Om
  have hU : IsOpen U := (hdGc.isOpen_inter_preimage hU₀ isOpen_compl_singleton).inter h.isOpen_domain
  set O := {y ∈ Om | P 0 < P y} \ closure Dl
  set T := closure O \ ball (0 : ℝ × ℝ) r₁
  have hT : IsClosed T := isClosed_closure.sdiff isOpen_ball
  obtain ⟨W, hWo, hKW, hWU, hWc⟩ := exists_open_between_and_isCompact_closure h.compact
    (hU.inter hT.isOpen_compl) fun x hx => ⟨⟨⟨hKU₀ hx, hGne x hx⟩, h.closure_subset hx⟩, fun hxT =>
      h.notMem_closure_other hx (fun e => hxT.2 (e ▸ mem_ball_self hr₁)) hxT.1⟩
  set V₁ := W ∪ ball (0 : ℝ × ℝ) r₁
  have hBU : closedBall (0 : ℝ × ℝ) r₀ ⊆ U := fun x hx =>
    ⟨⟨hBU₀ hx, (hG0 x hx).2⟩, h.square (closedBall_subset_closedBall hr₀r.le hx)⟩
  have hV₁U : closure V₁ ⊆ U := by
    rw [closure_union]
    exact union_subset (fun x hx => (hWU hx).1)
      ((closure_ball_subset_closedBall).trans ((closedBall_subset_closedBall hr₁₀).trans hBU))
  have hV₁c : IsCompact (closure V₁) := by
    rw [closure_union]
    exact hWc.union ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall)
  have hGc : ContinuousOn G U := hGs.continuousOn.mono fun x hx => hx.1.1
  -- where the region will end the values are below that at the saddle
  set Fr := (closure W \ (W ∪ ball 0 r₁)) ∪ ((sphere (0 : ℝ × ℝ) r₁ ∩ {x | x.1 ≤ r₁ / 4}) \ W) ∪
    (closure W ∩ (sphere (0 : ℝ × ℝ) r₁ ∩ {x | 0 ≤ x.1}))
  have hFrc : IsCompact Fr :=
    ((hWc.diff (hWo.union isOpen_ball)).union (((isCompact_sphere _ _).inter_right
      (isClosed_le continuous_fst continuous_const)).diff hWo)).union
      (hWc.inter_right (isClosed_sphere.inter (isClosed_le continuous_const continuous_fst)))
  have hFrP : ∀ x ∈ Fr, P x < P 0 := by
    intro x hx
    by_contra! hge
    have hside : ∀ x, x ∈ closure W → r₁ ≤ ‖x‖ → x ∈ Om → P 0 ≤ P x → x ∈ closure Dl := by
      intro x hxW hn hxO hge
      refine (h.mem_or_mem_closure_other hxO (fun e => by rw [e, norm_zero] at hn; linarith)
        hge).resolve_right fun hc => (hWU hxW).2 ⟨hc, ?_⟩
      rw [mem_ball, dist_zero_right]; exact not_lt.2 hn
    rcases hx with (⟨hxW, hxn⟩ | ⟨⟨hxs, hxa⟩, hxn⟩) | ⟨hxW, hxs, hxa⟩
    · refine hxn (Or.inl (hKW (hside x hxW ?_ (hWU hxW).1.2 hge)))
      by_contra! hlt
      exact hxn (Or.inr (by rwa [mem_ball, dist_zero_right]))
    · rw [mem_sphere, dist_zero_right] at hxs
      have hb := h.chart.abs_snd_le (by linarith : ‖x‖ ≤ r) hge
      have ha : r₁ / 2 ≤ |x.1| := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hxs
        rcases max_choice |x.1| |x.2| with e | e <;> rw [e] at hxs <;> linarith
      have hneg : x.1 < 0 := by
        by_contra! hnn
        rw [abs_of_nonneg hnn] at ha
        simp only [mem_ofPred_eq] at hxa
        linarith
      refine hxn (hKW ((h.mem_or_mem_closure_other
        (h.square (mem_closedBall_zero_iff.2 (by linarith)))
        (fun e => by rw [e] at hneg; simp at hneg) hge).resolve_right fun hc => ?_))
      obtain ⟨y, ⟨hy1, hy2⟩, ⟨hyS, hyD⟩⟩ := mem_closure_iff.1 hc {y | y.1 < 0 ∧ ‖y‖ < r}
        ((isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_norm continuous_const))
        ⟨hneg, by linarith⟩
      exact hyD (subset_closure ((h.mem_iff y hy2.le hyS.2).2 hy1))
    · rw [mem_sphere, dist_zero_right] at hxs
      have hxD := hside x hxW hxs.ge (hWU hxW).1.2 hge
      have := (h.fst_neg hxD (by linarith) (fun e => by rw [e, norm_zero] at hxs; linarith)).1
      simp only [mem_ofPred_eq] at hxa
      linarith
  -- where the two differentials are opposite the values differ from that at the saddle
  set B : ℝ × ℝ → ℝ × ℝ := fun x =>
    (fderiv ℝ P x (1, 0) * fderiv ℝ G x (0, 1) - fderiv ℝ P x (0, 1) * fderiv ℝ G x (1, 0),
      fderiv ℝ P x (1, 0) * fderiv ℝ G x (1, 0) + fderiv ℝ P x (0, 1) * fderiv ℝ G x (0, 1))
  set Fc := (closure W \ ball 0 r₁) ∩ B ⁻¹' ({0} ×ˢ Iic 0)
  have hFcc : IsCompact Fc := by
    have hdP := hP.continuous_fderiv (by simp)
    have hB : ContinuousOn B (closure W \ ball 0 r₁) := by
      have hdG : ContinuousOn (fderiv ℝ G) (closure W \ ball 0 r₁) :=
        hdGc.mono fun x hx => (hWU hx.1).1.1.1
      have h1 : ∀ v, ContinuousOn (fun x => fderiv ℝ P x v) (closure W \ ball 0 r₁) := fun v =>
        (hdP.clm_apply continuous_const).continuousOn
      have h2 : ∀ v, ContinuousOn (fun x => fderiv ℝ G x v) (closure W \ ball 0 r₁) := fun v =>
        hdG.clm_apply continuousOn_const
      exact (((h1 _).mul (h2 _)).sub ((h1 _).mul (h2 _))).prodMk
        (((h1 _).mul (h2 _)).add ((h1 _).mul (h2 _)))
    exact (hWc.diff isOpen_ball).of_isClosed_subset
      (hB.preimage_isClosed_of_isClosed (hWc.diff isOpen_ball).isClosed
        (isClosed_singleton.prod isClosed_Iic)) inter_subset_left
  have hFcP : ∀ x ∈ Fc, 0 < |P x - P 0| := by
    rintro x ⟨⟨hxW, hxn⟩, hB1, hB2⟩
    rw [abs_pos, sub_ne_zero]
    intro he
    rw [mem_ball, dist_zero_right, not_lt] at hxn
    have h0 : x ≠ 0 := fun e => by rw [e, norm_zero] at hxn; linarith
    have hxK : x ∈ closure Dl := by
      refine (h.mem_or_mem_closure_other (hWU hxW).1.2 h0 he.ge).resolve_right fun hc =>
        (hWU hxW).2 ⟨hc, ?_⟩
      rwa [mem_ball, dist_zero_right, not_lt]
    have hxm : x ≠ m := fun e => h.top_lt.ne (e ▸ he.symm)
    simp only [B, mem_singleton_iff, sub_eq_zero, mem_Iic] at hB1 hB2
    set p := fderiv ℝ P x (1, 0)
    set q := fderiv ℝ P x (0, 1)
    have hpq : 0 < p ^ 2 + q ^ 2 := by
      by_contra! hle
      have hp : p = 0 := by nlinarith [sq_nonneg q]
      have hq : q = 0 := by nlinarith [sq_nonneg p]
      refine h.fderiv_ne_zero hxK h0 hxm (ContinuousLinearMap.ext fun v => ?_)
      rw [fderiv_apply_eq_partials]
      simp only [p, q] at hp hq
      simp [hp, hq]
    refine hGanti x hxK he h0 (-(p * fderiv ℝ G x (1, 0) + q * fderiv ℝ G x (0, 1)) / (p ^ 2 + q ^ 2))
      (div_nonneg (by linarith) hpq.le) (ContinuousLinearMap.ext fun v => ?_)
    rw [fderiv_apply_eq_partials (P := G), smul_apply, fderiv_apply_eq_partials (P := P), smul_eq_mul]
    field_simp
    linear_combination (v.2 * p - v.1 * q) * hB1
  obtain ⟨η₁, hη₁, hFr⟩ := hFrc.exists_forall_le' (f := fun x => P 0 - P x)
    (continuous_const.sub hP.continuous).continuousOn (a := 0) fun x hx => sub_pos.2 (hFrP x hx)
  obtain ⟨η₂, hη₂, hFc⟩ := hFcc.exists_forall_le' (f := fun x => |P x - P 0|)
    (hP.continuous.sub continuous_const).abs.continuousOn (a := 0) hFcP
  obtain ⟨Mg, hMg⟩ := hV₁c.exists_bound_of_continuousOn (hGc.mono hV₁U)
  have hMg0 : 0 ≤ Mg := le_trans (norm_nonneg _)
    (hMg 0 (subset_closure (Or.inr (mem_ball_self hr₁))))
  set E := min (min η₁ η₂) (min (P 0 - lo) (P m - P 0))
  have hE : 0 < E := lt_min (lt_min hη₁ hη₂)
    (lt_min (sub_pos.2 (hlo 0 (h.square (mem_closedBall_self h.chart.pos.le)))) (sub_pos.2 h.top_lt))
  obtain ⟨hE1, hE2⟩ := le_min_iff.1 (le_refl E)
  obtain ⟨hE11, hE12⟩ := le_min_iff.1 hE1
  obtain ⟨hE21, hE22⟩ := le_min_iff.1 hE2
  set t := min (min 1 (r₁ / 4)) (E / (2 * (3 + 4 * Mg)))
  have ht : 0 < t := lt_min (lt_min one_pos (by linarith)) (by positivity)
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have htr : t ≤ r₁ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have htE : t * (3 + 4 * Mg) < E := by
    have := (le_div_iff₀ (by positivity)).1 (min_le_right (min 1 (r₁ / 4)) (E / (2 * (3 + 4 * Mg))))
    nlinarith
  obtain ⟨Ψ, hΨs, hΨ0, hΨb, hΨd⟩ := exists_ramp (κ := t ^ 2) (by positivity)
  set L : ℝ × ℝ → ℝ := fun x => P 0 - t ^ 2 + 4 * t * G x
  have hLb : ∀ x ∈ closure V₁, |L x - P 0| + t ^ 2 < E := fun x hx => by
    have h1 : |4 * t * G x| ≤ 4 * t * Mg := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * t)]
      exact mul_le_mul_of_nonneg_left (hMg x hx) (by positivity)
    have h2 : |L x - P 0| ≤ t ^ 2 + |4 * t * G x| := by
      simp only [L]
      rw [show P 0 - t ^ 2 + 4 * t * G x - P 0 = -t ^ 2 + 4 * t * G x by ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg, abs_of_nonneg (sq_nonneg t)])
    have : t ^ 2 ≤ t := by rw [sq]; exact mul_le_of_le_one_left ht.le ht1
    nlinarith
  set R := closedBall (0 : ℝ × ℝ) r₁ ∩ {x | t ≤ x.1}
  set V := V₁ \ R
  have hVo : IsOpen V :=
    (hWo.union isOpen_ball).sdiff (isClosed_closedBall.inter (isClosed_le continuous_const continuous_fst))
  have hVsub : closure V ⊆ closure V₁ := closure_mono sdiff_subset
  have hLc : ∀ x ∈ closure V, ContinuousAt L x := fun x hx =>
    continuousAt_const.add (continuousAt_const.mul
      (hGc.continuousAt (hU.mem_nhds (hV₁U (hVsub hx)))))
  have hedge : ∀ x ∈ closure V, x ∉ V → P x < L x := by
    intro x hx hxV
    have hxV₁ := hVsub hx
    have hL1 := (abs_lt.1 (lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg t)) (hLb x hxV₁))).1
    have hax : ¬ (‖x‖ < r₁ ∧ t < x.1) := fun hh => by
      obtain ⟨y, ⟨hy1, hy2⟩, -, hyR⟩ := mem_closure_iff.1 hx {y | ‖y‖ < r₁ ∧ t < y.1}
        ((isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const continuous_fst)) hh
      exact hyR ⟨mem_closedBall_zero_iff.2 hy1.le, hy2.le⟩
    by_cases haxis : ‖x‖ ≤ r₁ ∧ x.1 = t
    · have := h.chart.le_add_sq (x := x) (by linarith [haxis.1])
      simp only [L, (hG0 x (mem_closedBall_zero_iff.2 (haxis.1.trans hr₁₀))).1, haxis.2] at this ⊢
      nlinarith
    suffices x ∈ Fr by linarith [hFr x this]
    by_cases hxV₁' : x ∈ V₁
    · obtain ⟨hxn, hxa⟩ : x ∈ R := not_not.1 fun hR => hxV ⟨hxV₁', hR⟩
      rw [mem_closedBall_zero_iff] at hxn
      simp only [mem_ofPred_eq] at hxa
      have hs : ‖x‖ = r₁ := hxn.eq_of_not_lt fun hlt => hax ⟨hlt,
        hxa.lt_of_ne fun e => haxis ⟨hxn, e.symm⟩⟩
      refine Or.inr ⟨subset_closure (hxV₁'.resolve_right ?_), mem_sphere_zero_iff_norm.2 hs,
        show 0 ≤ x.1 by linarith⟩
      rw [mem_ball, dist_zero_right]; linarith
    · obtain ⟨hxW, hxB⟩ := not_or.1 hxV₁'
      by_cases hcW : x ∈ closure W
      · exact Or.inl (Or.inl ⟨hcW, hxV₁'⟩)
      refine Or.inl (Or.inr ⟨⟨?_, ?_⟩, hxW⟩)
      · rw [closure_union] at hxV₁
        rw [mem_ball, dist_zero_right, not_lt] at hxB
        exact mem_sphere_zero_iff_norm.2
          (le_antisymm (mem_closedBall_zero_iff.1
            (closure_ball_subset_closedBall (hxV₁.resolve_left hcW))) hxB)
      · show x.1 ≤ r₁ / 4
        refine le_trans ?_ htr
        refine le_of_not_gt fun hlt => ?_
        obtain ⟨y, ⟨hy1, hy2⟩, hyV, hyR⟩ := mem_closure_iff.1 hx
          ((closure W)ᶜ ∩ {y | t < y.1})
          (isClosed_closure.isOpen_compl.inter (isOpen_lt continuous_const continuous_fst)) ⟨hcW, hlt⟩
        exact hyR ⟨ball_subset_closedBall (hyV.resolve_left fun hW => hy1 (subset_closure hW)),
          show t ≤ y.1 from le_of_lt hy2⟩
  set d : ℝ × ℝ → ℝ := V.indicator fun x => -Ψ (P x - L x)
  have hd0 : ∀ x, x ∉ V → d =ᶠ[𝓝 x] 0 := fun x hxV => by
    by_cases hx : x ∈ closure V
    · filter_upwards [(hP.continuous.continuousAt.sub (hLc x hx)).eventually_lt_const
        (sub_neg.2 (hedge x hx hxV))] with y hy
      by_cases hyV : y ∈ V
      · simp [d, indicator_of_mem hyV, hΨ0 (P y - L y) hy.le]
      · simp [d, indicator_of_notMem hyV]
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      exact indicator_of_notMem (fun hyV => hy (subset_closure hyV)) _
  have hLs : ∀ x ∈ V, ContDiffAt ℝ ∞ L x := fun x hx => contDiffAt_const.add (contDiffAt_const.mul
    (hGs.contDiffAt (hU₀.mem_nhds (hV₁U (hVsub (subset_closure hx))).1.1)))
  have hds : ContDiff ℝ ∞ d := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ V
    · refine ((hΨs.contDiffAt.comp x (hP.contDiffAt.sub (hLs x hx))).neg).congr_of_eventuallyEq ?_
      filter_upwards [hVo.mem_nhds hx] with y hy
      simp [d, indicator_of_mem hy]
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (hd0 x hx)
  have hdsupp : tsupport d ⊆ closure V := closure_mono support_indicator_subset
  refine ⟨d, hds,
    (hV₁c.of_isClosed_subset (isClosed_tsupport d) (hdsupp.trans hVsub)),
    fun x hx => (hV₁U (hVsub (hdsupp hx))).2, fun x => ?_, fun x hx => ?_, fun x hx hcrit => ?_⟩
  · by_cases hxV : x ∈ V
    · simp only [d, indicator_of_mem hxV, neg_nonpos]; exact (hΨb _).1
    · simp [d, indicator_of_notMem hxV]
  · by_cases hxV : x ∈ V
    · simp only [d, indicator_of_mem hxV]
      have h1 := (hΨb (P x - L x)).2
      have h2 := (abs_lt.1 (lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg t))
        (hLb x (hVsub (subset_closure hxV))))).1
      rcases max_choice (P x - L x) 0 with e | e <;> rw [e] at h1 <;> linarith [hlo x hx]
    · simpa [d, indicator_of_notMem hxV] using hlo x hx
  have h0V : (0 : ℝ × ℝ) ∈ V :=
    ⟨Or.inr (mem_ball_self hr₁), fun hR => absurd (show t ≤ 0 from hR.2) (not_le.2 ht)⟩
  have hmn := h.lt_norm_top
  have hmV : m ∈ V := ⟨Or.inl (hKW (subset_closure h.top_mem)), fun hR => by
    linarith [mem_closedBall_zero_iff.1 hR.1]⟩
  have hadd : fderiv ℝ (P + d) x = fderiv ℝ P x + fderiv ℝ d x :=
    fderiv_add (hP.differentiable (by simp) x) (hds.differentiable (by simp) x)
  rw [hadd] at hcrit
  by_cases hxV : x ∈ V
  swap
  · rw [(hd0 x hxV).fderiv_eq] at hcrit
    simp at hcrit
    exact ((h.critical x hx).1 hcrit).elim (fun e => hxV (e ▸ h0V)) (fun e => hxV (e ▸ hmV))
  obtain ⟨w, ⟨hw0, hw1⟩, hwd, hwlo, hwhi⟩ := hΨd (P x - L x)
  have hxV₁ := hVsub (subset_closure hxV)
  have hGd : HasFDerivAt G (fderiv ℝ G x) x :=
    ((hGs.contDiffAt (hU₀.mem_nhds (hV₁U hxV₁).1.1)).differentiableAt (by simp)).hasFDerivAt
  have hdd : ∀ v, fderiv ℝ d x v = -(w * (fderiv ℝ P x v - 4 * t * fderiv ℝ G x v)) := fun v => by
    have hcomp := (hwd.comp_hasFDerivAt x ((hP.differentiable (by simp) x).hasFDerivAt.sub
      ((hGd.const_mul (4 * t)).const_add (P 0 - t ^ 2)))).neg
    have he : d =ᶠ[𝓝 x] fun y => -Ψ (P y - L y) := by
      filter_upwards [hVo.mem_nhds hxV] with y hy
      simp [d, indicator_of_mem hy]
    rw [he.fderiv_eq, HasFDerivAt.fderiv (f := fun y => -Ψ (P y - L y)) hcomp]
    simp
  have hv : ∀ v, (1 - w) * fderiv ℝ P x v + w * (4 * t * fderiv ℝ G x v) = 0 := fun v => by
    have := DFunLike.congr_fun hcrit v
    simp [hdd] at this
    linarith
  have hdG0 := (hV₁U hxV₁).1.2
  have hLx := hLb x hxV₁
  by_cases hxB : ‖x‖ < r₁
  · have hxa : x.1 < t := by
      by_contra! hle
      exact hxV.2 ⟨mem_closedBall_zero_iff.2 hxB.le, hle⟩
    have hx0 : x ∈ closedBall (0 : ℝ × ℝ) r₀ := mem_closedBall_zero_iff.2 (by linarith)
    have h10 := hv (1, 0)
    have h01 := hv (0, 1)
    rw [(hGfst x hx0).fderiv_eq, fderiv_fst] at h10 h01
    simp at h10 h01
    have hw : w ≠ 1 := fun e => by rw [e] at h10; linarith
    have hb : fderiv ℝ P x (0, 1) = 0 := h01.resolve_left (sub_ne_zero.2 hw.symm)
    have hxr : ‖x‖ ≤ r := by linarith
    have ha := (abs_le.1 (h.chart.partial_fst x hxr)).1
    have hb' := h.chart.partial_snd x hxr
    rw [hb, zero_add] at hb'
    have hPa : fderiv ℝ P x (1, 0) ≤ 0 := by
      by_contra! hp
      have : 0 < (1 - w) * fderiv ℝ P x (1, 0) := mul_pos (by linarith [lt_of_le_of_ne hw1 hw]) hp
      nlinarith
    have hn : ‖x‖ = |x.1| := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hb' ⊢
      refine max_eq_left (le_of_not_gt fun hlt => ?_)
      rw [max_eq_right hlt.le] at hb'
      linarith [abs_nonneg x.1]
    rw [hn] at ha hb'
    have hneg : x.1 ≤ 0 := by
      by_contra! hp
      rw [abs_of_pos hp] at ha
      linarith
    have hval := h.chart.add_sq_le hxr (by linarith)
    refine hw (hwhi ?_)
    simp only [L, (hG0 x hx0).1]
    nlinarith [sq_nonneg x.1]
  have hxW : x ∈ W := hxV.1.resolve_right (by rwa [mem_ball, dist_zero_right])
  rcases hw0.eq_or_lt with e | hwpos
  · refine ((h.critical x hx).1 (ContinuousLinearMap.ext fun v => ?_)).elim
      (fun e' => hxB (by rw [e', norm_zero]; exact hr₁)) fun e' => ?_
    · simpa [← e] using hv v
    · subst e'
      have := hwhi (by linarith [(abs_lt.1 (lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg t))
        hLx)).2, le_abs_self (L x - P 0)])
      linarith
  rcases hw1.eq_or_lt with e | hwlt
  · refine hdG0 (ContinuousLinearMap.ext fun v => ?_)
    have := hv v
    simp [e, ht.ne'] at this
    simpa using this
  have hq : ∀ v, fderiv ℝ G x v = -((1 - w) / (w * (4 * t))) * fderiv ℝ P x v := fun v => by
    have := hv v
    field_simp
    linarith
  have hFcx := hFc x ⟨⟨subset_closure hxW, by rwa [mem_ball, dist_zero_right]⟩,
    show _ ∈ ({0} : Set ℝ) from by simp only [B, hq, mem_singleton_iff]; ring,
    show _ ≤ (0 : ℝ) from by
      simp only [B, hq]
      have : 0 ≤ (1 - w) / (w * (4 * t)) := div_nonneg (by linarith) (by positivity)
      nlinarith [mul_nonneg this (sq_nonneg (fderiv ℝ P x (1, 0))),
        mul_nonneg this (sq_nonneg (fderiv ℝ P x (0, 1)))]⟩
  have hL2 := abs_lt.1 (lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg t)) hLx)
  rcases le_abs.1 hFcx with hab | hbe
  · exact hwlt.ne (hwhi (by linarith [le_abs_self (L x - P 0)]))
  · exact hwpos.ne' (hwlo (by linarith))

end IsSaddleLobe

/-- A saddle and the maximum of a compact lobe at it, the only critical points in a region, are
cancelled by a lowering of the function on a compact part of the region, when another component
of the values above that at the saddle reaches the saddle. -/
theorem exists_cancellation {P : ℝ × ℝ → ℝ} {Om Dl : Set (ℝ × ℝ)} {s m : ℝ × ℝ} {lo : ℝ}
    (hP : ContDiff ℝ ∞ P) (hOm : IsOpen Om) (hcrit : {x ∈ Om | fderiv ℝ P x = 0} = {s, m})
    (hns : ∀ u, (∀ v, fderiv ℝ (fderiv ℝ P) s u v = 0) → u = 0)
    (hnm : ∀ u, (∀ v, fderiv ℝ (fderiv ℝ P) m u v = 0) → u = 0) (hlt : P s < P m)
    (hDl : Dl = connectedComponentIn {x ∈ Om | P s < P x} m) (hC : IsCompact (closure Dl))
    (hsub : closure Dl ⊆ Om) (hs : s ∈ closure Dl)
    (htwin : s ∈ closure ({x ∈ Om | P s < P x} \ Dl)) (hlo : ∀ x ∈ Om, lo < P x) :
    ∃ d : ℝ × ℝ → ℝ, ContDiff ℝ ∞ d ∧ HasCompactSupport d ∧ tsupport d ⊆ Om ∧ (∀ x, d x ≤ 0) ∧
      (∀ x ∈ Om, lo < P x + d x) ∧ ∀ x ∈ Om, fderiv ℝ (P + d) x ≠ 0 := by
  obtain ⟨σ, r, h⟩ := exists_isSaddleLobe hP hOm hcrit hns hnm hlt hDl hC hsub hs htwin
  set e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := σ.toHomeomorph.trans (Homeomorph.addLeft s)
  obtain ⟨d, hd, hdc, hdsub, hd0, hdlo, hdcrit⟩ := h.exists_lowering (lo := lo) fun v hv => hlo _ hv
  have he : ∀ v, e v = s + σ v := fun v => rfl
  have hes : ∀ x, e.symm x = σ.symm (x - s) := fun x => e.injective (by
    rw [Homeomorph.apply_symm_apply, he]; simp)
  have hd' : ContDiff ℝ ∞ (d ∘ e.symm) := by
    rw [show ⇑e.symm = fun x => σ.symm (x - s) from funext hes]
    exact hd.comp (σ.symm.contDiff.comp (contDiff_id.sub contDiff_const))
  refine ⟨d ∘ e.symm, hd', hdc.comp_homeomorph e.symm, fun x hx => ?_, fun x => hd0 _,
    fun x hx => ?_, fun x hx hz => ?_⟩
  · rw [tsupport_comp_eq_preimage] at hx
    have := hdsub hx
    rwa [mem_preimage, ← he, Homeomorph.apply_symm_apply] at this
  · have := hdlo (e.symm x) (by rwa [mem_preimage, ← he, Homeomorph.apply_symm_apply])
    rwa [← he, Homeomorph.apply_symm_apply] at this
  · refine hdcrit (e.symm x) (by rwa [mem_preimage, ← he, Homeomorph.apply_symm_apply]) ?_
    have hf : ((fun v => P (s + σ v)) + d) = (P + d ∘ e.symm) ∘ e := funext fun v => by
      simp [← he]
    have h1 : HasFDerivAt e (σ : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) (e.symm x) := σ.hasFDerivAt.const_add s
    have hsum : Differentiable ℝ (P + d ∘ e.symm) := (hP.add hd').differentiable (by simp)
    have h2 := (hsum (e (e.symm x))).hasFDerivAt.comp (e.symm x) h1
    rw [hf, h2.fderiv, Homeomorph.apply_symm_apply]
    rw [show fderiv ℝ (P + d ∘ e.symm) x = 0 from hz, ContinuousLinearMap.zero_comp]

end Canon.BridgeSphere
