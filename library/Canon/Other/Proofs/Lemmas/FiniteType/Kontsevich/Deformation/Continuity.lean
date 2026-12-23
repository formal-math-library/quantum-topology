import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Convergence
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.Steps
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.MorseMoves.Isotopy

/-!
# Continuity of the integral along families with fixed critical parameters

Along a family of Morse curves with fixed critical parameters the integrand is a sum over words in
pairs of arcs. Away from the critical values of a member it is continuous in the member, and it is
dominated by the product of the singularities at the critical values. These move, but the integral
of the product moves continuously, so dominated convergence in the form with a varying bound
applies.

## Main results

* `Canon.Kontsevich.continuousAt_integral_of_dominated`: dominated convergence with a varying
  bound.
* `Canon.Kontsevich.IsC2Family.continuous_hasIntegral`: continuity in a compact family with one
  critical mesh.
* `Canon.Kontsevich.continuousOn_hasIntegral`: continuity along a deformation that keeps the
  critical parameters.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function MeasureTheory

namespace Canon.Kontsevich

open FiniteType

/-- Dominated convergence for a bound that varies with the parameter: it suffices that the bound
converges almost everywhere and in mean. -/
theorem continuousAt_integral_of_dominated {α X E : Type*} [MeasurableSpace α] {μ : Measure α}
    [TopologicalSpace X] [FirstCountableTopology X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → α → E} {g : X → α → ℝ} {x₀ : X}
    (hFm : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) μ)
    (hFg : ∀ᶠ x in 𝓝 x₀, ∀ᵐ a ∂μ, ‖F x a‖ ≤ g x a)
    (hgi : ∀ᶠ x in 𝓝 x₀, Integrable (g x) μ)
    (hF : ∀ᵐ a ∂μ, ContinuousAt (F · a) x₀) (hg : ∀ᵐ a ∂μ, ContinuousAt (g · a) x₀)
    (hgint : ContinuousAt (fun x => ∫ a, g x a ∂μ) x₀) :
    ContinuousAt (fun x => ∫ a, F x a ∂μ) x₀ := by
  have hm₀ := hFm.self_of_nhds
  have hb₀ := hFg.self_of_nhds
  have hi₀ := hgi.self_of_nhds
  have hg0 : ∀ᵐ a ∂μ, 0 ≤ g x₀ a := hb₀.mono fun a ha => (norm_nonneg _).trans ha
  have hFi : ∀ᶠ x in 𝓝 x₀, Integrable (F x) μ := by
    filter_upwards [hFm, hFg, hgi] with x h₁ h₂ h₃
    exact h₃.mono' h₁ h₂
  -- the part of the difference below twice the bound
  have hmin : Tendsto (fun x => ∫ a, min ‖F x a - F x₀ a‖ (2 * g x₀ a) ∂μ) (𝓝 x₀) (𝓝 0) := by
    rw [show 𝓝 (0 : ℝ) = 𝓝 (∫ _, (0 : ℝ) ∂μ) by rw [integral_zero]]
    refine tendsto_integral_filter_of_dominated_convergence (fun a => 2 * g x₀ a) ?_ ?_
      (hi₀.const_mul 2) ?_
    · filter_upwards [hFm] with x hx
      exact ((hx.sub hm₀).norm.aemeasurable.min
        (hi₀.aemeasurable.const_mul 2)).aestronglyMeasurable
    · refine Eventually.of_forall fun x => hg0.mono fun a ha => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (norm_nonneg _) (by linarith))]
      exact min_le_right _ _
    · filter_upwards [hF, hg0] with a ha h0
      have h := (ha.tendsto.sub_const (F x₀ a)).norm.min
        (tendsto_const_nhds (x := 2 * g x₀ a))
      simpa [min_eq_left (mul_nonneg zero_le_two h0)] using h
  -- the deficit of the bound
  have hdef : Tendsto (fun x => ∫ a, max (g x₀ a - g x a) 0 ∂μ) (𝓝 x₀) (𝓝 0) := by
    rw [show 𝓝 (0 : ℝ) = 𝓝 (∫ _, (0 : ℝ) ∂μ) by rw [integral_zero]]
    refine tendsto_integral_filter_of_dominated_convergence (fun a => g x₀ a) ?_ ?_ hi₀ ?_
    · filter_upwards [hgi] with x hx
      exact ((hi₀.aemeasurable.sub hx.aemeasurable).max aemeasurable_const).aestronglyMeasurable
    · filter_upwards [hFg] with x hx
      filter_upwards [hx, hg0] with a ha h0
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (sub_le_self _ ((norm_nonneg _).trans ha)) h0
    · filter_upwards [hg] with a ha
      simpa using (ha.tendsto.const_sub (g x₀ a)).max (tendsto_const_nhds (x := (0 : ℝ)))
  have hbd : ∀ᶠ x in 𝓝 x₀, ‖(∫ a, F x a ∂μ) - ∫ a, F x₀ a ∂μ‖ ≤
      (∫ a, min ‖F x a - F x₀ a‖ (2 * g x₀ a) ∂μ) +
        ((∫ a, g x a ∂μ) - ∫ a, g x₀ a ∂μ) + ∫ a, max (g x₀ a - g x a) 0 ∂μ := by
    filter_upwards [hFg, hgi, hFi] with x hb hi hFx
    have hd := (hFx.sub hFi.self_of_nhds).norm
    have h1 : Integrable (fun a => min ‖F x a - F x₀ a‖ (2 * g x₀ a)) μ :=
      hd.inf (hi₀.const_mul 2)
    have h2 : Integrable (fun a => max (g x₀ a - g x a) 0) μ := (hi₀.sub hi).pos_part
    rw [← integral_sub hFx hFi.self_of_nhds]
    refine (norm_integral_le_integral_norm _).trans ?_
    have h3 : Integrable (fun a => g x a - g x₀ a) μ := hi.sub hi₀
    have h4 : Integrable (fun a => min ‖F x a - F x₀ a‖ (2 * g x₀ a) + (g x a - g x₀ a)) μ :=
      h1.add h3
    rw [← integral_sub hi hi₀, ← integral_add h1 h3, ← integral_add h4 h2]
    refine integral_mono_ae hd (h4.add h2) ?_
    filter_upwards [hb, hb₀] with a ha ha₀
    have := norm_sub_le (F x a) (F x₀ a)
    rcases le_total ‖F x a - F x₀ a‖ (2 * g x₀ a) with h | h
    · rw [min_eq_left h]
      linarith [le_max_left (g x₀ a - g x a) 0, le_max_right (g x₀ a - g x a) 0]
    · rw [min_eq_right h]
      linarith [le_max_left (g x₀ a - g x a) 0, le_max_right (g x₀ a - g x a) 0]
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbd ?_
  simpa using (hmin.add (hgint.tendsto.sub_const (∫ a, g x₀ a ∂μ))).add hdef

/-- The integral of the majorant over a box depends continuously on the singular values. -/
theorem continuous_integral_prod_majorant {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {v : X → ι → ℝ} (hv : ∀ q, Continuous fun x => v x q) {a : ℝ} (ha : a < 1) {L R : ℝ}
    (hLR : L ≤ R) (m : ℕ) :
    Continuous fun x => ∫ t in pi univ fun _ : Fin m => Icc L R,
      ∏ j, (1 + ∑ q, |t j - v x q| ^ (-a)) := by
  have hii : ∀ b c, IntervalIntegrable (fun s : ℝ => |s| ^ (-a)) volume b c := fun b c =>
    IntegrableOn.intervalIntegrable (by
      simpa [uIcc] using integrableOn_abs_sub_rpow 0 ha (min b c) (max b c))
  have hI : ∀ x, (∫ t in pi univ fun _ : Fin m => Icc L R,
      ∏ j, (1 + ∑ q, |t j - v x q| ^ (-a))) =
      ((R - L) + ∑ q, ((∫ s in (0 : ℝ)..R - v x q, |s| ^ (-a)) -
        ∫ s in (0 : ℝ)..L - v x q, |s| ^ (-a))) ^ m := by
    intro x
    rw [volume_pi, Measure.restrict_pi_pi,
      integral_fintype_prod_eq_pow (fun s => 1 + ∑ q, |s - v x q| ^ (-a)), Fintype.card_fin,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hLR]
    have hi : ∀ q, IntervalIntegrable (fun s => |s - v x q| ^ (-a)) volume L R := fun q => by
      simpa using (hii (L - v x q) (R - v x q)).comp_sub_right (v x q)
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (by simpa [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun q _ => hi q),
      intervalIntegral.integral_finsetSum fun q _ => hi q]
    congr 2
    · simp
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [intervalIntegral.integral_comp_sub_right (fun s => |s| ^ (-a)),
        intervalIntegral.integral_interval_sub_left (hii _ _) (hii _ _)]
  simp only [hI]
  have hp := intervalIntegral.continuous_primitive hii (0 : ℝ)
  exact (continuous_const.add (continuous_finsetSum _ fun q _ =>
    (hp.comp (continuous_const.sub (hv q))).sub (hp.comp (continuous_const.sub (hv q))))).pow m

variable {n m : ℕ} {M : Mesh n}

/-- Two ends of a chord of curves of a link are horizontally apart. -/
lemma IsLinkCurves.positionAt_ne {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : IsLinkCurves γ)
    {t : ℝ}
    {c : (Fin n × ℝ) × (Fin n × ℝ)} (hc : c ∈ chordsAt γ t) :
    positionAt γ c.1 ≠ positionAt γ c.2 := by
  obtain ⟨h1, h2, e1, e2, ho⟩ := hc
  intro he
  have hγ' : γ c.1.1 c.1.2 = γ c.2.1 c.2.2 := by
    ext l
    fin_cases l
    exacts [congrArg Complex.re he, congrArg Complex.im he, e1.trans e2.symm]
  obtain ⟨hi, k, hk⟩ := hγ.eq_imp _ _ _ _ hγ'
  have h3 : ((k : ℤ) : ℝ) < 1 := by linarith [h1.1, h1.2, h2.1, h2.2]
  have h4 : (-1 : ℝ) < k := by linarith [h1.1, h1.2, h2.1, h2.2]
  norm_cast at h3 h4
  obtain rfl : k = 0 := by omega
  rcases ho with ho | ⟨-, ho⟩
  · exact ho.ne hi
  · simp at hk; linarith

namespace IsCriticalMesh

variable {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsCriticalMesh M γ)

include h

omit h in
/-- The ends of the heights on an arc are values of marked parameters. -/
lemma exists_value_eq_bottom_top (hp : ∀ i, Periodic (γ i) 1) (b : M.Arc) :
    (∃ q, M.bottom γ b = M.value γ q) ∧ ∃ q, M.top γ b = M.value γ q := by
  rw [Mesh.bottom, Mesh.top, M.height_stop hp b]
  constructor
  · rcases min_choice (height (γ b.1 (M.start b))) (M.value γ (M.next b)) with e | e
    exacts [⟨b, e⟩, ⟨M.next b, e⟩]
  · rcases max_choice (height (γ b.1 (M.start b))) (M.value γ (M.next b)) with e | e
    exacts [⟨b, e⟩, ⟨M.next b, e⟩]

end IsCriticalMesh

namespace IsC2Family

variable {X : Type*} [TopologicalSpace X] {G : X → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
  (hG : IsC2Family G) (hM : ∀ x, IsCriticalMesh M (G x))

include hG

/-- The height at a point moves continuously with the member and the parameter. -/
lemma continuous_height (i : Fin n) : Continuous fun p : X × ℝ => height (G p.1 i p.2) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (hG.cont i)

/-- The height at a fixed parameter moves continuously with the member. -/
lemma continuous_height_at (i : Fin n) (s : ℝ) : Continuous fun x => height (G x i s) :=
  (hG.continuous_height i).comp (continuous_id.prodMk continuous_const)

/-- The bottom of an arc moves continuously with the member. -/
lemma continuous_bottom (b : M.Arc) : Continuous fun x => M.bottom (G x) b :=
  (hG.continuous_height_at b.1 _).min (hG.continuous_height_at b.1 _)

/-- The top of an arc moves continuously with the member. -/
lemma continuous_top (b : M.Arc) : Continuous fun x => M.top (G x) b :=
  (hG.continuous_height_at b.1 _).max (hG.continuous_height_at b.1 _)

include hM

/-- The directions of the arcs are locally constant. -/
lemma eventually_goesUp_eq (x₀ : X) :
    ∀ᶠ x in 𝓝 x₀, M.GoesUp (G x) = M.GoesUp (G x₀) := by
  have h : ∀ b : M.Arc, ∀ᶠ x in 𝓝 x₀, M.GoesUp (G x) b ↔ M.GoesUp (G x₀) b := by
    intro b
    have hne : height (G x₀ b.1 (M.start b)) ≠ height (G x₀ b.1 (M.stop b)) := fun e =>
      (M.start_lt_stop b).ne ((hM x₀).injOn b (left_mem_Icc.2 (M.start_lt_stop b).le)
        (right_mem_Icc.2 (M.start_lt_stop b).le) e)
    have ha := (hG.continuous_height_at b.1 (M.start b)).continuousAt (x := x₀)
    have hb := (hG.continuous_height_at b.1 (M.stop b)).continuousAt (x := x₀)
    rcases hne.lt_or_gt with hlt | hlt
    · filter_upwards [ha.eventually_lt hb hlt] with x hx
      exact iff_of_true hx hlt
    · filter_upwards [hb.eventually_lt ha hlt] with x hx
      exact iff_of_false (lt_asymm hx) (lt_asymm hlt)
  filter_upwards [eventually_all.2 h] with x hx
  exact funext fun b => propext (hx b)

/-- The parameter on an arc at a level inside its heights moves continuously with the member. -/
lemma continuousAt_arcParam {x₀ : X} {b : M.Arc} {t : ℝ}
    (ht : t ∈ Ioo (M.bottom (G x₀) b) (M.top (G x₀) b)) :
    ContinuousAt (fun x => M.arcParam (G x) b t) x₀ := by
  set s₀ := M.arcParam (G x₀) b t with hs₀
  have hmem := (hM x₀).arcParam_mem_Ioo ht
  have hval : height (G x₀ b.1 s₀) = t :=
    ((hM x₀).arcParam_mem (Ioo_subset_Icc_self ht)).2
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set δ := min (ε / 2) (min (s₀ - M.start b) (M.stop b - s₀))
  have hδ : 0 < δ := lt_min (half_pos hε) (lt_min (sub_pos.2 hmem.1) (sub_pos.2 hmem.2))
  have hδ1 : δ ≤ s₀ - M.start b := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ M.stop b - s₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hδε : δ ≤ ε / 2 := min_le_left _ _
  have h1 : s₀ - δ ∈ Icc (M.start b) (M.stop b) := ⟨by linarith, by linarith⟩
  have h2 : s₀ + δ ∈ Icc (M.start b) (M.stop b) := ⟨by linarith, by linarith⟩
  have h0 : s₀ ∈ Icc (M.start b) (M.stop b) := Ioo_subset_Icc_self hmem
  have hsign : (height (G x₀ b.1 (s₀ - δ)) - t) * (height (G x₀ b.1 (s₀ + δ)) - t) < 0 := by
    rw [← hval]
    rcases (hM x₀).strictMonoOn_or_strictAntiOn b with ⟨-, hm, -⟩ | ⟨-, hm, -⟩
    · exact mul_neg_of_neg_of_pos (sub_neg.2 (hm h1 h0 (by linarith)))
        (sub_pos.2 (hm h0 h2 (by linarith)))
    · exact mul_neg_of_pos_of_neg (sub_pos.2 (hm h1 h0 (by linarith)))
        (sub_neg.2 (hm h0 h2 (by linarith)))
  have hev := (((hG.continuous_height_at b.1 (s₀ - δ)).sub continuous_const).mul
    ((hG.continuous_height_at b.1 (s₀ + δ)).sub continuous_const)).continuousAt
      (x := x₀) |>.eventually_lt_const hsign
  filter_upwards [hev] with x hx
  have hu : t ∈ uIcc (height (G x b.1 (s₀ - δ))) (height (G x b.1 (s₀ + δ))) := by
    rcases mul_neg_iff.1 hx with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact mem_uIcc.2 (.inr ⟨(sub_neg.1 hb).le, (sub_pos.1 ha).le⟩)
    · exact mem_uIcc.2 (.inl ⟨(sub_neg.1 ha).le, (sub_pos.1 hb).le⟩)
  obtain ⟨s, hs, hst⟩ := intermediate_value_uIcc (f := fun s => height (G x b.1 s))
    ((hG.contDiff_height x b.1).continuous.continuousOn) hu
  rw [uIcc_of_le (by linarith)] at hs
  rw [← show M.arcParam (G x) b (height (G x b.1 s)) = s from
    (hM x).arcParam_height ⟨h1.1.trans hs.1, hs.2.trans h2.2⟩] at hs
  rw [show height (G x b.1 s) = t from hst] at hs
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hs.1, hs.2]

/-- The rate of a pair of arcs at a level that is no critical value of a member moves continuously
with the member there. -/
lemma continuousAt_pairRate {x₀ : X} {t : ℝ} (ht : ∀ q, t ≠ M.value (G x₀) q) (p : M.Pair) :
    ContinuousAt (fun x => M.pairRate (G x) p t) x₀ := by
  have hlo : Continuous fun x => max (M.bottom (G x) p.1.1) (M.bottom (G x) p.1.2) :=
    (hG.continuous_bottom _).max (hG.continuous_bottom _)
  have hhi : Continuous fun x => min (M.top (G x) p.1.1) (M.top (G x) p.1.2) :=
    (hG.continuous_top _).min (hG.continuous_top _)
  have hends := fun b => IsCriticalMesh.exists_value_eq_bottom_top (M := M) (hM x₀).periodic b
  by_cases hin : t ∈ M.pairLevels (G x₀) p
  swap
  · have hzero : ∀ᶠ x in 𝓝 x₀, M.pairRate (G x) p t = 0 := by
      have hlne : t ≠ max (M.bottom (G x₀) p.1.1) (M.bottom (G x₀) p.1.2) := by
        rcases max_choice (M.bottom (G x₀) p.1.1) (M.bottom (G x₀) p.1.2) with e | e <;>
          rw [e]
        · obtain ⟨⟨q, hq⟩, -⟩ := hends p.1.1; exact hq ▸ ht q
        · obtain ⟨⟨q, hq⟩, -⟩ := hends p.1.2; exact hq ▸ ht q
      have hhne : t ≠ min (M.top (G x₀) p.1.1) (M.top (G x₀) p.1.2) := by
        rcases min_choice (M.top (G x₀) p.1.1) (M.top (G x₀) p.1.2) with e | e <;>
          rw [e]
        · obtain ⟨-, q, hq⟩ := hends p.1.1; exact hq ▸ ht q
        · obtain ⟨-, q, hq⟩ := hends p.1.2; exact hq ▸ ht q
      rcases hlne.lt_or_gt with hl | hl
      · filter_upwards [hlo.continuousAt.eventually_const_lt hl] with x hx
        exact indicator_of_notMem (fun hm => lt_asymm hx hm.1) _
      · have hh : min (M.top (G x₀) p.1.1) (M.top (G x₀) p.1.2) < t :=
          lt_of_le_of_ne (not_lt.1 fun h' => hin ⟨hl, h'⟩) hhne.symm
        filter_upwards [hhi.continuousAt.eventually_lt_const hh] with x hx
        exact indicator_of_notMem (fun hm => lt_asymm hx hm.2) _
    exact continuousAt_const.congr (hzero.mono fun x hx => hx.symm)
  have hev : ∀ᶠ x in 𝓝 x₀, t ∈ M.pairLevels (G x) p :=
    (hlo.continuousAt.eventually_lt_const hin.1).and
      (hhi.continuousAt.eventually_const_lt hin.2)
  refine ContinuousAt.congr ?_ (hev.mono fun x hx => (indicator_of_mem hx _).symm)
  obtain ⟨hb, hc⟩ : t ∈ Ioo (M.bottom (G x₀) p.1.1) (M.top (G x₀) p.1.1) ∧
      t ∈ Ioo (M.bottom (G x₀) p.1.2) (M.top (G x₀) p.1.2) := by
    simp only [Mesh.pairLevels, mem_Ioo, max_lt_iff, lt_min_iff] at hin
    exact ⟨⟨hin.1.1, hin.2.1⟩, ⟨hin.1.2, hin.2.2⟩⟩
  have hpos : ∀ b : M.Arc, t ∈ Ioo (M.bottom (G x₀) b) (M.top (G x₀) b) →
      ContinuousAt (fun x => positionAt (G x) (M.arcPoint (G x) b t)) x₀ ∧
        ContinuousAt (fun x => branchDeriv (G x) (M.arcPoint (G x) b t)) x₀ := by
    intro b hb'
    have hp : ContinuousAt (fun x => (x, M.arcParam (G x) b t)) x₀ :=
      continuousAt_id.prodMk (hG.continuousAt_arcParam hM hb')
    have hd : ∀ x s, deriv (horizontal ∘ G x b.1) s = horizontalCLM (deriv (G x b.1) s) :=
      fun x s => by
        rw [show horizontal ∘ G x b.1 = horizontalCLM ∘ G x b.1 from
          funext fun u => (horizontalCLM_apply _).symm]
        exact ((horizontalCLM.hasFDerivAt).comp_hasDerivAt s
          ((hG.smooth x b.1).differentiable (by simp) s).hasDerivAt).deriv
    refine ⟨?_, ?_⟩
    · simp only [positionAt, Mesh.arcPoint, ← horizontalCLM_apply]
      exact (horizontalCLM.continuous.comp (hG.cont b.1)).continuousAt.comp hp
    · simp only [branchDeriv, Mesh.arcPoint, heightSpeed, hd]
      refine ((horizontalCLM.continuous.comp (hG.cont_deriv b.1)).continuousAt.comp hp).div
        (Complex.continuous_ofReal.continuousAt.comp
          ((hG.continuous_slope b.1).continuousAt.comp hp)) ?_
      exact_mod_cast (hM x₀).deriv_ne ((hM x₀).arcParam_mem_Ioo hb')
  refine ((hpos _ hb).2.sub (hpos _ hc).2).div ((hpos _ hb).1.sub (hpos _ hc).1)
    (sub_ne_zero.2 ?_)
  exact (hM x₀).toIsLinkCurves.positionAt_ne
    (((hM x₀).bijOn_chordOf ((hM x₀).mem_levels hb ht)).mapsTo hin)

/-- Along a compact family with one critical mesh the integral is continuous in every
coordinate. -/
theorem continuous_hasIntegral [CompactSpace X] [FirstCountableTopology X]
    {Z : X → ∀ m, ChordSpace ℂ (Skeleton.circles n) m} (hZ : ∀ x, HasIntegral (G x) (Z x))
    (m : ℕ) (φ : ChordSpace ℂ (Skeleton.circles n) m →ₗ[ℂ] ℂ) :
    Continuous fun x => φ (Z x m) := by
  classical
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  obtain ⟨C, hC, hbd⟩ := exists_prod_rate_bound hG isCompact_univ (M := M) (fun x _ => hM x) m
  -- a box containing all the simplices
  have hK : IsCompact (⋃ i, (fun p : X × ℝ => height (G p.1 i p.2)) '' (univ ×ˢ Icc (0 : ℝ) 1)) :=
    isCompact_iUnion fun i =>
      (isCompact_univ.prod isCompact_Icc).image (hG.continuous_height i)
  obtain ⟨L, hL⟩ := hK.bddBelow
  obtain ⟨R₁, hR₁⟩ := hK.bddAbove
  set R := max L R₁
  set S : Set (Fin m → ℝ) := pi univ fun _ => Icc L R
  have hbox : ∀ x, simplex (G x) m ⊆ S := by
    intro x t ht j _
    obtain ⟨⟨i, s⟩, ha⟩ := (ht.2 j).1
    have hmem : t j ∈ ⋃ i, (fun p : X × ℝ => height (G p.1 i p.2)) '' (univ ×ˢ Icc (0 : ℝ) 1) :=
      mem_iUnion.2 ⟨i, (x, Int.fract s), ⟨mem_univ _, Int.fract_nonneg s,
        (Int.fract_lt_one s).le⟩, by simpa [comp_fract (hG.periodic x), heightAt] using ha⟩
    exact ⟨hL hmem, (hR₁ hmem).trans (le_max_right _ _)⟩
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  set w : (Fin m → M.Pair) → ℂ := fun c => φ (M.wordClass (M.GoesUp (G x₀)) c)
  set A : Set (Fin m → ℝ) := {t | StrictAnti t}
  have hA : MeasurableSet A := by
    rw [show A = ⋂ (i) (j) (_ : i < j), {t : Fin m → ℝ | t j < t i} by
      ext t; simp [A, StrictAnti]]
    exact MeasurableSet.iInter fun i => .iInter fun j => .iInter fun _ =>
      measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
  set f : X → (Fin m → ℝ) → ℂ := fun x =>
    A.indicator fun t => ∑ c, (∏ j, M.pairRate (G x) (c j) (t j)) * w c
  set D : ℝ := C * ∑ c, ‖w c‖
  set maj : X → (Fin m → ℝ) → ℝ := fun x t =>
    ∏ j, (1 + ∑ q : M.Arc, |t j - M.value (G x) q| ^ (-majorantExponent m))
  -- almost every point avoids the values of a member
  have hnull : ∀ x, ∀ᵐ t : Fin m → ℝ, ∀ j, ∀ q : M.Arc, t j ≠ M.value (G x) q := fun x => by
    simp only [ae_all_iff]
    intro j q
    rw [ae_iff]
    simp only [ne_eq, not_not, volume_pi]
    exact Measure.pi_hyperplane _ j _
  have hsupp : ∀ x (t : Fin m → ℝ), (∀ j, ∀ q : M.Arc, t j ≠ M.value (G x) q) →
      f x t ≠ 0 → t ∈ simplex (G x) m := by
    intro x t hne hf
    have htA : t ∈ A := mem_of_indicator_ne_zero hf
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by simpa [f, indicator_of_mem htA] using hf)
    refine ⟨htA, fun j => ?_⟩
    have hj : t j ∈ M.pairLevels (G x) (c j) := mem_of_indicator_ne_zero
      (Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hc) j (Finset.mem_univ j))
    simp only [Mesh.pairLevels, mem_Ioo, max_lt_iff, lt_min_iff] at hj
    exact (hM x).mem_levels ⟨hj.1.1, hj.2.1⟩ (hne j)
  have hfm : ∀ x, AEStronglyMeasurable (f x) volume := fun x =>
    ((Finset.measurable_sum _ fun c _ => (Finset.measurable_prod _ fun j _ =>
      ((hM x).measurable_pairRate (c j)).comp (measurable_pi_apply j)).mul_const _).indicator
        hA).aestronglyMeasurable
  have hup := hG.eventually_goesUp_eq hM x₀
  -- the functional of the term is the integral of `f`
  have hval : ∀ᶠ x in 𝓝 x₀, φ (Z x m) = prefactor m * ∫ t, f x t := by
    filter_upwards [hup] with x hx
    rw [(hZ x m φ).2, setIntegral_congr_fun (g := f x)
      (measurableSet_simplex (hG.smooth x) (hG.periodic x) m) fun t ht => ?_,
      setIntegral_eq_integral_of_ae_compl_eq_zero ((hnull x).mono fun t h hnot => ?_)]
    · by_contra hf
      exact hnot (hsupp x t h hf)
    · have htA : t ∈ A := ht.1
      simp [f, indicator_of_mem htA, (hM x).integrand_eq ht, map_sum, w, hx]
  refine (ContinuousAt.congr ?_ (hval.mono fun x hx => hx.symm))
  refine continuousAt_const.mul ?_
  refine continuousAt_integral_of_dominated (g := fun x => S.indicator fun t => D * maj x t)
    (Eventually.of_forall hfm) ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hup] with x hx
    filter_upwards [hnull x] with t hne
    by_cases hf : f x t = 0
    · rw [hf, norm_zero]
      exact indicator_nonneg (fun t _ => mul_nonneg (mul_nonneg hC
        (Finset.sum_nonneg fun c _ => norm_nonneg _)) (Finset.prod_nonneg fun j _ =>
          add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ =>
            Real.rpow_nonneg (abs_nonneg _) _))) t
    · have ht := hsupp x t hne hf
      have htA : t ∈ A := ht.1
      simp only [f, indicator_of_mem htA, indicator_of_mem (hbox x ht), D]
      rw [show C * (∑ c, ‖w c‖) * maj x t = ∑ c, C * maj x t * ‖w c‖ by
        rw [← Finset.mul_sum]; ring]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
      rw [norm_mul, norm_prod]
      by_cases hc : w c = 0
      · simp [hc]
      · exact mul_le_mul_of_nonneg_right (hbd x (mem_univ x) t ht c fun e =>
          hc (by simp [w, ← hx, e])) (norm_nonneg _)
  · exact Eventually.of_forall fun x => (integrable_indicator_iff hS).2
      ((integrableOn_prod_majorant (fun q => M.value (G x) q) (majorantExponent_lt_one m)
        L R m).const_mul D)
  · filter_upwards [hnull x₀] with t hne
    by_cases htA : t ∈ A
    · simp only [f, indicator_of_mem htA]
      exact tendsto_finsetSum _ fun c _ =>
        (tendsto_finsetProd _ fun j _ =>
          hG.continuousAt_pairRate hM (hne j) (c j)).mul_const _
    · simp only [f, indicator_of_notMem htA]
      exact continuousAt_const
  · filter_upwards [hnull x₀] with t hne
    by_cases htS : t ∈ S
    · simp only [indicator_of_mem htS, maj]
      exact continuousAt_const.mul <| tendsto_finsetProd _ fun j _ =>
        continuousAt_const.add <| tendsto_finsetSum _ fun q _ =>
          ((continuousAt_const.sub
            (hG.continuous_height_at q.1 (M.start q)).continuousAt).abs).rpow_const
              (.inl (abs_ne_zero.2 (sub_ne_zero.2 (hne j q))))
    · simp only [indicator_of_notMem htS]
      exact continuousAt_const
  · simp only [integral_indicator hS, maj, integral_const_mul]
    exact (continuous_const.mul (continuous_integral_prod_majorant
      (v := fun x (q : M.Arc) => M.value (G x) q)
      (fun q => hG.continuous_height_at q.1 (M.start q)) (majorantExponent_lt_one m)
      (le_max_left L R₁) m)).continuousAt

end IsC2Family

/-- Along a deformation of Morse curves that keeps the critical parameters the integral is
continuous in every coordinate. -/
theorem continuousOn_hasIntegral {H : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hs : ∀ i, ContDiff ℝ ∞ (uncurry (H i)))
    (hM : ∀ u ∈ Icc (0 : ℝ) 1, IsMorseCurves fun i => H i u)
    (hq : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s,
      deriv (height ∘ H i u) s = 0 ↔ deriv (height ∘ H i 0) s = 0)
    {Z : ℝ → ∀ m, ChordSpace ℂ (Skeleton.circles n) m}
    (hZ : ∀ u ∈ Icc (0 : ℝ) 1, HasIntegral (fun i => H i u) (Z u))
    (m : ℕ) (φ : ChordSpace ℂ (Skeleton.circles n) m →ₗ[ℂ] ℂ) :
    ContinuousOn (fun u => φ (Z u m)) (Icc 0 1) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨ψ, M, hM₀⟩ := exists_isCriticalMesh_reparam (hM 0 h0)
  set G : Icc (0 : ℝ) 1 → Fin n → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun u => reparamCurves ψ fun i => H i (u : ℝ)
  have hsm : ∀ (u : ℝ) i, ContDiff ℝ ∞ (H i u) := fun u i =>
    (hs i).comp (contDiff_const.prodMk contDiff_id)
  have hflow : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => H i p.1 ((ψ i).toFun p.2) := fun i =>
    (hs i).comp (contDiff_fst.prodMk ((ψ i).smooth.comp contDiff_snd))
  have hpd : ∀ (u : ℝ) i s, deriv (height ∘ reparamCurves ψ (fun i => H i u) i) s =
      deriv (height ∘ H i u) ((ψ i).toFun s) * deriv (ψ i).toFun s := fun u i s =>
    deriv_comp s (show DifferentiableAt ℝ (height ∘ H i u) _ from
      (contDiff_euclidean.1 (hsm u i) 2).differentiable (by simp) _) ((ψ i).differentiable s)
  have hGM : ∀ u : Icc (0 : ℝ) 1, IsCriticalMesh M (G u) := fun u => by
    refine ⟨(deformation_reparam (hM u u.2) ψ).right, fun i s hs' => ?_⟩
    rw [← hM₀.critical i s hs', hpd, hpd, mul_eq_zero, mul_eq_zero, hq i u u.2]
  have hG : IsC2Family G := IsC2Family.of_contDiff (fun i p => H i p.1 ((ψ i).toFun p.2)) hflow
    (Icc (0 : ℝ) 1) fun u hu i => (hGM ⟨u, hu⟩).periodic i
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  exact hG.continuous_hasIntegral hGM (Z := fun u => Z u)
    (fun u => (hZ u u.2).reparamCurves (hsm u) (hM u u.2).periodic) m φ

end Canon.Kontsevich
