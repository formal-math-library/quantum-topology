/-
The ends of lines mapped to trajectories of a field on a compact manifold with boundary.
-/
import Canon.Lemmas.Manifold.AmbientFlow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Ends of lines

Let lines `L z r`, `r ∈ (0, 2)`, on a space be mapped to a compact manifold, possibly with
boundary, so that their images move along a smooth field `w` at a rate that is bounded.  Then the
images tend to limits as `r` tends to zero, uniformly, the limit depends continuously on the line,
and two lines with one limit have images that agree near it, up to the parameter.

## Main results

* `Manifold.exists_lineEnds`: the limits and their properties.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {w : ∀ x : M, TangentSpace I x}

/-- A curve in a normed space of bounded speed on `(0, 2)` extends to zero. -/
private theorem exists_extension_zero {n : ℕ} {x x' : ℝ → Fin n → ℝ} {K : ℝ≥0}
    (hd : ∀ r ∈ Ioo (0 : ℝ) 2, HasDerivAt x (x' r) r) (hK : ∀ r ∈ Ioo (0 : ℝ) 2, ‖x' r‖₊ ≤ K) :
    ∃ g : ℝ → Fin n → ℝ, LipschitzWith K g ∧ EqOn x g (Ioo 0 2) :=
  ((convex_Ioo (0 : ℝ) 2).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun r hr => (hd r hr).hasDerivWithinAt) hK).extend_pi

/-- A curve on `(0, 2)` that follows the flow `Φ` of a Lipschitz field at a positive, continuous
and bounded rate `α` and tends to `l` at zero is the orbit of `l` in a positive time. -/
private theorem exists_time {n : ℕ} {W : (Fin n → ℝ) → Fin n → ℝ} {Φ : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    {K : ℝ≥0} (hW : LipschitzWith K W) (hΦ0 : ∀ y, Φ 0 y = y)
    (hΦ : ∀ y t, HasDerivAt (fun t => Φ t y) (W (Φ t y)) t) (hΦc : Continuous (uncurry Φ))
    (hadd : ∀ s t y, Φ (s + t) y = Φ s (Φ t y)) {x : ℝ → Fin n → ℝ} {α : ℝ → ℝ} {A : ℝ≥0}
    (hα : ContinuousOn α (Ioo 0 2)) (hα0 : ∀ r ∈ Ioo (0 : ℝ) 2, 0 < α r ∧ α r ≤ A)
    (hd : ∀ r ∈ Ioo (0 : ℝ) 2, HasDerivAt x (α r • W (x r)) r) {l : Fin n → ℝ}
    (hl : Tendsto x (𝓝[>] 0) (𝓝 l)) :
    ∃ σ : ℝ → ℝ, Continuous σ ∧ σ 0 = 0 ∧ (∀ r ∈ Ioo (0 : ℝ) 2, 0 < σ r) ∧
      ∀ r ∈ Ioo (0 : ℝ) 2, x r = Φ (σ r) l := by
  have h1 : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := ⟨one_pos, one_lt_two⟩
  let τ : ℝ → ℝ := fun r => ∫ t in (1 : ℝ)..r, α t
  have hτ : ∀ r ∈ Ioo (0 : ℝ) 2, HasDerivAt τ (α r) r := fun r hr =>
    intervalIntegral.integral_hasDerivAt_right
      (hα.mono (ordConnected_Ioo.uIcc_subset h1 hr)).intervalIntegrable
      (hα.stronglyMeasurableAtFilter isOpen_Ioo r hr) (hα.continuousAt (isOpen_Ioo.mem_nhds hr))
  obtain ⟨g, hg, hgτ⟩ := ((convex_Ioo (0 : ℝ) 2).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (C := A) (fun r hr => (hτ r hr).hasDerivWithinAt) fun r hr => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, abs_of_pos (hα0 r hr).1]
      exact (hα0 r hr).2).extend_real
  have hgd : ∀ r ∈ Ioo (0 : ℝ) 2, HasDerivAt g (α r) r := fun r hr =>
    (hτ r hr).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun s hs => (hgτ hs).symm)
  have heq : EqOn x (fun r => Φ (g r - g 1) (x 1)) (Ioo 0 2) := by
    refine ODE_solution_unique_of_mem_Ioo (v := fun r y => α r • W y) (s := fun _ => univ)
      (K := A * K) (t₀ := 1) (fun r hr => (LipschitzWith.of_dist_le_mul fun y y' => ?_).lipschitzOnWith)
      h1 (fun r hr => ⟨hd r hr, trivial⟩)
      (fun r hr => ⟨HasDerivAt.scomp (g₁ := fun t => Φ t (x 1)) r (hΦ (x 1) (g r - g 1))
        ((hgd r hr).sub_const (g 1)), trivial⟩)
      (by simp [hΦ0])
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (hα0 r hr).1, NNReal.coe_mul, mul_assoc]
    exact mul_le_mul (hα0 r hr).2 (hW.dist_le_mul y y') dist_nonneg A.coe_nonneg
  have hlim : l = Φ (g 0 - g 1) (x 1) := by
    refine tendsto_nhds_unique hl ?_
    refine ((hΦc.comp ((hg.continuous.sub continuous_const).prodMk continuous_const)).tendsto
      0).mono_left nhdsWithin_le_nhds |>.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT two_pos] with r hr using (heq hr).symm
  refine ⟨fun r => g r - g 0, hg.continuous.sub continuous_const, sub_self _, fun r hr => ?_,
    fun r hr => ?_⟩
  · refine sub_pos.2 (strictMonoOn_of_deriv_pos (convex_Icc 0 r) hg.continuous.continuousOn
      (fun s hs => ?_) (left_mem_Icc.2 hr.1.le) (right_mem_Icc.2 hr.1.le) hr.1)
    rw [interior_Icc] at hs
    rw [(hgd s ⟨hs.1, hs.2.trans hr.2⟩).deriv]
    exact (hα0 s ⟨hs.1, hs.2.trans hr.2⟩).1
  · rw [heq hr, hlim, ← hadd, show g r - g 0 + (g 0 - g 1) = g r - g 1 by ring]

/-- **Ends of lines.**  Lines that are mapped to trajectories of a field at a bounded rate have
ends, which depend continuously on the line and determine the images near them. -/
theorem exists_lineEnds (hw : ContMDiff I I.tangent ∞ fun x => (⟨x, w x⟩ : TangentBundle I M))
    {X : Type*} [TopologicalSpace X] {ρ : X → ℝ} (hρ : Continuous ρ) {L : X → ℝ → X}
    (hL : ContinuousOn (fun a : X × ℝ => L a.1 a.2) ({z | ρ z < 2} ×ˢ Ioo 0 2))
    (happ : ∀ z, ρ z < 2 → ∀ r ∈ Ioo (0 : ℝ) 2, ρ (L z r) = r)
    (hline : ∀ z, ρ z < 2 → ∀ r ∈ Ioo (0 : ℝ) 2, ∀ s ∈ Ioo (0 : ℝ) 2, L (L z r) s = L z s)
    {κ : X → M} (hκ : Continuous κ) {a : X → ℝ} (ha : Continuous a) {c : ℝ} (hc : 0 < c)
    (hca : ∀ z, ρ z < 2 → c ≤ a z)
    (hd : ∀ z, ρ z < 2 → ∀ r ∈ Ioo (0 : ℝ) 2, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun r => κ (L z r)) r
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((a (L z r))⁻¹ • w (κ (L z r))))) :
    ∃ En : X → M,
      ContinuousOn (fun p : X × ℝ => if 0 < p.2 then κ (L p.1 p.2) else En p.1)
        ({z | ρ z < 2} ×ˢ Ico 0 2) ∧
      (∀ z, ρ z < 2 → ∀ r ∈ Ioo (0 : ℝ) 2, En (L z r) = En z) ∧
      ∀ z z', ρ z < 2 → ρ z' < 2 → En z = En z' → ∀ ε, 0 < ε →
        ∃ r ∈ Ioo 0 ε, ∃ r' ∈ Ioo 0 ε, κ (L z r) = κ (L z' r') := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨fun z => hX.elim z, fun p _ => hX.elim p.1, fun z => hX.elim z, fun z => hX.elim z⟩
  have : Nonempty M := hX.map κ
  obtain ⟨n, e₀, he₀, hce₀, hinj₀⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  let ℓ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  set e : M → Fin n → ℝ := ℓ ∘ e₀ with he
  have hes : ContMDiff I 𝓘(ℝ, Fin n → ℝ) ∞ e := ℓ.contDiff.contMDiff.comp he₀
  have hce : Topology.IsClosedEmbedding e := ℓ.toHomeomorph.isClosedEmbedding.comp hce₀
  have hinj : ∀ x, Injective (mfderiv I 𝓘(ℝ, Fin n → ℝ) e x) := fun x => by
    rw [he, mfderiv_comp x ℓ.differentiableAt.mdifferentiableAt
      (he₀.mdifferentiable (by simp) x), mfderiv_eq_fderiv, ℓ.fderiv]
    exact ℓ.injective.comp (hinj₀ x)
  let F : M → Fin n → ℝ := fun x => mfderiv I 𝓘(ℝ, Fin n → ℝ) e x (w x)
  have hF : ContMDiff I 𝓘(ℝ, Fin n → ℝ) ∞ F :=
    (contMDiff_snd_tangentBundle_modelSpace (Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ)).comp
      ((hes.contMDiff_tangentMap (m := ∞) (by simp)).comp hw)
  obtain ⟨W, K, C, hW, hWC, hWe⟩ := exists_lipschitz_extension hce.isEmbedding hes hinj hF
  obtain ⟨Φ, hΦ0, hΦ⟩ := SmoothFlow.exists_flow hW hWC
  have hΦlip : ∀ t y y', dist (Φ t y) (Φ t y') ≤ dist y y' * Real.exp (K * |t|) := fun t y y' => by
    have h := LipschitzFlow.dist_le (v := fun _ => W) (fun _ => hW) (hΦ y) (hΦ y') 0 t
    simpa [hΦ0] using h
  have hΦc : Continuous (uncurry Φ) := by
    refine continuous_iff_continuousAt.2 fun ⟨t₀, y₀⟩ => ?_
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun p : ℝ × (Fin n → ℝ) =>
      dist p.2 y₀ * Real.exp (K * |p.1|) + dist (Φ p.1 y₀) (Φ t₀ y₀)) (fun _ => dist_nonneg)
      (fun p => (dist_triangle _ (Φ p.1 y₀) _).trans (add_le_add (hΦlip _ _ _) le_rfl))
      (Continuous.tendsto' ?_ _ _ (by simp))
    have h : Continuous fun t => Φ t y₀ := continuous_iff_continuousAt.2 fun t =>
      (hΦ y₀ t).continuousAt
    fun_prop
  set x : X → ℝ → Fin n → ℝ := fun z r => e (κ (L z r)) with hx
  have hxd : ∀ z, ρ z < 2 → ∀ r ∈ Ioo (0 : ℝ) 2,
      HasDerivAt (x z) ((a (L z r))⁻¹ • W (x z r)) r := by
    intro z hz r hr
    have h : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℝ) (x z) r
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((a (L z r))⁻¹ • F (κ (L z r)))) := by
      refine ((hes.mdifferentiable (by simp) (κ (L z r))).hasMFDerivAt.comp r
        (hd z hz r hr)).congr_mfderiv (ContinuousLinearMap.ext fun b => ?_)
      show (show E →L[ℝ] Fin n → ℝ from mfderiv I 𝓘(ℝ, Fin n → ℝ) e (κ (L z r)))
        ((show ℝ from b) • ((a (L z r))⁻¹ • (show E from w (κ (L z r))))) = _
      rw [map_smul, map_smul]
      rfl
    have h' : HasFDerivAt (x z)
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((a (L z r))⁻¹ • F (κ (L z r)))) r :=
      hasMFDerivAt_iff_hasFDerivAt.1 h
    rw [show W (x z r) = F (κ (L z r)) from hWe _]
    exact h'.hasDerivAt.congr_deriv (one_smul ℝ _)
  have hlow : ∀ z, ρ z < 2 → ∀ r ∈ Ioo (0 : ℝ) 2, c ≤ a (L z r) := fun z hz r hr =>
    hca _ ((happ z hz r hr).trans_lt hr.2)
  set B : ℝ≥0 := c⁻¹.toNNReal * C
  have hB : ∀ z, ρ z < 2 → ∀ r ∈ Ioo (0 : ℝ) 2, ‖(a (L z r))⁻¹ • W (x z r)‖₊ ≤ B := by
    intro z hz r hr
    rw [← NNReal.coe_le_coe, coe_nnnorm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (hc.trans_le (hlow z hz r hr))), NNReal.coe_mul,
      Real.coe_toNNReal _ (inv_nonneg.2 hc.le)]
    exact mul_le_mul (inv_anti₀ hc (hlow z hz r hr)) (hWC _) (norm_nonneg _) (inv_nonneg.2 hc.le)
  have hend : ∀ z, ∃ p : M, ρ z < 2 → ∀ r ∈ Ioo (0 : ℝ) 2, dist (x z r) (e p) ≤ B * r := by
    intro z
    by_cases hz : ρ z < 2
    swap; · exact ⟨Classical.arbitrary M, fun h => absurd h hz⟩
    obtain ⟨g, hg, hgx⟩ := exists_extension_zero (hxd z hz) (hB z hz)
    obtain ⟨p, hp⟩ : g 0 ∈ range e := by
      refine hce.isClosed_range.mem_of_tendsto ((hg.continuous.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))) ?_
      filter_upwards [Ioo_mem_nhdsGT two_pos] with r hr using hgx hr ▸ mem_range_self _
    refine ⟨p, fun _ r hr => ?_⟩
    rw [hp, hgx hr]
    simpa [Real.dist_eq, abs_of_pos hr.1] using hg.dist_le_mul r 0
  choose En hEn using hend
  have hxc : ContinuousOn (fun p : X × ℝ => x p.1 p.2) ({z | ρ z < 2} ×ˢ Ioo 0 2) :=
    (hce.continuous.comp hκ).comp_continuousOn hL
  have hopen : IsOpen ({z | ρ z < 2} ×ˢ Ioo (0 : ℝ) 2) :=
    (isOpen_lt hρ continuous_const).prod isOpen_Ioo
  have hlim : ∀ z, ρ z < 2 → Tendsto (x z) (𝓝[>] 0) (𝓝 (e (En z))) := fun z hz => by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
      ((Continuous.tendsto' (by fun_prop) 0 0 (mul_zero (B : ℝ))).mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsGT two_pos] with r hr using hEn z hz r hr
  have hEc : ∀ z, ρ z < 2 → ContinuousAt (fun y => e (En y)) z := by
    intro z hz
    refine Metric.continuousAt_iff'.2 fun ε hε => ?_
    obtain ⟨r, hr, hrε⟩ : ∃ r ∈ Ioo (0 : ℝ) 2, (B : ℝ) * r < ε / 3 := by
      have h : Tendsto (fun r => (B : ℝ) * r) (𝓝[>] 0) (𝓝 0) :=
        (Continuous.tendsto' (by fun_prop) 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds
      exact ((eventually_of_mem (Ioo_mem_nhdsGT two_pos) fun r hr => hr).and
        (h.eventually_lt_const (by linarith))).exists
    have hcz : ContinuousAt (fun y => x y r) z :=
      (hxc.continuousAt (hopen.mem_nhds (show (z, r) ∈ _ from ⟨hz, hr⟩))).comp
        (f := fun y => (y, r)) (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [Metric.continuousAt_iff'.1 hcz (ε / 3) (by linarith),
      (isOpen_lt hρ continuous_const).mem_nhds hz] with y hy hy2
    calc dist (e (En y)) (e (En z))
        ≤ dist (e (En y)) (x y r) + dist (x y r) (x z r) + dist (x z r) (e (En z)) :=
          dist_triangle4 _ _ _ _
      _ < ε := by
          rw [dist_comm (e (En y))]
          linarith [hEn y hy2 r hr, hEn z hz r hr]
  refine ⟨En, fun p hp => ?_, fun z hz r hr => ?_, fun z z' hz hz' heq ε hε => ?_⟩
  · obtain ⟨hz, h0, h2⟩ := hp
    rcases h0.eq_or_lt with h0 | h0
    · rw [hce.isInducing.continuousWithinAt_iff]
      refine Metric.continuousWithinAt_iff'.2 fun ε hε => ?_
      have hfst : ∀ᶠ y in 𝓝[{z | ρ z < 2} ×ˢ Ico 0 2] p,
          dist (e (En y.1)) (e (En p.1)) < ε / 2 ∧ (B : ℝ) * y.2 < ε / 2 := by
        refine nhdsWithin_le_nhds (Filter.Eventually.and
          ((continuous_fst.tendsto p).eventually
            (Metric.continuousAt_iff'.1 (hEc p.1 hz) (ε / 2) (half_pos hε))) ?_)
        exact (((continuous_const.mul continuous_snd).tendsto' p ((B : ℝ) * p.2) rfl)).eventually
          (eventually_lt_nhds (by rw [← h0, mul_zero]; exact half_pos hε))
      filter_upwards [hfst, self_mem_nhdsWithin] with y ⟨hy1, hy2⟩ hy
      simp only [comp_apply, ← h0, lt_irrefl, if_false]
      by_cases hy0 : 0 < y.2
      · rw [if_pos hy0]
        exact (dist_triangle _ (e (En y.1)) _).trans_lt
          (by linarith [hEn y.1 hy.1 y.2 ⟨hy0, hy.2.2⟩])
      · rw [if_neg hy0]
        linarith
    · have hcont : ContinuousAt (fun p : X × ℝ => κ (L p.1 p.2)) p :=
        hκ.continuousAt.comp (hL.continuousAt (hopen.mem_nhds ⟨hz, h0, h2⟩))
      refine (hcont.congr ?_).continuousWithinAt
      filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds h0)] with q hq
      rw [if_pos hq]
  · have hw' : ρ (L z r) < 2 := (happ z hz r hr).trans_lt hr.2
    refine hce.injective (tendsto_nhds_unique (hlim _ hw') ((hlim z hz).congr' ?_))
    filter_upwards [Ioo_mem_nhdsGT two_pos] with s hs
    simp only [hx, hline z hz r hr s hs]
  · have key : ∀ z, ρ z < 2 → ∃ σ : ℝ → ℝ, Continuous σ ∧ σ 0 = 0 ∧
        (∀ r ∈ Ioo (0 : ℝ) 2, 0 < σ r) ∧ ∀ r ∈ Ioo (0 : ℝ) 2, x z r = Φ (σ r) (e (En z)) :=
      fun z hz => exists_time hW hΦ0 hΦ hΦc (SmoothFlow.flow_add hW hΦ0 hΦ) (A := c⁻¹.toNNReal)
        ((ha.comp_continuousOn (hL.comp (continuous_const.prodMk continuous_id).continuousOn
          fun r hr => ⟨hz, hr⟩)).inv₀ fun r hr => (hc.trans_le (hlow z hz r hr)).ne')
        (fun r hr => ⟨inv_pos.2 (hc.trans_le (hlow z hz r hr)), by
          rw [Real.coe_toNNReal _ (inv_nonneg.2 hc.le)]
          exact inv_anti₀ hc (hlow z hz r hr)⟩)
        (hxd z hz) (hlim z hz)
    obtain ⟨σ, hσc, hσ0, hσpos, hσ⟩ := key z hz
    obtain ⟨σ', hσc', hσ0', hσpos', hσ'⟩ := key z' hz'
    set d := min ε 1 / 2 with hd_def
    have hd0 : 0 < d := half_pos (lt_min hε one_pos)
    have hd2 : d < ε ∧ d < 2 :=
      ⟨by linarith [min_le_left ε 1], by linarith [min_le_right ε (1 : ℝ)]⟩
    set s := min (σ d) (σ' d) with hs_def
    have hs : 0 < s := lt_min (hσpos d ⟨hd0, hd2.2⟩) (hσpos' d ⟨hd0, hd2.2⟩)
    obtain ⟨r, hr, hrs⟩ := intermediate_value_Ioc hd0.le hσc.continuousOn
      ⟨by rwa [hσ0], min_le_left _ _⟩
    obtain ⟨r', hr', hrs'⟩ := intermediate_value_Ioc hd0.le hσc'.continuousOn
      ⟨by rwa [hσ0'], min_le_right (σ d) (σ' d)⟩
    refine ⟨r, ⟨hr.1, hr.2.trans_lt hd2.1⟩, r', ⟨hr'.1, hr'.2.trans_lt hd2.1⟩, hce.injective ?_⟩
    show x z r = x z' r'
    rw [hσ r ⟨hr.1, hr.2.trans_lt hd2.2⟩, hσ' r' ⟨hr'.1, hr'.2.trans_lt hd2.2⟩, hrs, hrs', heq]

end Manifold
