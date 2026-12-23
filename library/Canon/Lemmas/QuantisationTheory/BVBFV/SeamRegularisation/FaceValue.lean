/-
Functions whose normal derivative has an integrable growth at a face.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.FlatComposition
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Face values

Let `G (u, t)` be smooth for `0 < t` with a derivative in `t` growing of an order `δ < 1`, with all
its derivatives.  Then `G` has a value at `t = 0`, and once this is zero `G` vanishes there of
order `1 - δ`, with all its derivatives.  So tangential coefficients meet the hypothesis of flat
pull-back as soon as the normal derivative does.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.exists_faceValue`: the value and the rate.
* `QuantisationTheory.BVBFV.SeamRegularisation.hasOrder_sub_one_of_tendsto`: the vanishing.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module
open scoped ContDiff Topology

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {U : Set X} {G H : X × (Unit → ℝ) → W} {δ : ℝ}

/-- The derivative in the height. -/
def heightDeriv (G : X × (Unit → ℝ) → W) (p : X × (Unit → ℝ)) : W :=
  fderiv ℝ G p (0, Pi.single () 1)

/-- Growth depends only on the values where the height is positive. -/
theorem HasOrder.congr {ι : Type*} [Fintype ι] [DecidableEq ι] (hU : IsOpen U) :
    ∀ {r : ℕ} {k : ι → ℝ} {G H : X × (ι → ℝ) → W}, HasOrder U r k G →
      EqOn G H (U ×ˢ univ.pi fun _ => Ioi 0) → HasOrder U r k H
  | 0, k, G, H, h, he => hasOrder_zero.2 fun x hx b => by
    obtain ⟨C, hC⟩ := hasOrder_zero.1 h x hx b
    exact ⟨C, (hC.and (hU.eventually_mem hx)).mono fun u hu t ht =>
      he (show (u, t) ∈ U ×ˢ univ.pi fun _ => Ioi (0 : ℝ) from ⟨hu.2, fun i _ => (ht i).1⟩) ▸
        hu.1 t ht⟩
  | r + 1, k, G, H, h, he => by
    have hd : ∀ v, EqOn (fun p => fderiv ℝ G p v) (fun p => fderiv ℝ H p v)
        (U ×ˢ univ.pi fun _ => Ioi 0) := fun v p hp => by
      have hev : G =ᶠ[𝓝 p] H := eventually_of_mem ((hU.prod (isOpen_set_pi finite_univ fun _ _ =>
        isOpen_Ioi)).mem_nhds hp) he
      simp only [hev.fderiv_eq]
    exact hasOrder_succ.2 ⟨(hasOrder_succ.1 h).1.congr hU he,
      fun v => ((hasOrder_succ.1 h).2.1 v).congr hU (hd _),
      fun j => ((hasOrder_succ.1 h).2.2 j).congr hU (hd _)⟩

/-- Along a line of heights the derivative is the derivative in the height. -/
theorem hasDerivAt_height (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G (U ×ˢ univ.pi fun _ => Ioi 0))
    {u : X} (hu : u ∈ U) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s => G (u, fun _ => s)) (heightDeriv G (u, fun _ => s)) s := by
  have hd := ((hG.contDiffAt ((hU.prod (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi)).mem_nhds
    (show (u, fun _ : Unit => s) ∈ U ×ˢ univ.pi fun _ => Ioi (0 : ℝ) from
      ⟨hu, fun _ _ => hs⟩))).differentiableAt (by simp)).hasFDerivAt
  have hp : HasDerivAt (fun s : ℝ => (u, fun _ : Unit => s)) ((0 : X), Pi.single () (1 : ℝ)) s :=
    (hasDerivAt_const s u).prodMk (hasDerivAt_pi.2 fun i => by rcases i; simpa [Pi.single_eq_same] using hasDerivAt_id' s)
  exact hd.comp_hasDerivAt s hp

/-- **A face value with its rate.** -/
theorem exists_faceValue [CompleteSpace W] (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ univ.pi fun _ => Ioi 0)) (hδ : δ < 1)
    (h : HasOrder U 0 (fun _ => δ) (heightDeriv G)) :
    ∃ L : X → W, ∀ x ∈ U, ∀ b : ℝ, ∃ C : ℝ, ∀ᶠ u in 𝓝 x, ∀ t : Unit → ℝ,
      (∀ i, t i ∈ Ioc 0 b) → ‖G (u, t) - L u‖ ≤ C * t () ^ (1 - δ) := by
  refine ⟨fun u => limUnder (𝓝[>] (0 : ℝ)) fun s => G (u, fun _ => s), fun x hx b => ?_⟩
  obtain ⟨C₀, hC⟩ := hasOrder_zero.1 h x hx (max b 1)
  set K := |C₀| / (1 - δ)
  refine ⟨K, (hC.and (hU.eventually_mem hx)).mono fun u ⟨hu, huU⟩ => ?_⟩
  have hstep : ∀ {s t : ℝ}, 0 < s → s ≤ t → t ≤ max b 1 →
      ‖G (u, fun _ => t) - G (u, fun _ => s)‖ ≤ K * t ^ (1 - δ) := by
    intro s t hs hst htb
    have hB : ∀ y ∈ Icc s t, HasDerivAt (fun y => K * y ^ (1 - δ) - K * s ^ (1 - δ))
        (|C₀| * y ^ (-δ)) y := fun y hy => by
      refine (((Real.hasDerivAt_rpow_const (p := 1 - δ)
        (Or.inl (hs.trans_le hy.1).ne')).const_mul K).sub_const _).congr_deriv ?_
      rw [show 1 - δ - 1 = -δ by ring, ← mul_assoc, div_mul_cancel₀ _ (sub_pos.2 hδ).ne']
    have hf : ∀ y ∈ Icc s t, HasDerivAt (fun y => G (u, fun _ => y) - G (u, fun _ => s))
        (heightDeriv G (u, fun _ => y)) y := fun y hy =>
      (hasDerivAt_height hU hG huU (hs.trans_le hy.1)).sub_const _
    refine (image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (fun y hy => (hf y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hf y (Ico_subset_Icc_self hy)).hasDerivWithinAt) (by simp)
      (fun y hy => (hB y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hB y (Ico_subset_Icc_self hy)).hasDerivWithinAt) (fun y hy => ?_)
      (right_mem_Icc.2 hst)).trans ?_
    · have hy0 : 0 < y := hs.trans_le hy.1
      refine (hu (fun _ => y) fun _ => ⟨hy0, hy.2.le.trans htb⟩).trans ?_
      rw [Finset.univ_unique, Finset.prod_singleton]
      exact mul_le_mul_of_nonneg_right (le_abs_self C₀) (Real.rpow_nonneg hy0.le _)
    · exact sub_le_self _ (mul_nonneg (div_nonneg (abs_nonneg _) (sub_pos.2 hδ).le)
        (Real.rpow_nonneg hs.le _))
  have hlim : Tendsto (fun s => G (u, fun _ => s)) (𝓝[>] 0)
      (𝓝 (limUnder (𝓝[>] (0 : ℝ)) fun s => G (u, fun _ => s))) := by
    refine tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.1 ?_)
    refine Metric.cauchy_iff.2 ⟨map_neBot, fun ε hε => ?_⟩
    have hz : Tendsto (fun s : ℝ => 2 * (K * s ^ (1 - δ))) (𝓝[>] 0) (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 (1 - δ) (Or.inr (sub_pos.2 hδ).le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).const_mul K |>.const_mul 2
      simpa [Real.zero_rpow (sub_pos.2 hδ).ne'] using this
    obtain ⟨T, hT, hTb, hT0⟩ := ((hz.eventually (gt_mem_nhds hε)).and
      ((Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)))).exists.imp fun T hT =>
        (⟨hT.1, hT.2.2, hT.2.1⟩ : 2 * (K * T ^ (1 - δ)) < ε ∧ T ≤ 1 ∧ 0 < T)
    refine ⟨_, image_mem_map (Ioc_mem_nhdsGT hT0), ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨c, hc, rfl⟩
    rw [dist_eq_norm]
    have h1 := hstep ha.1 ha.2 (hTb.trans (le_max_right _ _))
    have h2 := hstep hc.1 hc.2 (hTb.trans (le_max_right _ _))
    calc ‖G (u, fun _ => a) - G (u, fun _ => c)‖
        = ‖(G (u, fun _ => T) - G (u, fun _ => c)) - (G (u, fun _ => T) - G (u, fun _ => a))‖ := by
          rw [sub_sub_sub_cancel_left]
      _ ≤ K * T ^ (1 - δ) + K * T ^ (1 - δ) := (norm_sub_le _ _).trans (add_le_add h2 h1)
      _ < ε := by linarith
  intro t ht
  rw [show t = fun _ : Unit => t () from rfl]
  refine le_of_tendsto ((tendsto_const_nhds.sub hlim).norm) ?_
  filter_upwards [Ioc_mem_nhdsGT (ht ()).1] with s hs
  exact hstep hs.1 hs.2 ((ht ()).2.trans (le_max_left _ _))

/-- **Vanishing at the face of order one less.** -/
theorem hasOrder_sub_one_of_tendsto [CompleteSpace W] (hU : IsOpen U) (hδ : δ < 1) :
    ∀ {r : ℕ} {G : X × (Unit → ℝ) → W}, ContDiffOn ℝ ∞ G (U ×ˢ univ.pi fun _ => Ioi 0) →
      HasOrder U r (fun _ => δ) (heightDeriv G) →
      (∀ u ∈ U, Tendsto (fun s => G (u, fun _ => s)) (𝓝[>] 0) (𝓝 0)) →
        HasOrder U r (fun _ => δ - 1) G
  | 0, G, hG, h, h0 => hasOrder_zero.2 fun x hx b => by
    obtain ⟨L, hL⟩ := exists_faceValue hU hG hδ h
    obtain ⟨C, hC⟩ := hL x hx (max b 1)
    refine ⟨C, (hC.and (hU.eventually_mem hx)).mono fun u ⟨hu, huU⟩ t ht => ?_⟩
    have hLu : L u = 0 := by
      refine tendsto_nhds_unique (tendsto_iff_norm_sub_tendsto_zero.2 ?_) (h0 u huU)
      refine squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _)
        (g := fun s => C * s ^ (1 - δ)) ?_ ?_
      · filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < max b 1 from lt_max_of_lt_right one_pos)]
          with s hs using hu (fun _ => s) fun _ => hs
      · have := ((Real.continuousAt_rpow_const 0 (1 - δ)
          (Or.inr (sub_pos.2 hδ).le)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).const_mul C
        simpa [Real.zero_rpow (sub_pos.2 hδ).ne'] using this
    have hu' := hu t fun i => ⟨(ht i).1, (ht i).2.trans (le_max_left _ _)⟩
    rw [hLu, sub_zero] at hu'
    rwa [Finset.univ_unique, Finset.prod_singleton, neg_sub]
  | r + 1, G, hG, h, h0 => by
    have hO : IsOpen (U ×ˢ univ.pi fun _ : Unit => Ioi (0 : ℝ)) :=
      hU.prod (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi)
    have hd : ∀ v, ContDiffOn ℝ ∞ (fun p => fderiv ℝ G p v) (U ×ˢ univ.pi fun _ => Ioi 0) :=
      fun v => (hG.fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const
    have hsymm : ∀ v, EqOn (fun p => fderiv ℝ (heightDeriv G) p (v, 0))
        (heightDeriv fun p => fderiv ℝ G p (v, 0)) (U ×ˢ univ.pi fun _ => Ioi 0) := fun v p hp => by
      have hc := hG.contDiffAt (hO.mem_nhds hp)
      have hdd : DifferentiableAt ℝ (fderiv ℝ G) p :=
        ((hG.fderiv_of_isOpen hO le_rfl).contDiffAt (hO.mem_nhds hp) :
          ContDiffAt ℝ ∞ (fderiv ℝ G) p).differentiableAt (by simp)
      simp only [heightDeriv]
      rw [show (fun p => fderiv ℝ G p (v, 0)) = fun p => fderiv ℝ G p ((v, 0) : X × (Unit → ℝ))
        from rfl, fderiv_clm_apply hdd (differentiableAt_const _),
        show fderiv ℝ (heightDeriv G) p = _ from fderiv_clm_apply hdd (differentiableAt_const _)]
      simpa using hc.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]; decide) _ _
    refine hasOrder_succ.2 ⟨hasOrder_sub_one_of_tendsto hU hδ hG (hasOrder_succ.1 h).1 h0,
      fun v => ?_, fun j => ?_⟩
    · refine hasOrder_sub_one_of_tendsto hU hδ (hd _)
        (((hasOrder_succ.1 h).2.1 v).congr hU (hsymm v)) fun u hu => ?_
      obtain ⟨L, hL⟩ := exists_faceValue hU (hd (v, 0)) hδ
        (((hasOrder_succ.1 h).2.1 v).zero.congr hU (hsymm v))
      obtain ⟨C, hC⟩ := hL u hu 1
      obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
        ((((continuous_const.add (continuous_id.smul continuous_const)).tendsto' (0 : ℝ) u
          (by simp : u + (0 : ℝ) • v = u)).eventually (hC.and (hU.eventually_mem hu))))
      have hz : Tendsto (fun s : ℝ => C * s ^ (1 - δ)) (𝓝[>] 0) (𝓝 0) := by
        have := ((Real.continuousAt_rpow_const 0 (1 - δ)
          (Or.inr (sub_pos.2 hδ).le)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).const_mul C
        simpa [Real.zero_rpow (sub_pos.2 hδ).ne'] using this
      have huni : TendstoUniformlyOn (fun (s : ℝ) (a : ℝ) =>
          fderiv ℝ G (u + a • v, fun _ => s) (v, 0)) (fun a => L (u + a • v)) (𝓝[>] 0)
          (Metric.ball 0 ρ) := Metric.tendstoUniformlyOn_iff.2 fun ε hε => by
        filter_upwards [hz.eventually (gt_mem_nhds hε), Ioc_mem_nhdsGT one_pos] with s hs hs1 a ha
        rw [dist_eq_norm, norm_sub_rev]
        exact ((hball ha).1 (fun _ => s) fun _ => hs1).trans_lt hs
      have hder := hasDerivAt_of_tendstoUniformlyOn (g := fun _ => (0 : W)) Metric.isOpen_ball huni
        (eventually_of_mem self_mem_nhdsWithin fun s (hs : (0 : ℝ) < s) a ha => by
          have hp : HasDerivAt (fun a : ℝ => ((u + a • v, fun _ : Unit => s) : X × (Unit → ℝ)))
              (v, 0) a := by
            simpa using (((hasDerivAt_id a).smul_const v).const_add u).prodMk
              (hasDerivAt_const a fun _ : Unit => s)
          exact (((hG.contDiffAt (hO.mem_nhds (show (u + a • v, fun _ : Unit => s) ∈ U ×ˢ univ.pi fun _ => Ioi (0 : ℝ) from
            ⟨(hball ha).2, fun _ _ => hs⟩))).differentiableAt
            (by simp)).hasFDerivAt).comp_hasDerivAt a hp)
        (fun a ha => h0 _ (hball ha).2) (Metric.mem_ball_self hρ)
      have hL0 : L (u + (0 : ℝ) • v) = 0 := hder.unique (hasDerivAt_const 0 0)
      have := huni.tendsto_at (Metric.mem_ball_self hρ)
      simp only [zero_smul, add_zero] at hL0 this
      rwa [hL0] at this
    · have := h.of_succ
      rcases j
      refine (this.congr hU fun p _ => rfl : HasOrder U r (fun _ => δ) fun p => fderiv ℝ G p
        (0, Pi.single () 1)) |> fun h' => ?_
      convert h' using 1
      funext i
      simp

end QuantisationTheory.BVBFV.SeamRegularisation
