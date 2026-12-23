import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement
import Canon.Other.Proofs.Lemmas.Manifold.Link.Motion

/-!
# Pushing one curve onto a nearby one in a window

Two families of curves in a vector space that start at one immersed curve and differ only near one
parameter are carried onto each other, at times near the start, by displacements with small
derivative and support near the point. In an embedded window these give motions of the manifold.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A map of the line with derivative near one has a smooth left inverse with derivative at most
two. -/
theorem exists_leftInverse_of_deriv_near_one {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hd : ∀ t, |deriv h t - 1| ≤ 1 / 2) :
    ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ (∀ t, k (h t) = t) ∧ ∀ x, |deriv k x| ≤ 2 := by
  obtain ⟨T, U, -, hU, hUT, hTU, -, hT1, -⟩ := exists_isotopy_of_small (X := fun t => h t - t)
    (hh.sub contDiff_id) fun t => by
      have hdd : HasDerivAt (fun t => h t - t) (deriv h t - 1) t :=
        ((hh.differentiable (by simp) t).hasDerivAt).sub (hasDerivAt_id' t)
      rw [← NNReal.coe_le_coe, coe_nnnorm, hdd.hasFDerivAt.fderiv,
        ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs]
      exact_mod_cast (hd t).trans (le_refl _)
  have hT : T 1 = h := funext fun t => by simp [hT1]
  have hUs : ContDiff ℝ ∞ (U 1) := hU.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨U 1, hUs, fun t => by rw [← hT]; exact hUT 1 t, fun x => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t, h t = x := ⟨U 1 x, by rw [← hT]; exact hTU 1 x⟩
  have hcomp : HasDerivAt (U 1 ∘ h) (deriv (U 1) (h t) * deriv h t) t :=
    (hUs.differentiable (by simp) _).hasDerivAt.comp t (hh.differentiable (by simp) t).hasDerivAt
  have h1 : deriv (U 1) (h t) * deriv h t = 1 := by
    have hid : U 1 ∘ h = id := funext fun s => by rw [← hT]; exact hUT 1 s
    rw [hid] at hcomp
    exact hcomp.unique (hasDerivAt_id t)
  have h2 : 1 / 2 ≤ |deriv h t| := by
    have := abs_le.1 (hd t)
    exact le_trans (by linarith) (le_abs_self _)
  have h3 := congrArg abs h1
  rw [abs_mul, abs_one] at h3
  nlinarith [abs_nonneg (deriv (U 1) (h t))]

/-- Smoothness on an open set and a cut-off supported in it give smoothness on the line. -/
lemma contDiff_bump_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {κ : ℝ → ℝ}
    {f : ℝ → G} {S : Set ℝ} (hκ : ContDiff ℝ ∞ κ) (hS : IsOpen S) (hf : ContDiffOn ℝ ∞ f S)
    (hsupp : tsupport κ ⊆ S) : ContDiff ℝ ∞ fun t => κ t • f t :=
  contDiff_iff_contDiffAt.2 fun t => by
    by_cases ht : t ∈ S
    · exact hκ.contDiffAt.smul (hf.contDiffAt (hS.mem_nhds ht))
    · refine (contDiffAt_const (c := (0 : G))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport κ).isOpen_compl.mem_nhds fun h => ht (hsupp h)] with s hs
      simp [image_eq_zero_of_notMem_tsupport hs]

/-- The velocities of the curves of a family depend continuously on both parameters. -/
lemma continuousAt_deriv_slice {a : ℝ × ℝ → F} {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (ha : ContDiffOn ℝ ∞ a O) {q : ℝ × ℝ} (hq : q ∈ O) :
    ContinuousAt (fun q : ℝ × ℝ => deriv (fun t => a (q.1, t)) q.2) q := by
  have hc : ContinuousOn (fun q => fderiv ℝ a q (0, 1)) O :=
    (ha.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const
  refine (hc.continuousAt (hO.mem_nhds hq)).congr ?_
  filter_upwards [hO.mem_nhds hq] with r hr
  have hd := ((ha.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hr)).hasFDerivAt
  have hc' : HasDerivAt (fun t : ℝ => (r.1, t)) ((0 : ℝ), (1 : ℝ)) r.2 :=
    (hasDerivAt_const r.2 r.1).prodMk (hasDerivAt_id' r.2)
  exact (hd.comp_hasDerivAt r.2 hc').deriv.symm

/-- Two families of curves through one immersed curve that differ only near the parameter `0`
are carried onto each other, near the starting time, by displacements with small derivative that
vanish off a given cut-off. The width `w` depends on the starting curve alone. -/
theorem exists_width_of_deriv_ne_zero {c₀ : ℝ → F} {S : Set ℝ} (hS : IsOpen S) (h0 : (0 : ℝ) ∈ S)
    (hc₀ : ContDiffOn ℝ ∞ c₀ S) (hne : deriv c₀ 0 ≠ 0) :
    ∃ w₀ > 0, ∀ w ∈ Ioc (0 : ℝ) w₀, ∀ χ : F → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      (∀ t ∈ Icc (-w) w, χ =ᶠ[𝓝 (c₀ t)] 1) →
      ∀ (u₀ : ℝ) (a b : ℝ × ℝ → F) (O : Set (ℝ × ℝ)), IsOpen O →
        {u₀} ×ˢ Icc (-(3 * w)) (3 * w) ⊆ O → ContDiffOn ℝ ∞ a O → ContDiffOn ℝ ∞ b O →
        (∀ t ∈ Icc (-(3 * w)) (3 * w), a (u₀, t) = c₀ t) →
        (∀ t, a (u₀, t) = b (u₀, t)) →
        (∀ u, ∀ t ∈ Icc (-(3 * w)) (3 * w), w ≤ |t| → b (u, t) = a (u, t)) →
        ∀ᶠ u in 𝓝 u₀, ∃ X : F → F, ContDiff ℝ ∞ X ∧ (∀ x, ‖fderiv ℝ X x‖₊ ≤ 1 / 2) ∧
          (∀ x, χ x = 0 → X x = 0) ∧
          ∀ t ∈ Icc (-(2 * w)) (2 * w), a (u, t) + X (a (u, t)) = b (u, t) := by
  obtain ⟨μ, hμ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hne
  let k : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
  obtain ⟨K, hK⟩ := ((k.contDiff (n := ⊤)).continuous_deriv
    (by simp)).bounded_above_of_compact_support
    k.hasCompactSupport.deriv
  have hK0 : 0 ≤ K := le_trans (norm_nonneg _) (hK 0)
  set δ : ℝ := 1 / (4 * (4 * K + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  set g : ℝ → ℝ := fun t => μ (c₀ t) - μ (c₀ 0) with hg
  have hgs : ContDiffOn ℝ ∞ g S := (μ.contDiff.comp_contDiffOn hc₀).sub contDiffOn_const
  have hgd : ∀ t ∈ S, deriv g t = μ (deriv c₀ t) := fun t ht =>
    (((μ.hasFDerivAt.comp_hasDerivAt t
      ((hc₀.differentiableOn (by simp)).differentiableAt (hS.mem_nhds ht)).hasDerivAt)).sub_const
        (μ (c₀ 0))).deriv
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ S ∧ |deriv g t - 1| < δ := by
    refine (hS.eventually_mem h0).and ?_
    have hc : ContinuousAt (fun t => |deriv g t - 1|) 0 :=
      (((hgs.continuousOn_deriv_of_isOpen hS (by simp)).continuousAt
        (hS.mem_nhds h0)).sub continuousAt_const).abs
    exact hc.eventually (gt_mem_nhds (by simpa [hgd 0 h0, hμ] using hδ0))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε / 4, by positivity,
    fun w ⟨hw, hw'⟩ χ hχ hχc hχ1 u₀ a b O hO hIO ha hb ha0 hab hag => ?_⟩
  set I : Set ℝ := Icc (-(3 * w)) (3 * w) with hI
  have hIb : ∀ t ∈ I, t ∈ S ∧ |deriv g t - 1| < δ := fun t ht => hball (by
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (abs_le.2 ⟨ht.1, ht.2⟩) (by linarith))
  have hgI : ∀ t ∈ I, |g t - t| ≤ 3 * δ * w := fun t ht => by
    have h := (convex_Icc (-(3 * w)) (3 * w)).norm_image_sub_le_of_norm_deriv_le
      (f := fun t => g t - t) (C := δ)
        (fun s hs => ((hgs.differentiableOn (by simp)).differentiableAt
        (hS.mem_nhds (hIb s hs).1)).sub differentiableAt_id) (fun s hs => by
        rw [deriv_fun_sub ((hgs.differentiableOn (by simp)).differentiableAt
          (hS.mem_nhds (hIb s hs).1)) differentiableAt_fun_id, deriv_id'', Real.norm_eq_abs]
        exact (hIb s hs).2.le) (show (0 : ℝ) ∈ I from ⟨by linarith, by linarith⟩) ht
    simp only [hg, sub_self, sub_zero, Real.norm_eq_abs] at h ⊢
    refine h.trans ?_
    rw [show 3 * δ * w = δ * (3 * w) by ring]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨ht.1, ht.2⟩) hδ0.le
  set κ : ℝ → ℝ := fun t => k (t / w) with hκdef
  have hκs : ContDiff ℝ ∞ κ := k.contDiff.comp (contDiff_id.div_const w)
  have hκ1 : ∀ t ∈ Icc (-(2 * w)) (2 * w), κ t = 1 := fun t ht => k.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hw, div_le_iff₀ hw]
    exact abs_le.2 ⟨ht.1, ht.2⟩)
  have hκsupp : tsupport κ ⊆ I := closure_minimal (fun t ht => by
    by_contra h
    refine ht (k.zero_of_le_dist ?_)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hw]
    show (3 : ℝ) ≤ _
    rw [le_div_iff₀ hw]
    exact le_of_not_gt fun h' => h ⟨(abs_lt.1 h').1.le, (abs_lt.1 h').2.le⟩) isClosed_Icc
  have hκd : ∀ t, |deriv κ t| ≤ K / w := fun t => by
    have hd : HasDerivAt κ (deriv k (t / w) * (1 / w)) t :=
      ((k.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp t
        ((hasDerivAt_id' t).div_const w)
    rw [hd.deriv, abs_mul, abs_div, abs_one, abs_of_pos hw, mul_one_div]
    exact div_le_div_of_nonneg_right (hK _) hw.le
  have hκb : ∀ t, |κ t| ≤ 1 := fun t => by
    rw [abs_of_nonneg k.nonneg]; exact k.le_one
  obtain ⟨Cχ, hCχ⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  obtain ⟨Cχ', hCχ'⟩ := (hχ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hχc.fderiv ℝ)
  have hCχ0 : 0 ≤ Cχ := le_trans (norm_nonneg _) (hCχ 0)
  have hCχ0' : 0 ≤ Cχ' := le_trans (norm_nonneg _) (hCχ' 0)
  set η : ℝ := 1 / (2 * ((Cχ * (K / w + 1) * 2 * ‖μ‖ + Cχ') + 1)) with hη
  have hη0 : 0 < η := by positivity
  -- the estimates near the starting time
  have hslice : ∀ (f : ℝ × ℝ → F), ContDiffOn ℝ ∞ f O → ∀ u,
      ContDiffOn ℝ ∞ (fun t => f (u, t)) {t | (u, t) ∈ O} := fun f hf u =>
    hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun t ht => ht
  have hsd : ∀ (f : ℝ × ℝ → F), ContDiffOn ℝ ∞ f O → ∀ u t, (u, t) ∈ O →
      DifferentiableAt ℝ (fun t => f (u, t)) t := fun f hf u t ht =>
    ((hslice f hf u).differentiableOn (by simp)).differentiableAt
      ((hO.preimage (by fun_prop)).mem_nhds ht)
  have est : ∀ᶠ u in 𝓝 u₀, ∀ t ∈ I, (u, t) ∈ O ∧
      |μ (a (u, t)) - μ (c₀ 0) - t| < 4 * δ * w ∧
      |μ (deriv (fun t => a (u, t)) t) - 1| < δ ∧
      ‖b (u, t) - a (u, t)‖ < η ∧
      ‖deriv (fun t => b (u, t)) t - deriv (fun t => a (u, t)) t‖ < η ∧
      (t ∈ Icc (-w) w → χ (a (u, t)) = 1) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have hq : (u₀, t) ∈ O := hIO ⟨rfl, ht⟩
    have hac := ha.continuousOn.continuousAt (hO.mem_nhds hq)
    have hbc := hb.continuousOn.continuousAt (hO.mem_nhds hq)
    have hda := continuousAt_deriv_slice hO ha hq
    have hdb := continuousAt_deriv_slice hO hb hq
    refine (hO.eventually_mem hq).and ?_
    refine ((((μ.continuous.continuousAt.comp hac).sub continuousAt_const).sub
      continuousAt_snd).abs.eventually (gt_mem_nhds ?_)).and ?_
    · simp only [Pi.sub_apply, comp_apply, ha0 t ht]
      exact (hgI t ht).trans_lt (by nlinarith [mul_pos hδ0 hw])
    refine ((((μ.continuous.continuousAt.comp hda).sub continuousAt_const).abs).eventually
      (gt_mem_nhds ?_)).and ?_
    · simp only [Pi.sub_apply, comp_apply]
      have he : deriv (fun t => a (u₀, t)) t = deriv c₀ t := by
        have hw_ : (fun t => a (u₀, t)) =ᶠ[𝓝[I] t] c₀ :=
          eventually_nhdsWithin_of_forall fun s hs => ha0 s hs
        have hu := uniqueDiffOn_Icc (show -(3 * w) < 3 * w by linarith) t ht
        rw [← (hsd a ha u₀ t hq).derivWithin hu,
          ← ((hc₀.differentiableOn (by simp)).differentiableAt
            (hS.mem_nhds (hIb t ht).1)).derivWithin
            hu, hw_.derivWithin_eq (ha0 t ht)]
      rw [he, ← hgd t (hIb t ht).1]
      exact (hIb t ht).2
    refine (((hbc.sub hac).norm).eventually (gt_mem_nhds (by simpa [hab t] using hη0))).and ?_
    refine (((hdb.sub hda).norm).eventually (gt_mem_nhds ?_)).and ?_
    · simp only [Pi.sub_apply]
      rw [show (fun t => b (u₀, t)) = fun t => a (u₀, t) from funext fun s => (hab s).symm]
      simpa using hη0
    by_cases htw : t ∈ Icc (-w) w
    · filter_upwards [hac.eventually ((ha0 t ht).symm ▸ hχ1 t htw)] with q hq' _
      exact hq'
    · filter_upwards [continuousAt_snd.eventually (isClosed_Icc.isOpen_compl.mem_nhds htw)]
        with q hq' h
      exact absurd h hq'
  filter_upwards [est] with u hu
  have hTo : IsOpen {t : ℝ | (u, t) ∈ O} := hO.preimage (by fun_prop)
  have hIu : I ⊆ {t : ℝ | (u, t) ∈ O} := fun t ht => (hu t ht).1
  have hsu : tsupport κ ⊆ {t : ℝ | (u, t) ∈ O} := hκsupp.trans hIu
  set h : ℝ → ℝ := fun t => μ (a (u, t)) - μ (c₀ 0) with hh
  set H : ℝ → ℝ := fun t => t + κ t • (h t - t) with hH
  have hhs : ContDiffOn ℝ ∞ h {t : ℝ | (u, t) ∈ O} :=
    (μ.contDiff.comp_contDiffOn (hslice a ha u)).sub contDiffOn_const
  have hHs : ContDiff ℝ ∞ H :=
    contDiff_id.add (contDiff_bump_smul hκs hTo (hhs.sub contDiffOn_id) hsu)
  have hzero : ∀ t ∉ I, κ =ᶠ[𝓝 t] 0 := fun t ht => by
    filter_upwards [(isClosed_tsupport κ).isOpen_compl.mem_nhds fun h' => ht (hκsupp h')] with s hs
    exact image_eq_zero_of_notMem_tsupport hs
  have hH' : ∀ t, |deriv H t - 1| ≤ 1 / 2 := fun t => by
    by_cases ht : t ∈ I
    · obtain ⟨-, h₁, h₂, -⟩ := hu t ht
      have hd : HasDerivAt h (μ (deriv (fun t => a (u, t)) t)) t :=
        (μ.hasFDerivAt.comp_hasDerivAt t (hsd a ha u t (hIu ht)).hasDerivAt).sub_const _
      have : HasDerivAt H _ t := (hasDerivAt_id' t).add
        (((hκs.differentiable (by simp) t).hasDerivAt).smul (hd.sub (hasDerivAt_id' t)))
      rw [this.deriv]
      simp only [smul_eq_mul, add_sub_cancel_left]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have e₁ : |κ t| * |μ (deriv (fun t => a (u, t)) t) - 1| ≤ δ :=
        (mul_le_of_le_one_left (abs_nonneg _) (hκb t)).trans h₂.le
      have e₂ : |deriv κ t| * |h t - t| ≤ K / w * (4 * δ * w) :=
        mul_le_mul (hκd t) h₁.le (abs_nonneg _) (by positivity)
      have e₃ : K / w * (4 * δ * w) + δ ≤ 1 / 2 := by
        rw [show K / w * (4 * δ * w) = 4 * K * δ by field_simp, hδ]
        field_simp
        linarith
      linarith
    · have hev : H =ᶠ[𝓝 t] id := by
        filter_upwards [hzero t ht] with s hs
        simp [H, hs]
      simp [hev.deriv_eq]
  obtain ⟨U, hU, hUH, hU'⟩ := exists_leftInverse_of_deriv_near_one hHs hH'
  set D : ℝ → F := fun t => κ t • (b (u, t) - a (u, t)) with hD
  have hDs : ContDiff ℝ ∞ D :=
    contDiff_bump_smul hκs hTo ((hslice b hb u).sub (hslice a ha u)) hsu
  have hDb : ∀ t, ‖D t‖ ≤ η ∧ ‖deriv D t‖ ≤ (K / w + 1) * η := fun t => by
    by_cases ht : t ∈ I
    · obtain ⟨-, -, -, h₃, h₄, -⟩ := hu t ht
      refine ⟨?_, ?_⟩
      · rw [hD, norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hκb t)).trans h₃.le
      · have hdD : HasDerivAt D _ t := ((hκs.differentiable (by simp) t).hasDerivAt).smul
          ((hsd b hb u t (hIu ht)).hasDerivAt.sub (hsd a ha u t (hIu ht)).hasDerivAt)
        rw [hdD.deriv]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul, one_mul,
          add_comm (K / w * η)]
        exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (hκb t)).trans h₄.le)
          (mul_le_mul (hκd t) h₃.le (norm_nonneg _) (by positivity))
    · have hev : D =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [hzero t ht] with s hs
        simp [D, hs]
      simp only [hev.deriv_eq, deriv_const, norm_zero, hev.self_of_nhds]
      exact ⟨hη0.le, by positivity⟩
  set ν : F → ℝ := fun x => μ x - μ (c₀ 0)
  refine ⟨fun x => χ x • D (U (ν x)), hχ.smul (hDs.comp (hU.comp (μ.contDiff.sub contDiff_const))),
    fun x => ?_, fun x hx => by simp [hx], fun t ht => ?_⟩
  · rw [← NNReal.coe_le_coe, coe_nnnorm]
    have hUD : HasDerivAt (D ∘ U) (deriv U (ν x) • deriv D (U (ν x))) (ν x) :=
      (hDs.differentiable (by simp) _).hasDerivAt.scomp _
        (hU.differentiable (by simp) _).hasDerivAt
    have hν : HasFDerivAt ν μ x := μ.hasFDerivAt.sub_const _
    have hd : HasFDerivAt (fun x => χ x • D (U (ν x))) _ x :=
      (hχ.differentiable (by simp) x).hasFDerivAt.smul (hUD.hasFDerivAt.comp x hν)
    rw [hd.fderiv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
    have e₁ : ‖(ContinuousLinearMap.toSpanSingleton ℝ (deriv U (ν x) • deriv D (U (ν x)))).comp μ‖
        ≤ 2 * ((K / w + 1) * η) * ‖μ‖ := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [ContinuousLinearMap.norm_toSpanSingleton, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hU' _) (hDb _).2 (norm_nonneg _) (by norm_num)
    have e₂ : η * (Cχ * (K / w + 1) * 2 * ‖μ‖ + Cχ') ≤ 1 / 2 := by
      rw [hη, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      linarith
    calc _ ≤ Cχ * (2 * ((K / w + 1) * η) * ‖μ‖) + Cχ' * η :=
          add_le_add (mul_le_mul (hCχ x) e₁ (norm_nonneg _) hCχ0)
            (mul_le_mul (hCχ' x) (hDb _).1 (norm_nonneg _) hCχ0')
      _ ≤ ((1 / 2 : NNReal) : ℝ) := by push_cast; linarith
  · have htI : t ∈ I := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hUt : U (ν (a (u, t))) = t := by
      have := hUH t
      simpa [H, h, ν, hκ1 t ht] using this
    simp only [hUt, hD, hκ1 t ht, one_smul]
    rcases lt_or_ge |t| w with h' | h'
    · rw [(hu t htI).2.2.2.2.2 ⟨(abs_lt.1 h').1.le, (abs_lt.1 h').2.le⟩, one_smul]
      abel
    · rw [hag u t htI h', sub_self, smul_zero, add_zero]

end Canon
