/-
A family of maps of the plane made linear in a small disc by a diffeomorphism supported near it.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Spreading a germ over the plane

A family `E s` of germs of maps of the plane which fix the origin and have the identity as
differential there is, for every small `κ`, the restriction to the disc of radius `κ` of a family
of diffeomorphisms of the plane which are the identity outside the disc of radius `2 κ`.

## Main results

* `FarTopology.ConformalBlocks.exists_spread`: the diffeomorphisms.
-/

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff NNReal

namespace FarTopology.ConformalBlocks

/-- An endomorphism of the plane at distance less than one from the identity has positive
determinant. -/
theorem det_pos_of_norm_sub_lt_one {D : ℂ →L[ℝ] ℂ}
    (h : ‖D - ContinuousLinearMap.id ℝ ℂ‖ < 1) : 0 < D.det := by
  let A := D - ContinuousLinearMap.id ℝ ℂ
  let F : ℝ → ℂ →L[ℝ] ℂ := fun u => ContinuousLinearMap.id ℝ ℂ + u • A
  have hF : Continuous F := continuous_const.add (continuous_id.smul continuous_const)
  have hne : ∀ u ∈ Icc (0 : ℝ) 1, (F u).det ≠ 0 := fun u hu h0 => by
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    have e : v + u • A v = 0 := hv
    have : ‖v‖ ≤ ‖A‖ * ‖v‖ := by
      conv_lhs => rw [eq_neg_of_add_eq_zero_left e, norm_neg, norm_smul, Real.norm_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans (A.le_opNorm v)
    nlinarith [norm_pos_iff.2 hv0, show ‖A‖ < 1 from h]
  have h1 : F 1 = D := by simp [F, A]
  have h0 : (F 0).det = 1 := by
    rw [show F 0 = ContinuousLinearMap.id ℝ ℂ from ContinuousLinearMap.ext fun v => by simp [F]]
    exact LinearMap.det_id
  by_contra hc
  rw [← h1] at hc
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' zero_le_one
    (ContinuousLinearMap.continuous_det.comp hF).continuousOn
    (show (0 : ℝ) ∈ Icc (F 1).det (F 0).det from ⟨not_lt.1 hc, h0 ▸ zero_le_one⟩)
  exact hne u hu hu0

/-- A map of the plane with derivatives within one half of the identity which fixes the origin
is a bijection moving each point at most half its modulus. -/
theorem bijective_of_norm_fderiv_sub_le {f : ℂ → ℂ} (hf : Differentiable ℝ f) (h0 : f 0 = 0)
    (h : ∀ z, ‖fderiv ℝ f z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2) :
    Function.Bijective f ∧ ∀ z, ‖f z - z‖ ≤ ‖z‖ / 2 := by
  have hlip : LipschitzWith (1 / 2 : ℝ≥0) fun z => f z - z := by
    refine lipschitzWith_of_nnnorm_fderiv_le (hf.sub differentiable_id) fun z => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, fderiv_fun_sub (hf z) differentiableAt_fun_id,
      fderiv_fun_id]
    simpa using h z
  refine ⟨⟨fun a b hab => ?_, fun w => ?_⟩, fun z => ?_⟩
  · have := hlip.dist_le_mul a b
    rw [dist_eq_norm, dist_eq_norm, hab, show f b - a - (f b - b) = -(a - b) by ring, norm_neg]
      at this
    push_cast at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
  · have hc : ContractingWith (1 / 2 : ℝ≥0) fun z => w - (f z - z) :=
      ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b => by
        refine le_trans (le_of_eq ?_) (hlip.dist_le_mul a b)
        rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]⟩
    refine ⟨ContractingWith.fixedPoint _ hc, ?_⟩
    have e := hc.fixedPoint_isFixedPt
    simp only [Function.IsFixedPt] at e
    linear_combination -e
  · have := hlip.dist_le_mul z 0
    simp [h0] at this
    linarith

/-- The bump which is one on the unit disc and vanishes outside the disc of radius two. -/
def spreadBump : ContDiffBump (0 : ℂ) :=
  ⟨1, 2, one_pos, one_lt_two⟩

/-- **Germs of diffeomorphisms tangent to the identity spread over the plane**: for every small
`κ` there are diffeomorphisms, smooth in the parameter, which are the germs on the disc of radius
`κ` and the identity outside that of radius `2 κ`. -/
theorem exists_spread {E : ℝ × ℂ → ℂ} {O : Set (ℝ × ℂ)} {s₀ : ℝ} (hO : O ∈ 𝓝 (s₀, (0 : ℂ)))
    (hE : ContDiffOn ℝ ∞ E O) (h0 : ∀ s, (s, (0 : ℂ)) ∈ O → E (s, 0) = 0)
    (h1 : HasFDerivAt (fun z => E (s₀, z)) (ContinuousLinearMap.id ℝ ℂ) 0) :
    ∃ ε > (0 : ℝ), ∃ κ₀ > (0 : ℝ), ∀ κ ∈ Ioc 0 κ₀, ∃ N : ℝ → ℂ → ℂ,
      ContDiffOn ℝ ∞ (fun a : ℝ × ℂ => N a.1 a.2) (Ioo (s₀ - ε) (s₀ + ε) ×ˢ univ) ∧
      ∀ s ∈ Ioo (s₀ - ε) (s₀ + ε), Function.Bijective (N s) ∧
        (∀ z, 0 < (fderiv ℝ (N s) z).det) ∧ (∀ z, ‖N s z - z‖ ≤ ‖z‖ / 2) ∧
        (∀ z, 2 * κ ≤ ‖z‖ → N s z = z) ∧ ∀ z, ‖z‖ ≤ κ → N s z = E (s, z) := by
  obtain ⟨C, hC⟩ := (spreadBump.contDiff.continuous_fderiv (n := (1 : ℕ∞)) one_ne_zero)
    |>.bounded_above_of_compact_support (spreadBump.hasCompactSupport.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set η : ℝ := 1 / (2 * (2 * C + 1)) with hη
  have hη0 : 0 < η := by positivity
  -- the derivative in the plane is near the identity near the centre
  obtain ⟨O', hO'O, hO'o, hO'c⟩ := _root_.mem_nhds_iff.1 hO
  have hd : ∀ a ∈ O', HasFDerivAt E (fderiv ℝ E a) a := fun a ha =>
    ((hE.contDiffAt (mem_of_superset (hO'o.mem_nhds ha) hO'O)).differentiableAt
      (by simp)).hasFDerivAt
  let A : ℝ × ℂ → ℂ →L[ℝ] ℂ := fun a =>
    (fderiv ℝ E a).comp (ContinuousLinearMap.inr ℝ ℝ ℂ) - ContinuousLinearMap.id ℝ ℂ
  have hsl : ∀ a ∈ O', HasFDerivAt (fun z => E (a.1, z) - z) (A a) a.2 := fun a ha =>
    ((hd a ha).comp a.2 (hasFDerivAt_prodMk_right a.1 a.2)).sub (hasFDerivAt_id a.2)
  have hAc : ContinuousOn A O' :=
    (((hE.mono hO'O).continuousOn_fderiv_of_isOpen hO'o (by simp)).clm_comp
      continuousOn_const).sub continuousOn_const
  have hA0 : A (s₀, 0) = 0 := by
    refine (hsl _ hO'c).unique ?_
    simpa using h1.fun_sub (hasFDerivAt_id (0 : ℂ))
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (hO'o.mem_nhds hO'c)
    ((hAc.continuousAt (hO'o.mem_nhds hO'c)).preimage_mem_nhds
      (closedBall_mem_nhds (A (s₀, 0)) hη0)))
  have hmem : ∀ s ∈ Ioo (s₀ - ρ) (s₀ + ρ), ∀ z : ℂ, ‖z‖ < ρ →
      (s, z) ∈ O' ∧ ‖A (s, z)‖ ≤ η := by
    intro s hs z hz
    have h := hball (show (s, z) ∈ ball (s₀, (0 : ℂ)) ρ by
      rw [← ball_prod_same]
      exact ⟨by rw [Real.ball_eq_Ioo]; exact hs, by simpa using hz⟩)
    simpa [hA0] using h
  refine ⟨ρ, hρ, ρ / 4, by positivity, fun κ hκ => ?_⟩
  obtain ⟨hκ0, hκ1⟩ := hκ
  let N : ℝ → ℂ → ℂ := fun s z => z + spreadBump (κ⁻¹ • z) • (E (s, z) - z)
  have hout : ∀ s z, 2 * κ ≤ ‖z‖ → N s z = z := fun s z hz => by
    have : spreadBump (κ⁻¹ • z) = 0 := spreadBump.zero_of_le_dist (by
      rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hκ0.le]
      calc (2 : ℝ) = κ⁻¹ * (2 * κ) := by field_simp
        _ ≤ κ⁻¹ * ‖z‖ := by gcongr)
    simp only [N, this, zero_smul, add_zero]
  have hbump : ContDiff ℝ ∞ fun z : ℂ => spreadBump (κ⁻¹ • z) :=
    spreadBump.contDiff.comp (contDiff_id.const_smul κ⁻¹)
  have hN : ContDiffOn ℝ ∞ (fun a : ℝ × ℂ => N a.1 a.2) (Ioo (s₀ - ρ) (s₀ + ρ) ×ˢ univ) := by
    rintro ⟨s, z⟩ ⟨hs, -⟩
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hz : ‖z‖ < ρ
    · refine contDiffAt_snd.add ((hbump.contDiffAt.comp (s, z) contDiffAt_snd).smul
        (ContDiffAt.sub ?_ contDiffAt_snd))
      exact hE.contDiffAt (mem_of_superset (hO'o.mem_nhds (hmem s hs z hz).1) hO'O)
    · refine contDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.norm.continuousAt.eventually_const_lt
        (show 2 * κ < ‖(s, z).2‖ by simp only; linarith [not_lt.1 hz])] with a ha
      exact hout _ _ ha.le
  refine ⟨N, hN, fun s hs => ?_⟩
  have hNs : ∀ z, ∃ D, HasFDerivAt (N s) D z ∧ ‖D - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2 := by
    intro z
    by_cases hz : ‖z‖ ≤ 2 * κ
    · have hzρ : ‖z‖ < ρ := by linarith
      have hb := (hbump.differentiable (by simp) z).hasFDerivAt
      have hN' : HasFDerivAt (N s) _ z :=
        (hasFDerivAt_id z).fun_add (hb.smul (hsl _ (hmem s hs z hzρ).1))
      refine ⟨_, hN', ?_⟩
      rw [add_sub_cancel_left]
      have hE' : ‖E (s, z) - z‖ ≤ η * ‖z‖ := by
        have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (f := fun w => E (s, w) - w) (f' := fun w => A (s, w)) (s := ball (0 : ℂ) ρ) (C := η)
          (fun w hw => (hsl _ (hmem s hs w (mem_ball_zero_iff.1 hw)).1).hasFDerivWithinAt)
          (fun w hw => (hmem s hs w (mem_ball_zero_iff.1 hw)).2) (convex_ball _ _)
          (mem_ball_self hρ) (mem_ball_zero_iff.2 hzρ)
        simpa [h0 s (hO'O (hmem s hs 0 (by simpa using hρ)).1)] using h
      have hb' : ‖fderiv ℝ (fun z : ℂ => spreadBump (κ⁻¹ • z)) z‖ ≤ C * κ⁻¹ := by
        have h := fderiv_comp_smul (𝕜 := ℝ) (f := (spreadBump : ℂ → ℝ)) (x := z) κ⁻¹
        rw [h, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm C]
        gcongr
        exact hC _
      have hκz : C * κ⁻¹ * (η * ‖z‖) ≤ C * η * 2 := by
        calc C * κ⁻¹ * (η * ‖z‖) ≤ C * κ⁻¹ * (η * (2 * κ)) := by gcongr
          _ = C * η * 2 := by field_simp
      calc _ ≤ ‖spreadBump (κ⁻¹ • z) • A (s, z)‖ +
            ‖(fderiv ℝ (fun z : ℂ => spreadBump (κ⁻¹ • z)) z).smulRight (E (s, z) - z)‖ :=
              norm_add_le _ _
        _ ≤ η + C * κ⁻¹ * (η * ‖z‖) := by
          gcongr
          · rw [norm_smul, Real.norm_of_nonneg spreadBump.nonneg]
            exact (mul_le_of_le_one_left (norm_nonneg _) spreadBump.le_one).trans
              (hmem s hs z hzρ).2
          · rw [ContinuousLinearMap.norm_smulRight_apply]
            exact mul_le_mul hb' hE' (norm_nonneg _) (by positivity)
        _ ≤ η + C * η * 2 := by gcongr
        _ = 1 / 2 := by rw [hη]; field_simp; ring
    · refine ⟨_, (hasFDerivAt_id z).congr_of_eventuallyEq ?_, by simp⟩
      filter_upwards [continuous_norm.continuousAt.eventually_const_lt (not_le.1 hz)] with w hw
      exact hout s w hw.le
  have hdiff : Differentiable ℝ (N s) := fun z => (hNs z).choose_spec.1.differentiableAt
  have hbound : ∀ z, ‖fderiv ℝ (N s) z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2 := fun z => by
    obtain ⟨D, hD, hD'⟩ := hNs z
    rwa [hD.fderiv]
  have hN0 : N s 0 = 0 := by
    simp [N, h0 s (hO'O (hmem s hs 0 (by simpa using hρ)).1)]
  obtain ⟨hbij, hmove⟩ := bijective_of_norm_fderiv_sub_le hdiff hN0 hbound
  refine ⟨hbij, fun z => det_pos_of_norm_sub_lt_one ((hbound z).trans_lt (by norm_num)), hmove,
    hout s, fun z hz => ?_⟩
  have : spreadBump (κ⁻¹ • z) = 1 := spreadBump.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hκ0.le]
    calc κ⁻¹ * ‖z‖ ≤ κ⁻¹ * κ := by gcongr
      _ = spreadBump.rIn := inv_mul_cancel₀ hκ0.ne')
  simp only [N, this, one_smul, add_sub_cancel]

end FarTopology.ConformalBlocks

end
