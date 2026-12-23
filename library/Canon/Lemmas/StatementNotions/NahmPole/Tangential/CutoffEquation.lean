/-
The local weighted inequality of a perturbed system with a simple pole.
-/
import Canon.Lemmas.Analysis.NahmPole.CutoffEstimate
import Canon.Lemmas.Analysis.DiracSystem.OpenSet

/-!
# The local inequality at a pole

A cut-off carries the collar inequality to solutions of `P u + R u = g` on an open set, with a
remainder `R = O(t ^ (ε - 1))`: on compact subsets the weighted norm of `u` is bounded by that of
`g` and a norm of `u` with two powers of `t` more, and the first derivatives are weighted
square integrable.

## Main results

* `NahmPole.PoleData.exists_cutoff_equation_estimate`: the inequality.
-/

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace NahmPole

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A bound `C t ^ (ε - 1)` is below `η t⁻¹` close to `t = 0`. -/
theorem exists_rpow_sub_one_le {ε : ℝ} (hε : 0 < ε) (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0 : ℝ), ∀ s, 0 < s → s ≤ δ → C * s ^ (ε - 1) ≤ η * s⁻¹ := by
  have hC : 0 < |C| + 1 := by positivity
  refine ⟨(η / (|C| + 1)) ^ ε⁻¹, by positivity, fun s hs hsδ => ?_⟩
  have h : s ^ ε ≤ η / (|C| + 1) :=
    (Real.rpow_le_rpow hs.le hsδ hε.le).trans_eq (Real.rpow_inv_rpow (by positivity) hε.ne')
  rw [le_div_iff₀ hC] at h
  rw [Real.rpow_sub_one hs.ne', div_eq_mul_inv, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  nlinarith [le_abs_self C, Real.rpow_nonneg hs.le ε]

namespace PoleData

variable {t : E →L[ℝ] ℝ} {e : E} {v : ι → E} {A : F →L[ℝ] F} {a : ι → E → F →L[ℝ] F}
  {G : ι → ι → E → ℝ} {m : ℝ}

/-- **The local inequality at a pole.**  For a compact `K` in the open set `W` there are a larger
compact set in `W` and a constant, such that every solution `u` of `P u + R u = g` of finite
weighted norm there has weighted square integrable first derivatives on `K`, and its weighted norm
on `K` is bounded by that of `g` and a norm of `u` with two powers of `t` more. -/
theorem exists_cutoff_equation_estimate (h : PoleData t e v A a G m) {W : Set E} (hW : IsOpen W)
    {c : ℝ} (hc : 0 < c)
    (hpos : ∀ x ∈ W, ∀ p : ι → F, c * ∑ i, ‖p i‖ ^ 2 ≤ ∑ i, ∑ j, G i j x * ⟪p i, p j⟫)
    {lam : ℝ} (hlam : |lam| < m) {R : E → F →L[ℝ] F} {ε C₀ : ℝ} (hε : 0 < ε)
    (hRb : ∀ x ∈ W, 0 < t x → ‖R x‖ ≤ C₀ * t x ^ (ε - 1)) {K : Set E} (hK : IsCompact K)
    (hKW : K ⊆ W) :
    ∃ K' : Set E, IsCompact K' ∧ K' ⊆ W ∧ K ⊆ K' ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ u g : E → F,
      (∀ x ∈ K', 0 < t x → ContDiffAt ℝ 2 u x) → (∀ x ∈ K', 0 < t x → ContinuousAt g x) →
      (∀ x ∈ K', 0 < t x → poleSystem t e v A a u x + R x (u x) = g x) →
      IntegrableOn (fun x => t x ^ (-2 * lam - 1) * ‖u x‖ ^ 2) (K' ∩ {x | 0 < t x}) μ →
      IntegrableOn (fun x => t x ^ (-2 * lam + 1) * ‖g x‖ ^ 2) (K' ∩ {x | 0 < t x}) μ →
        IntegrableOn (fun x => t x ^ (-2 * lam + 1) * (‖fderiv ℝ u x e‖ ^ 2 +
            ∑ i, ‖fderiv ℝ u x (v i)‖ ^ 2)) (K ∩ {x | 0 < t x}) μ ∧
          ∫ x in K ∩ {x | 0 < t x}, t x ^ (-2 * lam - 1) * ‖u x‖ ^ 2 ∂μ ≤
            C * ((∫ x in K' ∩ {x | 0 < t x}, t x ^ (-2 * lam + 1) * ‖g x‖ ^ 2 ∂μ) +
              ∫ x in K' ∩ {x | 0 < t x}, t x ^ (-2 * lam + 1) * ‖u x‖ ^ 2 ∂μ) := by
  obtain ⟨χ₀, hχ₀, hχ₀c, hχ₀W, hχ₀r, N₀, hN₀, hKN₀, hχ₀1⟩ := DiracSystem.exists_cutoff hK hW hKW
  set K' := tsupport χ₀
  have hK' : IsCompact K' := hχ₀c
  have hKK' : K ⊆ K' := fun x hx => subset_tsupport _ (by simp [hχ₀1 x (hKN₀ hx)])
  obtain ⟨δ, hδ, η, hη, C, hC, hest⟩ := h.exists_collar_estimate_of_integrableOn (μ := μ) hK' hc
    (fun x hx => hpos x (hχ₀W hx)) hlam
  obtain ⟨δ₀, hδ₀, hsmall⟩ := exists_rpow_sub_one_le hε C₀ hη
  set δ₁ := min δ δ₀
  have hδ₁ : 0 < δ₁ := lt_min hδ hδ₀
  set ρ : E → ℝ := fun x => 1 - Real.smoothTransition (2 * t x / δ₁ - 1) with hρ
  set χ : E → ℝ := fun x => χ₀ x * ρ x with hχ
  have hρc : ContDiff ℝ ∞ ρ := contDiff_const.sub
    (Real.smoothTransition.contDiff.comp (((contDiff_const.mul t.contDiff).div_const _).sub
      contDiff_const))
  have hχc : ContDiff ℝ ∞ χ := hχ₀.mul hρc
  have hρ0 : ∀ x, δ₁ ≤ t x → ρ x = 0 := fun x hx => by
    simp only [hρ, sub_eq_zero]
    refine (Real.smoothTransition.one_of_one_le ?_).symm
    rw [le_sub_iff_add_le, le_div_iff₀ hδ₁]; linarith
  have hρ1 : ∀ x, t x ≤ δ₁ / 2 → ρ x = 1 := fun x hx => by
    simp only [hρ, sub_eq_self]
    refine Real.smoothTransition.zero_of_nonpos ?_
    rw [sub_nonpos, div_le_iff₀ hδ₁]; linarith
  have hχsub : tsupport χ ⊆ K' := closure_mono fun x hx => left_ne_zero_of_mul hx
  have hχδ : ∀ x ∈ tsupport χ, t x ≤ δ₁ := fun x hx =>
    closure_minimal (fun y hy => le_of_lt <| not_le.1 fun h0 => Function.mem_support.1 hy
      (by simp [hχ, hρ0 y h0]))
      (isClosed_le t.continuous continuous_const) hx
  have hχr : ∀ x, |χ x| ≤ 1 := fun x => by
    have h1 := Real.smoothTransition.nonneg (2 * t x / δ₁ - 1)
    have h2 := Real.smoothTransition.le_one (2 * t x / δ₁ - 1)
    simp only [hχ, hρ, abs_mul]
    refine mul_le_one₀ (abs_le.2 ⟨?_, (hχ₀r x).2⟩) (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;>
      linarith [(hχ₀r x).1]
  set M₁ : E → ℝ := fun x => |fderiv ℝ χ x e| + ∑ i, |fderiv ℝ χ x (v i)| * ‖a i x‖
  have hM₁c : Continuous M₁ := by
    have hd : ∀ w, Continuous fun x => fderiv ℝ χ x w := fun w =>
      (hχc.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (hd e).abs.add (continuous_finsetSum _ fun i _ =>
      (hd (v i)).abs.mul (h.contDiff_symbol i).continuous.norm)
  obtain ⟨M, hM⟩ := hK'.exists_bound_of_continuousOn hM₁c.continuousOn
  refine ⟨K', hK', hχ₀W, hKK', 2 * C + (2 * C * M ^ 2 + (2 / δ₁) ^ 2), by positivity,
    fun u g hu hg heq iN iQ => ?_⟩
  set S := {x : E | 0 < t x}
  have hSo : IsOpen S := isOpen_lt continuous_const t.continuous
  have hK'S : MeasurableSet (K' ∩ S) := hK'.measurableSet.inter hSo.measurableSet
  have hKS : MeasurableSet (K ∩ S) := hK.measurableSet.inter hSo.measurableSet
  have cw : ∀ r : ℝ, ∀ x ∈ S, ContinuousAt (fun y => t y ^ r) x := fun r x hx =>
    (hasFDerivAt_weight t r hx).continuousAt
  have cu : ∀ x ∈ K' ∩ S, ContinuousAt u x := fun x hx => (hu x hx.1 hx.2).continuousAt
  set P : E → ℝ := fun x => t x ^ (-2 * lam + 1) * ‖u x‖ ^ 2
  have hP0 : ∀ x ∈ S, 0 ≤ P x := fun x hx =>
    mul_nonneg (Real.rpow_pos_of_pos hx _).le (sq_nonneg _)
  obtain ⟨B, hB⟩ := hK'.exists_bound_of_continuousOn t.continuous.continuousOn
  have e1 : ∀ x ∈ S, t x ^ (-2 * lam + 1) = t x ^ (-2 * lam - 1) * t x ^ 2 := fun x hx => by
    rw [← Real.rpow_natCast (t x) 2, ← Real.rpow_add hx]
    norm_num
    ring_nf
  have iP : IntegrableOn P (K' ∩ S) μ := by
    refine (Integrable.mono' (iN.const_mul (B ^ 2)) ?_ ?_)
    · exact (continuousOn_of_forall_continuousAt fun x hx =>
        (cw _ x hx.2).mul ((cu x hx).norm.pow 2)).aestronglyMeasurable hK'S
    · filter_upwards [ae_restrict_mem hK'S] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (hP0 x hx.2)]
      simp only [P, e1 x hx.2]
      have h2 : t x ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB x hx.1) 2
      have : 0 ≤ t x ^ (-2 * lam - 1) * ‖u x‖ ^ 2 :=
        mul_nonneg (Real.rpow_pos_of_pos hx.2 _).le (sq_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_left h2 this]
  set w : E → F := fun x => χ x • u x with hw
  set f₁ : E → F := fun x => χ x • g x +
    (fderiv ℝ χ x e • u x + ∑ i, fderiv ℝ χ x (v i) • a i x (u x)) with hf₁
  set f : E → F := S.indicator f₁ with hf
  have hdχ0 : ∀ x ∉ tsupport χ, ∀ z, fderiv ℝ χ x z = 0 := fun x hx z => by
    simp [fderiv_of_notMem_tsupport ℝ hx]
  have hf0χ : ∀ x ∉ tsupport χ, f₁ x = 0 := fun x hx => by
    simp [hf₁, image_eq_zero_of_notMem_tsupport hx, hdχ0 x hx]
  have hwχ : tsupport w ⊆ tsupport χ := tsupport_smul_subset_left χ u
  have hw2 : ∀ x, 0 < t x → ContDiffAt ℝ 2 w x := fun x hx => by
    by_cases hxK : x ∈ tsupport χ
    · exact (hχc.of_le (by exact WithTop.coe_le_coe.2 le_top)).contDiffAt.smul
        (hu x (hχsub hxK) hx)
    · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hxK] with y hy
      simp [hw, image_eq_zero_of_notMem_tsupport hy]
  have hfc : ∀ x, 0 < t x → ContinuousAt f x := fun x hx => by
    refine ContinuousAt.congr ?_ ((eqOn_indicator (f := f₁)).eventuallyEq_of_mem
      (hSo.mem_nhds hx)).symm
    by_cases hxK : x ∈ tsupport χ
    · have hd : ∀ z, ContinuousAt (fun y => fderiv ℝ χ y z) x := fun z =>
        ((hχc.continuous_fderiv (by simp)).clm_apply continuous_const).continuousAt
      have hxu := cu x ⟨hχsub hxK, hx⟩
      exact (hχc.continuous.continuousAt.smul (hg x (hχsub hxK) hx)).add
        (((hd e).smul hxu).add (tendsto_finsetSum _ fun i _ =>
          (hd (v i)).smul ((h.contDiff_symbol i).continuous.continuousAt.clm_apply hxu)))
    · refine (continuousAt_const (y := (0 : F))).congr ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hxK] with y hy
      exact (hf0χ y hy).symm
  -- Off the support of `w` both `w` and its equation vanish.
  have hfw : ∀ x, 0 < t x → f x = poleSystem t e v A a w x + R x (w x) := fun x hx => by
    by_cases hxK : x ∈ tsupport χ
    · have hd := fun z => congrArg (fun T => T z) (fderiv_fun_smul
        (hχc.differentiable (by simp) x) ((hu x (hχsub hxK) hx).differentiableAt two_ne_zero))
      have hsys : poleSystem t e v A a w x = χ x • poleSystem t e v A a u x +
          (fderiv ℝ χ x e • u x + ∑ i, fderiv ℝ χ x (v i) • a i x (u x)) := by
        simp only [poleSystem, hw]
        rw [show fderiv ℝ (fun y => χ y • u y) x e = _ from hd e]
        simp only [show ∀ i, fderiv ℝ (fun y => χ y • u y) x (v i) = _ from fun i => hd (v i)]
        simp [smul_add, Finset.smul_sum, smul_comm (t x)⁻¹, Finset.sum_add_distrib]
        abel
      rw [hf, indicator_of_mem (show x ∈ S from hx), hsys]
      simp only [hf₁, ← heq x (hχsub hxK) hx, hw, map_smul, smul_add]
      abel
    · rw [hf, indicator_of_mem (show x ∈ S from hx), hf0χ x hxK,
        poleSystem_eq_zero fun h' => hxK (hwχ h'),
        image_eq_zero_of_notMem_tsupport fun h' => hxK (hwχ h'), map_zero, add_zero]
  have hf0w : ∀ x ∉ tsupport w, f x = 0 := fun x hx => by
    by_cases hxS : x ∈ S
    · rw [hfw x hxS, poleSystem_eq_zero hx, image_eq_zero_of_notMem_tsupport hx, map_zero,
        add_zero]
    · exact indicator_of_notMem hxS _
  have hfsmall : ∀ x, 0 < t x →
      ‖f x - poleSystem t e v A a w x‖ ≤ η * (t x)⁻¹ * ‖w x‖ := fun x hx => by
    rw [hfw x hx, add_sub_cancel_left]
    by_cases hxK : x ∈ tsupport χ
    · refine (R x).le_of_opNorm_le ((hRb x (hχ₀W (hχsub hxK)) hx).trans ?_) _
      exact hsmall _ hx ((hχδ x hxK).trans (min_le_right _ _))
    · simp [hw, image_eq_zero_of_notMem_tsupport hxK]
  -- The weighted squares of `w` and `f` are controlled on the support of the cut-off.
  set Q : E → ℝ := fun x => t x ^ (-2 * lam + 1) * ‖g x‖ ^ 2
  set N : E → ℝ := fun x => t x ^ (-2 * lam - 1) * ‖u x‖ ^ 2
  set Nw : E → ℝ := fun x => t x ^ (-2 * lam - 1) * ‖w x‖ ^ 2
  set Qf : E → ℝ := fun x => t x ^ (-2 * lam + 1) * ‖f x‖ ^ 2
  have hN0 : ∀ x ∈ S, 0 ≤ N x := fun x hx =>
    mul_nonneg (Real.rpow_pos_of_pos hx _).le (sq_nonneg _)
  have hsub : ∀ x ∈ S \ (K' ∩ S), x ∉ tsupport χ := fun x hx hxK => hx.2 ⟨hχsub hxK, hx.1⟩
  have hNw0 : ∀ x ∈ S \ (K' ∩ S), Nw x = 0 := fun x hx => by
    simp [Nw, hw, image_eq_zero_of_notMem_tsupport (hsub x hx)]
  have hQf0 : ∀ x ∈ S \ (K' ∩ S), Qf x = 0 := fun x hx => by
    simp [Qf, hf, indicator_of_mem hx.1, hf0χ x (hsub x hx)]
  have iNw' : IntegrableOn Nw (K' ∩ S) μ := by
    refine Integrable.mono' iN ((continuousOn_of_forall_continuousAt fun x hx =>
      (cw _ x hx.2).mul ((hw2 x hx.2).continuousAt.norm.pow 2)).aestronglyMeasurable hK'S) ?_
    filter_upwards [ae_restrict_mem hK'S] with x hx
    have hwt := (Real.rpow_pos_of_pos (show 0 < t x from hx.2) (-2 * lam - 1)).le
    simp only [Nw, N, hw, norm_smul, Real.norm_eq_abs, abs_of_nonneg hwt, abs_mul, abs_pow,
      abs_abs, abs_norm]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) hwt
    exact mul_le_of_le_one_left (norm_nonneg _) (hχr x)
  have hQfb : ∀ x ∈ K' ∩ S, Qf x ≤ 2 * Q x + 2 * M ^ 2 * P x := fun x hx => by
    have hb : ‖f x‖ ≤ ‖g x‖ + M * ‖u x‖ := by
      rw [hf, indicator_of_mem hx.2]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχr x)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hM x hx.1))
        (norm_nonneg _))
      refine (norm_add_le _ _).trans ?_
      simp only [M₁, add_mul, Finset.sum_mul, norm_smul, Real.norm_eq_abs]
      refine add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
      rw [norm_smul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((a i x).le_opNorm _) (abs_nonneg _)
    simp only [Qf, Q, P]
    calc t x ^ (-2 * lam + 1) * ‖f x‖ ^ 2
        ≤ t x ^ (-2 * lam + 1) * (2 * ‖g x‖ ^ 2 + 2 * (M * ‖u x‖) ^ 2) :=
          mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hb 2).trans (add_sq_le.trans
            (le_of_eq (by ring)))) (Real.rpow_pos_of_pos hx.2 _).le
      _ = _ := by ring
  have iQf' : IntegrableOn Qf (K' ∩ S) μ := by
    refine Integrable.mono' ((iQ.const_mul 2).add (iP.const_mul (2 * M ^ 2)))
      ((continuousOn_of_forall_continuousAt fun x hx =>
        (cw _ x hx.2).mul ((hfc x hx.2).norm.pow 2)).aestronglyMeasurable hK'S) ?_
    filter_upwards [ae_restrict_mem hK'S] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos hx.2 _).le (sq_nonneg _))]
    exact hQfb x hx
  have iNw : IntegrableOn Nw S μ := iNw'.of_forall_sdiff_eq_zero hSo.measurableSet hNw0
  have iQf : IntegrableOn Qf S μ := iQf'.of_forall_sdiff_eq_zero hSo.measurableSet hQf0
  obtain ⟨iDw, hbound⟩ := hest w f hw2 (hwχ.trans hχsub)
    (fun x hx => (hχδ x (hwχ hx)).trans (min_le_left _ _)) hfc hf0w hfsmall iNw iQf
  set Dw : E → ℝ := fun x => t x ^ (-2 * lam + 1) * (‖fderiv ℝ w x e‖ ^ 2 +
    ∑ i, ‖fderiv ℝ w x (v i)‖ ^ 2)
  set D : E → ℝ := fun x => t x ^ (-2 * lam + 1) * (‖fderiv ℝ u x e‖ ^ 2 +
    ∑ i, ‖fderiv ℝ u x (v i)‖ ^ 2)
  have hnear : ∀ x ∈ K, t x < δ₁ / 2 → w =ᶠ[𝓝 x] u := fun x hx hxt => by
    filter_upwards [hN₀.mem_nhds (hKN₀ hx), (isOpen_lt t.continuous continuous_const).mem_nhds hxt]
      with y hy hyt
    simp [hw, hχ, hχ₀1 y hy, hρ1 y (le_of_lt hyt)]
  constructor
  · have hcover : K ∩ S ⊆ (K ∩ S ∩ {x | t x < δ₁ / 2}) ∪ (K ∩ {x | δ₁ / 2 ≤ t x}) := fun x hx =>
      (lt_or_ge (t x) (δ₁ / 2)).imp (fun h' => ⟨hx, h'⟩) fun h' => ⟨hx.1, h'⟩
    refine IntegrableOn.mono_set (IntegrableOn.union ?_ ?_) hcover
    · refine ((iDw.mono_set inter_subset_right).mono_set inter_subset_left).congr_fun
        (fun x hx => ?_)
        (hKS.inter (isOpen_lt t.continuous continuous_const).measurableSet)
      simp only [Dw, D, (hnear x hx.1.1 hx.2).fderiv_eq]
    · refine ContinuousOn.integrableOn_compact
        (hK.inter_right (isClosed_le continuous_const t.continuous))
        (continuousOn_of_forall_continuousAt fun x hx => ?_)
      have hxS : 0 < t x := (half_pos hδ₁).trans_le hx.2
      have hd : ∀ z, ContinuousAt (fun y => ‖fderiv ℝ u y z‖ ^ 2) x := fun z =>
        ((((hu x (hKK' hx.1) hxS).fderiv_right (m := 1) le_rfl).continuousAt).clm_apply
          continuousAt_const).norm.pow 2
      exact (cw _ x hxS).mul ((hd e).add (tendsto_finsetSum _ fun i _ => hd (v i)))
  have hDw : 0 ≤ ∫ x in S, Dw x ∂μ := setIntegral_nonneg hSo.measurableSet fun x hx =>
    mul_nonneg (Real.rpow_pos_of_pos hx _).le (by positivity)
  have hQfi : ∫ x in S, Qf x ∂μ ≤
      2 * (∫ x in K' ∩ S, Q x ∂μ) + 2 * M ^ 2 * ∫ x in K' ∩ S, P x ∂μ := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hSo.measurableSet inter_subset_right hQf0,
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add (iQ.const_mul 2) (iP.const_mul (2 * M ^ 2))]
    exact setIntegral_mono_on iQf' ((iQ.const_mul 2).add (iP.const_mul _)) hK'S hQfb
  have hKK'S : K ∩ S ⊆ K' ∩ S := inter_subset_inter_left S hKK'
  have hpt : ∀ x ∈ K ∩ S, N x ≤ Nw x + (2 / δ₁) ^ 2 * P x := fun x hx => by
    have hwt : 0 ≤ t x ^ (-2 * lam - 1) := (Real.rpow_pos_of_pos hx.2 _).le
    have h0 : 0 ≤ Nw x := mul_nonneg hwt (sq_nonneg _)
    have hP := hP0 x hx.2
    rcases lt_or_ge (t x) (δ₁ / 2) with hlt | hge
    · have : Nw x = N x := by simp only [Nw, N, (hnear x hx.1 hlt).eq_of_nhds]
      rw [this]
      exact le_add_of_nonneg_right (by positivity)
    · have h1 : 1 ≤ (2 / δ₁) ^ 2 * t x ^ 2 := by
        rw [← mul_pow]
        refine one_le_pow₀ ?_
        rw [div_mul_eq_mul_div, one_le_div hδ₁]; linarith
      refine le_add_of_nonneg_of_le h0 ?_
      simp only [N, P, e1 x hx.2]
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hwt (sq_nonneg ‖u x‖))]
  have hK2 : ∫ x in K ∩ S, P x ∂μ ≤ ∫ x in K' ∩ S, P x ∂μ :=
    setIntegral_mono_set iP ((ae_restrict_mem hK'S).mono fun x hx => hP0 x hx.2)
      hKK'S.eventuallyLE
  have hQ : 0 ≤ ∫ x in K' ∩ S, Q x ∂μ := setIntegral_nonneg hK'S fun x hx =>
    mul_nonneg (Real.rpow_pos_of_pos hx.2 _).le (sq_nonneg _)
  have hP : 0 ≤ ∫ x in K' ∩ S, P x ∂μ := setIntegral_nonneg hK'S fun x hx => hP0 x hx.2
  calc ∫ x in K ∩ S, N x ∂μ ≤ ∫ x in K ∩ S, Nw x + (2 / δ₁) ^ 2 * P x ∂μ :=
        setIntegral_mono_on (iN.mono_set hKK'S)
          ((iNw.mono_set inter_subset_right).add ((iP.mono_set hKK'S).const_mul _)) hKS hpt
    _ = (∫ x in K ∩ S, Nw x ∂μ) + (2 / δ₁) ^ 2 * ∫ x in K ∩ S, P x ∂μ := by
        rw [integral_add (iNw.mono_set inter_subset_right) ((iP.mono_set hKK'S).const_mul _),
          integral_const_mul]
    _ ≤ C * (∫ x in S, Qf x ∂μ) + (2 / δ₁) ^ 2 * ∫ x in K' ∩ S, P x ∂μ := by
        refine add_le_add ((setIntegral_mono_set iNw ((ae_restrict_mem hSo.measurableSet).mono
          fun x hx => mul_nonneg (Real.rpow_pos_of_pos hx _).le (sq_nonneg _))
          (inter_subset_right.eventuallyLE)).trans ?_) (mul_le_mul_of_nonneg_left hK2 (sq_nonneg _))
        linarith
    _ ≤ _ := by
        nlinarith [mul_le_mul_of_nonneg_left hQfi hC, mul_nonneg hC hP, mul_nonneg hC hQ,
          mul_nonneg (mul_nonneg hC (sq_nonneg M)) hQ, mul_nonneg (sq_nonneg (2 / δ₁)) hQ]

end PoleData

end NahmPole
