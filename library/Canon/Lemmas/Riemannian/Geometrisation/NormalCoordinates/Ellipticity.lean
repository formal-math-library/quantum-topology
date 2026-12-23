/-
A metric in normal coordinates with bounded curvature is close to the flat one.
-/
import Canon.Lemmas.Riemannian.Geometrisation.NormalCoordinates.Radial
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Ellipticity of normal coordinates

If `|Rm|² ≤ C` on a domain of normal coordinates of radius `r` and `C r⁴` is at most a constant
depending only on the dimension, then `‖g - g₀‖ ≤ 1/4` there, so `|v|² / 2 ≤ g (v, v) ≤ 2 |v|²`,
and `‖V (t y)‖ ≤ t²`.  The proof is a continuity argument along each ray on the two radial
equations; neither Jacobi fields nor the Gauss lemma are needed.

* `Riemannian.Coord.IsNormalMetricOn.hasDerivAt_ray`, `hasDerivAt_ray_radialOp`: the two equations
  on a ray.
* `Riemannian.Coord.exists_norm_sub_le`: the comparison with the flat metric.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- The inner product as a bilinear form has norm at most one. -/
theorem IsNormalMetricOn.norm_at_zero_le (h : IsNormalMetricOn g U) : ‖g 0‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun v w => by
    rw [h.at_zero, one_mul]
    exact abs_real_inner_le_norm v w

/-- A form within `1/2` of the inner product is between `|v|² / 2` and `2 |v|²`. -/
theorem IsNormalMetricOn.le_apply_of_norm_sub_le (h : IsNormalMetricOn g U)
    (hy : ‖g y - g 0‖ ≤ 1 / 2) (v : Space n) :
    1 / 2 * ‖v‖ ^ 2 ≤ g y v v ∧ g y v v ≤ 2 * ‖v‖ ^ 2 := by
  have h1 := (g y - g 0).le_opNorm₂ v v
  rw [Real.norm_eq_abs, sub_apply, sub_apply, h.at_zero, real_inner_self_eq_norm_sq] at h1
  have h2 : ‖g y - g 0‖ * ‖v‖ * ‖v‖ ≤ 1 / 2 * ‖v‖ ^ 2 := by
    rw [sq, ← mul_assoc]
    gcongr
  rw [abs_le] at h1
  constructor <;> nlinarith [sq_nonneg ‖v‖]

namespace IsNormalMetricOn

variable (h : IsNormalMetricOn g U)
include h

/-- The derivative of the metric along a ray. -/
theorem hasDerivAt_ray (x : Space n) {t : ℝ} (ht : t • x ∈ U) :
    HasDerivAt (fun s : ℝ => g (s • x)) (fderiv ℝ g (t • x) x) t := by
  simpa [Function.comp_def] using ((h.contDiffAt ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).smul_const x)

/-- The first radial equation on a ray. -/
theorem smul_fderiv_ray (x : Space n) {t : ℝ} (ht : t • x ∈ U) :
    t • fderiv ℝ g (t • x) x = symComp n (g (t • x)) (radialOp g (t • x)) := by
  rw [← h.fderiv_radial ht, map_smul]

/-- The Riccati equation on a ray. -/
theorem hasDerivAt_ray_radialOp (x : Space n) {t : ℝ} (ht : t • x ∈ U) :
    HasDerivAt (fun s : ℝ => s • radialOp g (s • x))
      (-((radialOp g (t • x)).comp (radialOp g (t • x))) - radialCurvature g (t • x)) t := by
  have hd : HasDerivAt (fun s : ℝ => radialOp g (s • x)) (fderiv ℝ (radialOp g) (t • x) x) t := by
    simpa [Function.comp_def] using ((h.contDiffOn_radialOp.contDiffAt (h.isOpen.mem_nhds ht)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const x)
  refine ((hasDerivAt_id t).fun_smul hd).congr_deriv ?_
  ext1 v
  have e := h.fderiv_radialOp ht v
  rw [map_smul, smul_apply] at e
  simp only [id_eq, one_smul, add_apply, smul_apply, sub_apply, neg_apply,
    ContinuousLinearMap.comp_apply, radialCurvature_apply h.toIsMetricOn ht]
  linear_combination (norm := module) e

end IsNormalMetricOn

/-- **Ellipticity of normal coordinates.** -/
theorem exists_norm_sub_le (n : ℕ) : ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (U : Set (Space n)) (r C : ℝ),
      IsNormalMetricOn g U → U ⊆ Metric.closedBall 0 r → (∀ y ∈ U, derivSq g 0 y ≤ C) →
      C * r ^ 4 ≤ c₀ →
      ∀ y ∈ U, ‖g y - g 0‖ ≤ 1 / 4 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ‖radialOp g (t • y)‖ ≤ t ^ 2 := by
  set P := ‖raiseMap n‖ * (2 * n) *
    (‖dirCLM (n := n) (Fin n → Fin n → ℝ)‖ *
      (‖dirCLM (n := n) (Fin n → Fin n → Fin n → ℝ)‖ * (‖radialSlots n‖ * 2 ^ 4))) with hP
  refine ⟨(1 / (32 * (P + 1))) ^ 2, by positivity, fun g U r C h hUr hC hc y hy => ?_⟩
  have hr : ‖y‖ ≤ r := by simpa using hUr hy
  have hr0 : 0 ≤ r := (norm_nonneg y).trans hr
  have hC0 : 0 ≤ C := (compSq_nonneg h.toIsMetricOn hy _).trans (hC y hy)
  have hPC : P * √C * r ^ 2 ≤ 1 / 32 := by
    have h1 : √C * r ^ 2 ≤ 1 / (32 * (P + 1)) := by
      rw [show r ^ 2 = √(r ^ 4) by
        rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg r)], ← Real.sqrt_mul hC0]
      exact (Real.sqrt_le_sqrt hc).trans_eq (Real.sqrt_sq (by positivity))
    calc P * √C * r ^ 2 ≤ (P + 1) * (√C * r ^ 2) := by
          have : 0 ≤ √C * r ^ 2 := by positivity
          rw [mul_assoc, add_mul]; linarith
      _ ≤ (P + 1) * (1 / (32 * (P + 1))) := by gcongr
      _ = 1 / 32 := by
          field_simp
          exact div_self (by positivity)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, t • y ∈ U := fun t ht => h.smul_mem hy ht
  have hQ : ∀ t ∈ Icc (0 : ℝ) 1, ‖g (t • y) - g 0‖ ≤ 1 / 2 →
      ‖radialCurvature g (t • y)‖ ≤ 1 / 32 * t ^ 2 := by
    intro t ht hd
    have hb := h.le_apply_of_norm_sub_le hd
    have hA := (norm_rmJet_le h.toIsMetricOn (hmem t ht) (fun v => (hb v).2) 0).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hC _ (hmem t ht))) (by positivity))
    have hG := norm_ginvVal_le h.toIsMetricOn (hmem t ht) fun v => (hb v).1
    have hty : ‖t • y‖ ≤ t * r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_left hr ht.1
    have htr : 0 ≤ t * r := mul_nonneg ht.1 hr0
    refine le_trans ((raiseMap n).le_opNorm₂ _ _) (le_trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hG (norm_nonneg _))
      (((dirCLM _).le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left
        (((dirCLM _).le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left
          (((radialSlots n).le_opNorm _).trans (mul_le_mul_of_nonneg_left hA (norm_nonneg _)))
          (norm_nonneg _)) hty (norm_nonneg _) (by positivity))) (norm_nonneg _))
        hty (norm_nonneg _) (by positivity)))
      (norm_nonneg _) (by positivity)) ?_)
    calc _ = P * √C * r ^ 2 * t ^ 2 := by rw [hP]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hPC (sq_nonneg t)
  let d : ℝ → ℝ := fun t => ‖g (t • y) - g 0‖
  let v : ℝ → ℝ := fun t => ‖radialOp g (t • y)‖
  have h0U : (0 : Space n) ∈ U := h.zero_mem hy
  have hV0 : radialOp g 0 = 0 := by ext1; simp [radialOp]
  have hcd : ContinuousOn d (Icc 0 1) := fun t ht =>
    (((h.hasDerivAt_ray y (hmem t ht)).continuousAt.sub continuousAt_const).norm
      ).continuousWithinAt
  have hsm : ContinuousOn (fun t : ℝ => t • y) (Icc 0 1) :=
    (continuous_id.smul continuous_const).continuousOn
  have hcv : ContinuousOn v (Icc 0 1) :=
    (h.contDiffOn_radialOp.continuousOn.comp hsm hmem).norm
  -- estimates at `T` from the non-strict bounds up to `T`
  have hboot : ∀ T ∈ Icc (0 : ℝ) 1, (∀ s ∈ Icc 0 T, d s ≤ 1 / 2 ∧ v s ≤ 1 / 16 * s) →
      d T ≤ 3 / 16 ∧ v T ≤ 9 / 256 * T ^ 2 := by
    intro T hT hs
    have hsub : Icc 0 T ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hT.2
    constructor
    · have hb : ∀ s ∈ Ico 0 T, ‖fderiv ℝ g (s • y) y‖ ≤ 3 / 16 := fun s hs' => by
        have hs1 := hs s (Ico_subset_Icc_self hs')
        rcases hs'.1.eq_or_lt with rfl | hpos
        · simp [h.fderiv_metric_zero h0U]
          norm_num
        refine le_of_mul_le_mul_left ?_ hpos
        have hg : ‖g (s • y)‖ ≤ 3 / 2 := by
          have := norm_le_norm_add_norm_sub' (g (s • y)) (g 0)
          linarith [h.norm_at_zero_le, hs1.1]
        calc s * ‖fderiv ℝ g (s • y) y‖ = ‖s • fderiv ℝ g (s • y) y‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
          _ ≤ 2 * ‖g (s • y)‖ * v s := by
              rw [h.smul_fderiv_ray y (hmem s (hsub (Ico_subset_Icc_self hs')))]
              exact norm_symComp_le _ _
          _ ≤ 2 * (3 / 2) * (1 / 16 * s) := by gcongr; exact hs1.2
          _ = s * (3 / 16) := by ring
      have h1 := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s : ℝ => g (s • y))
        (fun s hs' => (h.hasDerivAt_ray y (hmem s (hsub hs'))).hasDerivWithinAt) hb T
        ⟨hT.1, le_rfl⟩
      simp only [zero_smul, sub_zero] at h1
      linarith [hT.2]
    · rcases hT.1.eq_or_lt with rfl | hpos
      · simp [v, hV0]
      have hb : ∀ s ∈ Ico 0 T,
          ‖-((radialOp g (s • y)).comp (radialOp g (s • y))) - radialCurvature g (s • y)‖ ≤
            9 / 256 * T ^ 2 := fun s hs' => by
        have hsT := Ico_subset_Icc_self hs'
        have hs1 := hs s hsT
        refine (norm_sub_le _ _).trans ?_
        rw [norm_neg]
        have hst : s ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hs'.1 hs'.2.le 2
        have e1 : ‖(radialOp g (s • y)).comp (radialOp g (s • y))‖ ≤ (1 / 16 * s) * (1 / 16 * s) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul hs1.2 hs1.2 (norm_nonneg _) ((norm_nonneg _).trans hs1.2))
        linarith [hQ s (hsub hsT) hs1.1]
      have h1 := norm_image_sub_le_of_norm_deriv_le_segment'
        (f := fun s : ℝ => s • radialOp g (s • y))
        (fun s hs' => (h.hasDerivAt_ray_radialOp y (hmem s (hsub hs'))).hasDerivWithinAt) hb T
        ⟨hT.1, le_rfl⟩
      simp only [zero_smul, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hpos] at h1
      exact le_of_mul_le_mul_left (h1.trans_eq (mul_comm _ _)) hpos
  -- near the centre the bounds hold strictly
  obtain ⟨δ, hδ, hsmall⟩ : ∃ δ > (0 : ℝ), ∀ s, |s| < δ → v s ≤ 1 / 32 * |s| ∧ d s < 1 / 2 := by
    have hA : (0 : ℝ) • y ∈ U := by simpa using h0U
    have hd0 := ((h.contDiffOn_radialOp.contDiffAt (h.isOpen.mem_nhds hA)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const y)
    have hd1 : HasDerivAt (fun s : ℝ => radialOp g (s • y))
        (0 : Space n →L[ℝ] Space n) 0 := by
      refine hd0.congr_deriv ?_
      rw [zero_smul, h.fderiv_radialOp_zero h0U, zero_apply]
    have ev1 := hd1.isLittleO.def (c := 1 / 32) (by norm_num)
    have ev2 : ∀ᶠ s in 𝓝 (0 : ℝ), d s < 1 / 2 :=
      ((h.hasDerivAt_ray y hA).continuousAt.sub continuousAt_const).norm.eventually
        (gt_mem_nhds (by simp))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (ev1.and ev2)
    refine ⟨δ, hδ, fun s hs => ?_⟩
    have := hball (y := s) (by simpa [Real.dist_eq] using hs)
    simpa [hV0, v] using this
  have hall : ∀ t ∈ Icc (0 : ℝ) 1, d t ≤ 1 / 2 ∧ v t ≤ 1 / 16 * t := by
    set B : Set ℝ := Icc (δ / 2) 1 ∩ (Icc 0 1 ∩
      ({t | 1 / 2 ≤ d t} ∪ {t | 1 / 16 * t ≤ v t})) with hB
    have hgood : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ B → d t ≤ 1 / 2 ∧ v t ≤ 1 / 16 * t := by
      intro t ht htB
      rcases lt_or_ge t (δ / 2) with hlt | hge
      · obtain ⟨h1, h2⟩ := hsmall t (by rw [abs_of_nonneg ht.1]; linarith)
        rw [abs_of_nonneg ht.1] at h1
        exact ⟨h2.le, by linarith [ht.1]⟩
      · exact ⟨le_of_lt (not_le.1 fun hh => htB ⟨⟨hge, ht.2⟩, ht, Or.inl hh⟩),
          le_of_lt (not_le.1 fun hh => htB ⟨⟨hge, ht.2⟩, ht, Or.inr hh⟩)⟩
    by_contra hne
    push Not at hne
    obtain ⟨t₁, ht₁, hbad⟩ := hne
    have hBne : B.Nonempty := by
      by_contra hem
      exact absurd (hgood t₁ ht₁ fun hh => hem ⟨_, hh⟩).2 (not_le.2 (hbad (hgood t₁ ht₁
        fun hh => hem ⟨_, hh⟩).1))
    have hBc : IsClosed B := by
      refine isClosed_Icc.inter ?_
      rw [inter_union_distrib_left]
      exact (hcd.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).union
        (isClosed_Icc.isClosed_le (continuous_const.mul continuous_id).continuousOn hcv)
    have hbdd : BddBelow B := ⟨δ / 2, fun t ht => ht.1.1⟩
    obtain ⟨⟨hδ0, hT1⟩, hT0, hTbad⟩ := hBc.csInf_mem hBne hbdd
    set T := sInf B
    have hpre : ∀ s ∈ Ico 0 T, d s ≤ 1 / 2 ∧ v s ≤ 1 / 16 * s := fun s hs =>
      hgood s ⟨hs.1, hs.2.le.trans hT1⟩ fun hh => hs.2.not_ge (csInf_le hbdd hh)
    have hpos : 0 < T := lt_of_lt_of_le (by linarith) hδ0
    have hle : ∀ s ∈ Icc 0 T, d s ≤ 1 / 2 ∧ v s ≤ 1 / 16 * s := fun s hs => by
      rw [← closure_Ico hpos.ne] at hs
      have hsub : closure (Ico 0 T) ⊆ Icc (0 : ℝ) 1 :=
        (closure_mono Ico_subset_Icc_self).trans (by
          rw [isClosed_Icc.closure_eq]; exact Icc_subset_Icc le_rfl hT1)
      exact ⟨le_on_closure (fun z hz => (hpre z hz).1) (hcd.mono hsub) continuousOn_const hs,
        le_on_closure (fun z hz => (hpre z hz).2) (hcv.mono hsub)
          (continuous_const.mul continuous_id).continuousOn hs⟩
    obtain ⟨hd, hv⟩ := hboot T ⟨hpos.le, hT1⟩ hle
    rcases hTbad with hh | hh
    · linarith [show 1 / 2 ≤ d T from hh]
    · have : 1 / 16 * T ≤ v T := hh
      have hTT : T ^ 2 ≤ T := by rw [sq]; exact mul_le_of_le_one_left hpos.le hT1
      linarith
  refine ⟨?_, fun t ht => ?_⟩
  · have := (hboot 1 ⟨zero_le_one, le_rfl⟩ hall).1
    simp only [d, one_smul] at this
    linarith
  · refine (hboot t ht fun s hs => hall s ⟨hs.1, hs.2.trans ht.2⟩).2.trans ?_
    linarith [sq_nonneg t]

end Coord

end Riemannian
