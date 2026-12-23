/-
Bounds for a smooth field of inner products near a compact set.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.PerturbedDensity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A smooth field of inner products is bounded on compact sets

* `Riemannian.Width.exists_isBoundedForm`: on a compact subset of the open set where it is defined,
  a field of inner products of class `C²` satisfies the bounds of
  `Riemannian.Width.IsBoundedForm` with its own derivative.
-/

open Set Metric
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- A continuous map on a compact set bounds its values by one constant. -/
theorem exists_forall_norm_le {W : Type*} [SeminormedAddCommGroup W] {K : Set E} (hK : IsCompact K)
    {f : E → W} (hf : ContinuousOn f K) : ∃ B, 0 ≤ B ∧ ∀ x ∈ K, ‖f x‖ ≤ B := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf
  exact ⟨max B 0, le_max_right _ _, fun x hx => (hB x hx).trans (le_max_left _ _)⟩

/-- A positive definite field on a compact set is bounded below by a positive multiple of the
square of the norm. -/
theorem exists_pos_forall_mul_sq_le [FiniteDimensional ℝ E] {G : E → E →L[ℝ] E →L[ℝ] ℝ}
    {K : Set E} (hK : IsCompact K) (hG : ContinuousOn G K)
    (hpos : ∀ x ∈ K, ∀ v, v ≠ 0 → 0 < G x v v) :
    ∃ c > 0, ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ G x v v := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  set S := K ×ˢ sphere (0 : E) 1
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine ⟨1, one_pos, fun x hx v => ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exfalso
      have : (x, ‖v‖⁻¹ • v) ∈ S := ⟨hx, by simp [norm_smul, norm_ne_zero_iff.2 hv]⟩
      rwa [hS] at this
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hmin⟩ := (hK.prod (isCompact_sphere (0 : E) 1)).exists_isMinOn hS
    (f := fun q : E × E => G q.1 q.2 q.2)
    (((hG.comp continuousOn_fst fun q hq => hq.1).clm_apply continuousOn_snd).clm_apply
      continuousOn_snd)
  have hb1 : ‖b‖ = 1 := mem_sphere_zero_iff_norm.1 hb
  refine ⟨G a b b, hpos a ha b (fun h => by simp [h] at hb1), fun x hx v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h : G a b b ≤ G x (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) :=
    hmin (show (x, ‖v‖⁻¹ • v) ∈ S from ⟨hx, by simp [norm_smul, hn.ne']⟩)
  simp only [map_smul, smul_apply, smul_eq_mul] at h
  calc G a b b * ‖v‖ ^ 2 ≤ ‖v‖⁻¹ * (‖v‖⁻¹ * G x v v) * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = G x v v := by field_simp

/-- On a compact set inside an open one, a `C²` map is Lipschitz and close to its linearisations to
second order, also for pairs of points whose segment leaves the set. -/
theorem exists_lipschitz_taylor [FiniteDimensional ℝ E] {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {f : E → W} {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hf : ContDiffOn ℝ 2 f U) :
    ∃ B, 0 ≤ B ∧ ∀ x ∈ K, ‖fderiv ℝ f x‖ ≤ B ∧ ∀ y ∈ K,
      ‖f y - f x‖ ≤ B * ‖y - x‖ ∧ ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ B * ‖y - x‖ ^ 2 := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  set K' := cthickening δ K
  have hK' : IsCompact K' := hK.cthickening
  have hd : DifferentiableOn ℝ f U := hf.differentiableOn (by norm_num)
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
  obtain ⟨B0, hB00, hB0⟩ := exists_forall_norm_le hK (hf.continuousOn.mono hKU)
  obtain ⟨B1, hB10, hB1⟩ := exists_forall_norm_le hK'
    ((hf.continuousOn_fderiv_of_isOpen hU (by norm_num)).mono hδU)
  obtain ⟨B2, hB20, hB2⟩ := exists_forall_norm_le hK'
    ((h1.continuousOn_fderiv_of_isOpen hU le_rfl).mono hδU)
  refine ⟨B1 + B2 + 2 * B0 / δ + 2 * B0 / δ ^ 2 + B1 / δ, by positivity, fun x hx => ?_⟩
  have hxK' : x ∈ K' := self_subset_cthickening K hx
  have hB1x := hB1 x hxK'
  refine ⟨?_, fun y hy => ?_⟩
  · have : 0 ≤ 2 * B0 / δ + 2 * B0 / δ ^ 2 + B1 / δ := by positivity
    linarith
  set d := ‖y - x‖
  have hd0 : 0 ≤ d := norm_nonneg _
  set B := B1 + B2 + 2 * B0 / δ + 2 * B0 / δ ^ 2 + B1 / δ
  rcases le_or_gt d δ with hle | hlt
  · have hball : closedBall x d ⊆ K' := (closedBall_subset_closedBall hle).trans
      (closedBall_subset_cthickening hx δ)
    have hyb : y ∈ closedBall x d := by simp [d, dist_eq_norm]
    have hxb : x ∈ closedBall x d := mem_closedBall_self hd0
    have hdiff : ∀ z ∈ closedBall x d, DifferentiableAt ℝ f z := fun z hz =>
      hd.differentiableAt (hU.mem_nhds (hδU (hball hz)))
    have hlip := (convex_closedBall x d).norm_image_sub_le_of_norm_fderiv_le hdiff
      (fun z hz => hB1 z (hball hz)) hxb hyb
    have hosc : ∀ z ∈ closedBall x d, ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ B2 * d := fun z hz =>
      ((convex_closedBall x d).norm_image_sub_le_of_norm_fderiv_le
        (fun w hw => (h1.differentiableOn one_ne_zero).differentiableAt
          (hU.mem_nhds (hδU (hball hw)))) (fun w hw => hB2 w (hball hw)) hxb hz).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hz) hB20)
    have htay := (convex_closedBall x d).norm_image_sub_le_of_norm_fderiv_le' hdiff hosc hxb hyb
    have e1 : 0 ≤ 2 * B0 / δ + 2 * B0 / δ ^ 2 + B1 / δ := by positivity
    exact ⟨hlip.trans (mul_le_mul_of_nonneg_right (by linarith) hd0),
      htay.trans ((le_of_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right (by linarith : B2 ≤ B) (sq_nonneg d)))⟩
  · have hfar : ‖f y - f x‖ ≤ 2 * B0 := by
      linarith [norm_sub_le (f y) (f x), hB0 x hx, hB0 y hy]
    have hd1 : 1 ≤ d / δ := (one_le_div hδ).2 hlt.le
    constructor
    · calc ‖f y - f x‖ ≤ 2 * B0 := hfar
        _ ≤ 2 * B0 * (d / δ) := le_mul_of_one_le_right (by linarith) hd1
        _ = 2 * B0 / δ * d := by ring
        _ ≤ B * d := by
            refine mul_le_mul_of_nonneg_right ?_ hd0
            have : 0 ≤ B2 + 2 * B0 / δ ^ 2 + B1 / δ := by positivity
            simp only [B]
            linarith
    · calc ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ 2 * B0 + B1 * d :=
            (norm_sub_le _ _).trans (add_le_add hfar
              ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hB1x hd0)))
        _ ≤ 2 * B0 * (d / δ) ^ 2 + B1 * d * (d / δ) := add_le_add
            (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hd1))
            (le_mul_of_one_le_right (by positivity) hd1)
        _ = (2 * B0 / δ ^ 2 + B1 / δ) * d ^ 2 := by ring
        _ ≤ B * d ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have : 0 ≤ B2 + 2 * B0 / δ := by positivity
            simp only [B]
            linarith

/-- The value of a bilinear form is at most its norm times the norms of the arguments. -/
theorem abs_apply_le_norm_mul (b : E →L[ℝ] E →L[ℝ] ℝ) {B : ℝ} (hb : ‖b‖ ≤ B) (v w : E) :
    |b v w| ≤ B * (‖v‖ * ‖w‖) := by
  calc |b v w| ≤ ‖b‖ * ‖v‖ * ‖w‖ := b.le_opNorm₂ v w
    _ ≤ B * ‖v‖ * ‖w‖ := by gcongr
    _ = _ := mul_assoc _ _ _

/-- **Bounds on a compact set.** -/
theorem exists_isBoundedForm [FiniteDimensional ℝ E] {G : E → E →L[ℝ] E →L[ℝ] ℝ} {U K : Set E}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hG : ContDiffOn ℝ 2 G U)
    (hs : ∀ x ∈ K, ∀ v w, G x v w = G x w v) (hpos : ∀ x ∈ K, ∀ v, v ≠ 0 → 0 < G x v v) :
    ∃ c L, IsBoundedForm G (fderiv ℝ G) K c L := by
  obtain ⟨c, hc, hlow⟩ := exists_pos_forall_mul_sq_le hK (hG.continuousOn.mono hKU) hpos
  obtain ⟨A, hA0, hA⟩ := exists_forall_norm_le hK (hG.continuousOn.mono hKU)
  obtain ⟨B, hB0, hB⟩ := exists_lipschitz_taylor hU hK hKU hG
  refine ⟨c, c + A + B, hc, by linarith, hs, hlow, fun x hx v w => ?_, fun x hx y hy v w => ?_,
    fun x hx ξ v w => ?_, fun x hx y hy v => ?_⟩
  · exact abs_apply_le_norm_mul (G x) ((hA x hx).trans (by linarith)) v w
  · have := abs_apply_le_norm_mul (G x - G y) (((hB y hy).2 x hx).1.trans
      (mul_le_mul_of_nonneg_right (by linarith : B ≤ c + A + B) (norm_nonneg _))) v w
    simpa using this
  · refine abs_apply_le_norm_mul (fderiv ℝ G x ξ) ?_ v w
    exact ((fderiv ℝ G x).le_opNorm ξ).trans
      (mul_le_mul_of_nonneg_right ((hB x hx).1.trans (by linarith)) (norm_nonneg _))
  · have := abs_apply_le_norm_mul (G y - G x - fderiv ℝ G x (y - x)) (((hB x hx).2 y hy).2.trans
      (mul_le_mul_of_nonneg_right (by linarith : B ≤ c + A + B) (sq_nonneg _))) v v
    simpa [sq, mul_assoc] using this

end Riemannian.Width
