import Canon.Other.Proofs.Lemmas.Knot.SatelliteClosure.LinearFrame
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Frames along an arc with prescribed ends

Two fields that complete the velocity of an arc to frames of one orientation, given as constant
vectors near the two ends of the arc, are joined by smooth fields that do so all along it. A generic
correction makes the first field nowhere tangent, and the second is then free in a half space.

## Main results

* `Canon.CassonHeegaard.exists_arcFrame`
-/

noncomputable section

open Set Filter Topology Module
open Canon.GaussIntegral
open scoped ContDiff

namespace Canon.CassonHeegaard

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Some smooth field with prescribed constant ends is nowhere tangent to the velocity between
them. -/
theorem exists_transverseField {T : ℝ → E} (hT : ContDiff ℝ ∞ T) {a' b' : ℝ} (hab : a' < b')
    (X₀ X₁ : E) : ∃ X : ℝ → E, ContDiff ℝ ∞ X ∧ (∀ t ≤ a', X t = X₀) ∧ (∀ t, b' ≤ t → X t = X₁) ∧
      ∀ t ∈ Ioo a' b', ∀ c : ℝ, X t ≠ c • T t := by
  set μ : ℝ → ℝ := fun t => Real.smoothTransition ((t - a') / (b' - a')) with hμ
  set ρ : ℝ → ℝ := fun t => μ t * Real.smoothTransition ((b' - t) / (b' - a')) with hρ
  set B : ℝ → E := fun t => (1 - μ t) • X₀ + μ t • X₁ with hB
  have hd : 0 < b' - a' := by linarith
  have hμs : ContDiff ℝ ∞ μ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hρs : ContDiff ℝ ∞ ρ := hμs.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hBs : ContDiff ℝ ∞ B :=
    ((contDiff_const.sub hμs).smul contDiff_const).add (hμs.smul contDiff_const)
  have hρ0 : ∀ t ∈ Ioo a' b', 0 < ρ t := fun t ht => mul_pos
    (Real.smoothTransition.pos_of_pos (div_pos (sub_pos.2 ht.1) hd))
    (Real.smoothTransition.pos_of_pos (div_pos (sub_pos.2 ht.2) hd))
  set F : ℝ × ℝ → E := fun p => (ρ p.1)⁻¹ • (p.2 • T p.1 - B p.1) with hF
  have hFs : ContDiffOn ℝ 1 F (Ioo a' b' ×ˢ univ) :=
    (((hρs.comp contDiff_fst).contDiffOn.inv fun p hp => (hρ0 _ hp.1).ne').smul
      ((contDiff_snd.smul (hT.comp contDiff_fst)).sub (hBs.comp contDiff_fst)).contDiffOn).of_le
        (by simp)
  obtain ⟨w, hw⟩ := (hFs.dense_compl_image_of_dimH_lt_finrank
    ((convex_Ioo a' b').prod convex_univ) Subset.rfl
    ((dimH_mono (subset_univ _)).trans_lt (by
      rw [Real.dimH_univ_eq_finrank]; simp; norm_num))).nonempty
  refine ⟨fun t => B t + ρ t • w, hBs.add (hρs.smul contDiff_const), fun t ht => ?_, fun t ht => ?_,
    fun t ht c e => hw ⟨(t, c), ⟨ht, mem_univ _⟩, ?_⟩⟩
  · have : μ t = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) hd.le)
    simp [hB, hρ, this]
  · have h1 : μ t = 1 := Real.smoothTransition.one_of_one_le ((one_le_div hd).2 (by linarith))
    have h2 : ρ t = 0 := by
      rw [hρ]
      exact mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le))
    simp [hB, h1, h2]
  · show (ρ t)⁻¹ • (c • T t - B t) = w
    rw [← e, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (hρ0 t ht).ne', one_smul]

/-- **A frame along an arc.** Constant completions of the velocity near the two ends, of one
orientation, extend to smooth completions of that orientation all along the arc. -/
theorem exists_arcFrame {C : ℝ → E} (hC : ContDiff ℝ ∞ C) (hne : ∀ t, deriv C t ≠ 0)
    {a a' b' b : ℝ} (haa : a ≤ a') (hab : a' < b') (hbb : b' ≤ b) {X₀ Y₀ X₁ Y₁ : E} {s : ℝ}
    (h₀ : ∀ t ∈ Icc a a', 0 < s * triple (deriv C t) X₀ Y₀)
    (h₁ : ∀ t ∈ Icc b' b, 0 < s * triple (deriv C t) X₁ Y₁) :
    ∃ X Y : ℝ → E, ContDiff ℝ ∞ X ∧ ContDiff ℝ ∞ Y ∧
      (∀ t ≤ a', X t = X₀ ∧ Y t = Y₀) ∧ (∀ t, b' ≤ t → X t = X₁ ∧ Y t = Y₁) ∧
      ∀ t ∈ Icc a b, 0 < s * triple (deriv C t) (X t) (Y t) := by
  have hT : ContDiff ℝ ∞ (deriv C) := (contDiff_infty_iff_deriv.1 hC).2
  have hs : s ≠ 0 := fun e => by simpa [e] using h₀ a' (right_mem_Icc.2 haa)
  obtain ⟨X, hX, hX0, hX1, hXne⟩ := exists_transverseField hT hab X₀ X₁
  have hind : ∀ t ∈ Icc a b, ∀ c : ℝ, X t ≠ c • deriv C t := by
    intro t ht c
    rcases le_or_gt t a' with h | h
    · rw [hX0 t h]
      exact ne_smul_of_triple_ne_zero (right_ne_zero_of_mul (h₀ t ⟨ht.1, h⟩).ne') c
    rcases le_or_gt b' t with h' | h'
    · rw [hX1 t h']
      exact ne_smul_of_triple_ne_zero (right_ne_zero_of_mul (h₁ t ⟨h', ht.2⟩).ne') c
    exact hXne t ⟨h, h'⟩ c
  -- the constant second vectors stay positive a little beyond the ends
  have hopen : ∀ Z : E, IsOpen {t | 0 < s * triple (deriv C t) (X t) Z} := fun Z => by
    have h' := fun {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (i : Fin 3) =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hf.continuous
    refine isOpen_lt continuous_const (continuous_const.mul ?_)
    simp only [triple_def]
    have a0 := h' hT 0; have a1 := h' hT 1; have a2 := h' hT 2
    have b0 := h' hX 0; have b1 := h' hX 1; have b2 := h' hX 2
    simp only [Function.comp_def, PiLp.proj_apply] at a0 a1 a2 b0 b1 b2
    fun_prop
  obtain ⟨δ, hδ, hδ0, hδ1, hδm⟩ : ∃ δ, 0 < δ ∧
      (∀ t, a ≤ t → t < a' + δ → 0 < s * triple (deriv C t) (X t) Y₀) ∧
      (∀ t, t ≤ b → b' - δ < t → 0 < s * triple (deriv C t) (X t) Y₁) ∧
      a' + δ ≤ b' - δ := by
    have m0 := (hopen Y₀).mem_nhds (x := a') (by
      show 0 < s * triple _ (X a') Y₀; rw [hX0 a' le_rfl]; exact h₀ a' (right_mem_Icc.2 haa))
    have m1 := (hopen Y₁).mem_nhds (x := b') (by
      show 0 < s * triple _ (X b') Y₁; rw [hX1 b' le_rfl]; exact h₁ b' (left_mem_Icc.2 hbb))
    obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.1 m0
    obtain ⟨q, hq, hq'⟩ := Metric.mem_nhds_iff.1 m1
    refine ⟨min (min r q) ((b' - a') / 2), by have := sub_pos.2 hab; positivity,
      fun t ht ht' => ?_, fun t ht ht' => ?_, by
        linarith [min_le_right (min r q) ((b' - a') / 2)]⟩
    · rcases le_or_gt t a' with h | h
      · rw [hX0 t h]; exact h₀ t ⟨ht, h⟩
      · exact hr' (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 h)]
          linarith [min_le_left (min r q) ((b' - a') / 2), min_le_left r q])
    · rcases le_or_gt b' t with h | h
      · rw [hX1 t h]; exact h₁ t ⟨h, ht⟩
      · exact hq' (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.2 h)]
          linarith [min_le_left (min r q) ((b' - a') / 2), min_le_right r q])
  set u : ℝ → ℝ := fun t => Real.smoothTransition ((a' + δ - t) / δ) with hu
  set v : ℝ → ℝ := fun t => Real.smoothTransition ((t - (b' - δ)) / δ) with hv
  have hus : ContDiff ℝ ∞ u :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hvs : ContDiff ℝ ∞ v :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hu1 : ∀ t ≤ a', u t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith))
  have hv1 : ∀ t, b' ≤ t → v t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith))
  have hu0 : ∀ t, a' + δ ≤ t → u t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  have hv0 : ∀ t ≤ b' - δ, v t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  refine ⟨X, fun t => u t • Y₀ + v t • Y₁ +
      ((1 - u t - v t) * s) • frameCompletion (deriv C t) (X t), hX,
    ((hus.smul contDiff_const).add (hvs.smul contDiff_const)).add
      ((((contDiff_const.sub hus).sub hvs).mul contDiff_const).smul
        (contDiff_frameCompletion hT hX)),
    fun t ht => ⟨hX0 t ht, by simp [hu1 t ht, hv0 t (by linarith)]⟩,
    fun t ht => ⟨hX1 t ht, by simp [hv1 t ht, hu0 t (by linarith)]⟩, fun t ht => ?_⟩
  have hc := mul_pos (mul_self_pos.2 hs) (triple_frameCompletion_pos (hne t) (hind t ht))
  have e : s * triple (deriv C t) (X t) (u t • Y₀ + v t • Y₁ +
      ((1 - u t - v t) * s) • frameCompletion (deriv C t) (X t)) =
      u t * (s * triple (deriv C t) (X t) Y₀) + v t * (s * triple (deriv C t) (X t) Y₁) +
        (1 - u t - v t) * (s * s * triple (deriv C t) (X t) (frameCompletion (deriv C t) (X t))) := by
    simp [triple_def]; ring
  rw [e]
  rcases lt_or_ge t (a' + δ) with h | h
  · have hp := hδ0 t ht.1 h
    have hu' : 0 < u t :=
      Real.smoothTransition.pos_of_pos (div_pos (by linarith) hδ)
    have : u t ≤ 1 := Real.smoothTransition.le_one _
    rw [hv0 t (by linarith)]
    nlinarith [mul_pos hu' hp]
  rw [hu0 t h]
  rcases lt_or_ge (b' - δ) t with h' | h'
  · have hp := hδ1 t ht.2 h'
    have hv' : 0 < v t := Real.smoothTransition.pos_of_pos (div_pos (by linarith) hδ)
    have : v t ≤ 1 := Real.smoothTransition.le_one _
    nlinarith [mul_pos hv' hp]
  · rw [hv0 t h']
    linarith

end Canon.CassonHeegaard

end
