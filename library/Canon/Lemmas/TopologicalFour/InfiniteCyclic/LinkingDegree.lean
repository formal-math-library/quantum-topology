/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The sum of the local signs as an integral

## Main results

* `TopologicalFour.InfiniteCyclic.exists_integral_eq_sum_sign_mul`: for a map with finitely many
  regular zeros in a compact set, the integral of the pullback of a density supported near zero
  is the sum of the signs of the zeros times the total mass.
-/

open MeasureTheory Set Metric Topology Filter

noncomputable section

namespace TopologicalFour.InfiniteCyclic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Φ : E → E}

/-- Near a regular zero a density supported near zero pulls back to its mass times the sign. -/
theorem exists_local_sign (μ : Measure E) [μ.IsAddHaarMeasure] (hΦ : ContDiff ℝ 1 Φ) {q : E}
    (hq : Φ q = 0) (hdet : (fderiv ℝ Φ q).det ≠ 0) {V : Set E} (hV : IsOpen V) (hqV : q ∈ V) :
    ∃ U, IsOpen U ∧ q ∈ U ∧ U ⊆ V ∧ ∃ ε, 0 < ε ∧ ∀ ρ : E → ℝ, (∀ y, ε ≤ ‖y‖ → ρ y = 0) →
      ∫ x in U, ρ (Φ x) * (fderiv ℝ Φ x).det ∂μ =
        ((SignType.sign (fderiv ℝ Φ q).det : SignType) : ℝ) * ∫ y, ρ y ∂μ := by
  set d := (fderiv ℝ Φ q).det
  have hder : HasFDerivAt Φ
      (((fderiv ℝ Φ q).toContinuousLinearEquivOfDetNeZero hdet : E ≃L[ℝ] E) : E →L[ℝ] E) q := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact ((hΦ.differentiable one_ne_zero) q).hasFDerivAt
  set e := hΦ.contDiffAt.toOpenPartialHomeomorph Φ hder one_ne_zero
  have he : (e : E → E) = Φ := ContDiffAt.toOpenPartialHomeomorph_coe _ hder one_ne_zero
  have hcd : Continuous fun x => d * (fderiv ℝ Φ x).det :=
    continuous_const.mul (ContinuousLinearMap.continuous_det.comp
      (hΦ.continuous_fderiv one_ne_zero))
  set U := e.source ∩ (V ∩ {x | 0 < d * (fderiv ℝ Φ x).det}) with hU
  have hUo : IsOpen U := e.open_source.inter (hV.inter (isOpen_lt continuous_const hcd))
  have hqU : q ∈ U := ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source hΦ.contDiffAt hder one_ne_zero,
    hqV, mul_self_pos.2 hdet⟩
  have himg : IsOpen (Φ '' U) := by
    rw [← he]
    exact e.isOpen_image_of_subset_source hUo inter_subset_left
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 himg 0 ⟨q, hqU, hq⟩
  refine ⟨U, hUo, hqU, fun x hx => hx.2.1, ε, hε, fun ρ hρ => ?_⟩
  have hinj : InjOn Φ U := by
    rw [← he]
    exact e.injOn.mono inter_subset_left
  have hs : ∀ x ∈ U, ρ (Φ x) * (fderiv ℝ Φ x).det =
      ((SignType.sign d : SignType) : ℝ) * (|(fderiv ℝ Φ x).det| • ρ (Φ x)) := fun x hx => by
    rcases lt_or_gt_of_ne hdet with hd | hd
    · rw [abs_of_neg (neg_of_mul_pos_right hx.2.2 hd.le), sign_neg hd]
      simp [mul_comm]
    · rw [abs_of_pos (pos_of_mul_pos_right hx.2.2 hd.le), sign_pos hd]
      simp [mul_comm]
  rw [setIntegral_congr_fun hUo.measurableSet hs, integral_const_mul,
    ← integral_image_eq_integral_abs_det_fderiv_smul μ hUo.measurableSet
      (fun x _ => ((hΦ.differentiable one_ne_zero) x).hasFDerivAt.hasFDerivWithinAt) hinj,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  exact fun y hy => hρ y (not_lt.1 fun h => hy (hball (mem_ball_zero_iff.2 h)))

/-- **The sum of the local signs.**  If the zeros of `Φ` in a compact set `K` are finitely many
regular points of its interior, then for every density supported close enough to zero the
integral of its pullback over `K` is the sum of their signs times the total mass. -/
theorem exists_integral_eq_sum_sign_mul (μ : Measure E) [μ.IsAddHaarMeasure]
    (hΦ : ContDiff ℝ 1 Φ) {K : Set E} (hK : IsCompact K) (S : Finset E)
    (hS : ∀ q ∈ K, Φ q = 0 → q ∈ S) (hSK : ∀ q ∈ S, q ∈ interior K ∧ Φ q = 0)
    (hdet : ∀ q ∈ S, (fderiv ℝ Φ q).det ≠ 0) :
    ∃ ε, 0 < ε ∧ ∀ ρ : E → ℝ, Continuous ρ → (∀ y, ε ≤ ‖y‖ → ρ y = 0) →
      ∫ x in K, ρ (Φ x) * (fderiv ℝ Φ x).det ∂μ =
        (∑ q ∈ S, ((SignType.sign (fderiv ℝ Φ q).det : SignType) : ℝ)) * ∫ y, ρ y ∂μ := by
  classical
  obtain ⟨V, hV, hVd⟩ := (S.finite_toSet).t2_separation
  choose! U hUo hqU hUV ε hε hint using fun q (hq : q ∈ S) =>
    exists_local_sign μ hΦ (hSK q hq).2 (hdet q hq) ((hV q).2.inter isOpen_interior)
      ⟨(hV q).1, (hSK q hq).1⟩
  have hUK : ∀ q ∈ S, U q ⊆ K := fun q hq x hx => interior_subset (hUV q hq hx).2
  set O := ⋃ q ∈ S, U q
  have hOo : IsOpen O := isOpen_biUnion hUo
  have hne : ∀ x ∈ K \ O, Φ x ≠ 0 := fun x hx h =>
    hx.2 (mem_biUnion (hS x hx.1 h) (hqU x (hS x hx.1 h)))
  obtain ⟨c, hc, hcK⟩ : ∃ c, 0 < c ∧ ∀ x ∈ K \ O, c ≤ ‖Φ x‖ := by
    rcases (K \ O).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨x, hx, hmin⟩ := (hK.diff hOo).exists_isMinOn h hΦ.continuous.norm.continuousOn
      exact ⟨‖Φ x‖, norm_pos_iff.2 (hne x hx), fun y hy => hmin hy⟩
  obtain ⟨δ, hδ, hδc, hδε⟩ : ∃ δ, 0 < δ ∧ δ ≤ c ∧ ∀ q ∈ S, δ ≤ ε q := by
    rcases S.eq_empty_or_nonempty with rfl | h
    · exact ⟨c, hc, le_rfl, by simp⟩
    · exact ⟨min c (S.inf' h ε), lt_min hc ((Finset.lt_inf'_iff h).2 hε), min_le_left _ _,
        fun q hq => (min_le_right _ _).trans (Finset.inf'_le _ hq)⟩
  refine ⟨δ, hδ, fun ρ hρc hρ => ?_⟩
  set g := fun x => ρ (Φ x) * (fderiv ℝ Φ x).det
  have hg : Continuous g := (hρc.comp hΦ.continuous).mul
    (ContinuousLinearMap.continuous_det.comp (hΦ.continuous_fderiv one_ne_zero))
  have hOK : O ⊆ K := iUnion₂_subset hUK
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hK.measurableSet hOK fun x hx => by
      simp [hρ _ (hδc.trans (hcK x hx))]]
  rw [integral_biUnion_finset S (fun q hq => (hUo q hq).measurableSet)
    (hVd.mono_on fun q hq x hx => (hUV q hq hx).1)
    (fun q hq => (hg.continuousOn.integrableOn_compact hK).mono_set (hUK q hq)), Finset.sum_mul]
  exact Finset.sum_congr rfl fun q hq => hint q hq ρ fun y hy => hρ y ((hδε q hq).trans hy)

end TopologicalFour.InfiniteCyclic
