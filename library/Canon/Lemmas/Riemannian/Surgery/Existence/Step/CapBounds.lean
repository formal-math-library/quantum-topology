/-
The curvature of the metric in the coordinates of a cap.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.Step.CapMetric
import Canon.Lemmas.Riemannian.Surgery.Metric.CapCloseness
import Canon.Lemmas.Riemannian.Surgery.Metric.PinchingPullback
import Canon.Lemmas.Riemannian.Surgery.Metric.Pinching

/-!
# The curvature of a cap

* `Riemannian.Surgery.exists_cap_bounds`: radii of gluing such that on necks of small quality the
  cap is close to the standard one, has scalar curvature between `0` and a multiple of the scale,
  and is pinched where the neck is.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter Metric
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian.Surgery

open Coord (Space)
open MetricSurgery (surgered)
open HamiltonIvey (IsPinchedIn)

universe u

/-- **The curvature of a cap.** There are radii `a < b` of gluing, a bound `C` and, for each
quality `δ` of caps, a quality `δ₀` of necks, such that on a `δ'`-neck of scale `Q` with `δ' ≤ δ₀`
the surgered metric is `δ`-close to the standard cap and, on the closed unit ball, its scalar
curvature is in `[0, C Q]` and it is pinched if the metric of the manifold is. -/
theorem exists_cap_bounds :
    ∃ a b C : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ δ ∧ δ₀ < 2 ∧
        (∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ → Real.exp (-δ'⁻¹) < √a) ∧
        ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
          {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
          {δ' Q : ℝ} {φ : Space 3 → M}, δ' ≤ δ₀ → IsNeck g δ' Q φ →
          (∀ j : ℕ, (j : ℝ) ≤ δ⁻¹ → ∀ x ∈ Metric.ball (0 : Space 3) (Real.exp δ⁻¹),
            (1 + ‖x‖) ^ (2 + j) * ‖iteratedFDeriv ℝ j
              (fun z => Q • surgeredNeck g a b Q φ z - StandardCap.capCoord z) x‖ ≤ δ) ∧
          ∀ x : Space 3, ‖x‖ ≤ 1 →
            0 ≤ Coord.scal (surgeredNeck g a b Q φ) x ∧
            Coord.scal (surgeredNeck g a b Q φ) x ≤ C * Q ∧
            ∀ t : ℝ, 0 ≤ t → HamiltonIvey.IsPinched g t →
              IsPinchedIn (surgeredNeck g a b Q φ) x t := by
  obtain ⟨a, b, c, δp, ha, hab, hbc, hc, hδp, hp⟩ := MetricSurgery.exists_surgery_pinching
  obtain ⟨C, δs, hδs, hs⟩ := MetricSurgery.exists_scal_surgered_le (b := b) ha hab
  refine ⟨a, b, max C 1, ha, hab, hbc.trans hc, le_max_right _ _, fun δ hδ => ?_⟩
  obtain ⟨δc, hδc, hδcδ, hclose⟩ :=
    MetricSurgery.exists_surgered_close (n := 3) ha hab (hbc.trans hc) hδ
  have hsa : 0 < √a := Real.sqrt_pos.2 ha
  set L := |Real.log (√a)| + 1
  refine ⟨min (min δc (1 / 3)) (min (min δp δs * a ^ 2) L⁻¹),
    lt_min (lt_min hδc (by norm_num)) (lt_min (by positivity) (by positivity)),
    (min_le_left _ _).trans ((min_le_left _ _).trans hδcδ),
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by norm_num), ?_, ?_⟩
  · intro δ' hδ' hle
    rw [← Real.exp_log hsa, Real.exp_lt_exp]
    have : L ≤ δ'⁻¹ := (le_inv_comm₀ (by positivity) hδ').2
      (hle.trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith [neg_abs_le (Real.log (√a)), abs_nonneg (Real.log (√a))]
  intro M _ _ _ g δ' Q φ hle hN
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle1, hle3⟩, hlea, hleL⟩ := hle
  have hδ' := hN.quality_pos
  have hQ := hN.scale_pos
  have hε2 : δ' < 2 := by linarith
  have hlen : Real.exp (-δ'⁻¹) < √a := by
    rw [← Real.exp_log hsa, Real.exp_lt_exp]
    have : L ≤ δ'⁻¹ := (le_inv_comm₀ (by positivity) hδ').2 hleL
    linarith [neg_abs_le (Real.log (√a)), abs_nonneg (Real.log (√a))]
  set m : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ := fun z => Q • pullback g φ z
  have hm : IsMetricOn m (shell 3 δ'⁻¹) := hN.isMetricOn hε2
  have hinv : δc⁻¹ ≤ δ'⁻¹ := inv_anti₀ hδ' hle1
  refine ⟨fun j hj x hx => ?_, fun x hx1 => ?_⟩
  · obtain ⟨-, hcl⟩ := hclose m _ hm (shell_mono hinv) (hN.mono hle1).close
    have e : (fun z => Q • surgeredNeck g a b Q φ z - StandardCap.capCoord z) =
        fun z => surgered a b m z - StandardCap.capCoord z :=
      funext fun z => by rw [surgeredNeck, smul_smul, mul_inv_cancel₀ hQ.ne', one_smul]
    rw [e]
    exact hcl j hj x hx
  have hann : ∀ z : Space 3, a ≤ ‖z‖ ^ 2 → ‖z‖ ^ 2 ≤ 1 →
      z ∈ shell 3 δ'⁻¹ ∧ ∀ j ≤ 2, ‖iteratedFDeriv ℝ j
        (fun w => m w - cylinder w) z‖ ≤ min δp δs := by
    intro z hz hz1
    have hzn : √a ≤ ‖z‖ := (Real.sqrt_le_left (norm_nonneg z)).2 hz
    have hz1' : ‖z‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 hz1
    have hzs : z ∈ shell 3 δ'⁻¹ :=
      ⟨hlen.trans_le hzn, hz1'.trans_lt (Real.one_lt_exp_iff.2 (inv_pos.2 hδ'))⟩
    refine ⟨hzs, fun j hj => ?_⟩
    have hj' : (j : ℝ) ≤ δ'⁻¹ := by
      have h2 : (j : ℝ) ≤ 2 := by exact_mod_cast hj
      have h3 : (1 / 3 : ℝ)⁻¹ ≤ δ'⁻¹ := inv_anti₀ hδ' hle3
      norm_num at h3
      linarith
    have h := hN.close j hj' z hzs
    have hpow : a ^ 2 ≤ ‖z‖ ^ (2 + j) := by
      calc a ^ 2 = (√a) ^ 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt ha.le]
        _ ≤ (√a) ^ (2 + j) := pow_le_pow_of_le_one hsa.le (hzn.trans hz1') (by omega)
        _ ≤ ‖z‖ ^ (2 + j) := pow_le_pow_left₀ hsa.le hzn _
    have h2 : ‖iteratedFDeriv ℝ j (fun w => m w - cylinder w) z‖ * a ^ 2 ≤
        min δp δs * a ^ 2 :=
      ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))).trans
        (h.trans hlea)
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hsub : {z : Space 3 | a ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ 1} ⊆ shell 3 δ'⁻¹ :=
    fun z hz => (hann z hz.1 hz.2).1
  have hx2 : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg x) hx1
  obtain ⟨h0, hpin⟩ := hp m _ hm hsub
    (fun z hz hz1 j hj => ((hann z hz hz1).2 j hj).trans (min_le_left _ _)) x hx2
  have hC : Coord.scal (surgered a b m) x ≤ C := hs m _ hm hsub
    (fun z hz hz1 j hj => ((hann z hz hz1).2 j hj).trans (min_le_right _ _)) x hx2
  have hxs : x ∈ {z : Space 3 | ‖z‖ ^ 2 < a} ∪ (shell 3 δ'⁻¹ ∩ {0}ᶜ) := by
    rcases lt_or_ge (‖x‖ ^ 2) a with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hsub ⟨h, hx2⟩, fun (h0 : x = 0) => by simp [h0] at h; linarith⟩
  have hsc : Coord.scal (surgeredNeck g a b Q φ) x = Q * Coord.scal (surgered a b m) x := by
    rw [show surgeredNeck g a b Q φ = fun z => Q⁻¹ • surgered a b m z from rfl,
      (MetricSurgery.isMetricOn_surgered hab hm).scal_const_smul hxs (inv_pos.2 hQ), inv_inv]
  refine ⟨hsc ▸ mul_nonneg hQ.le h0, hsc ▸ (mul_le_mul_of_nonneg_left
    (hC.trans (le_max_left C 1)) hQ.le).trans (mul_comm _ _).le, fun t ht hg => ?_⟩
  refine hpin Q⁻¹ t (inv_pos.2 hQ) ht fun hcx => ?_
  have hxsh : x ∈ shell 3 δ'⁻¹ := hsub ⟨by linarith, hx2⟩
  have e : (fun z => Q⁻¹ • m z) = pullback g φ :=
    funext fun z => inv_smul_smul₀ hQ.ne' _
  rw [e, isPinchedIn_pullback_iff g (isOpen_shell 3 _) hN.contMDiffOn
    (fun y hy => hN.injective_mfderiv hε2 hy) hxsh (chart_mem_atlas _ (φ x))
    (mem_chart_source _ _) ht]
  exact hg.isPinchedIn (chart_mem_atlas _ (φ x)) (mem_chart_source _ _)

end Riemannian.Surgery

end
