import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Segments leaving a Lipschitz graph

A continuously differentiable map into `ℝ × F` takes short segments that start over the graph of
a Lipschitz function and have direction of nonvanishing image to curves that leave the graph at a
linear rate. So, where their first coordinate stands still, they move away from it.

## Main results

* `Canon.inner_pos_of_near_graph`;
* `Canon.eventually_inner_pos_of_segment_from_graph`.
-/

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Canon

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- If `d` and `e` are near a vector of length at least `c`, `d` has first coordinate zero and
`e.2`, corrected by at most `K` times `e.1`, is within `L ρ` of `ρ • u`, then `d` grows along
`u`. -/
theorem inner_pos_of_near_graph {c K L : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL : L < 1) :
    ∃ ε > 0, ∀ a d e : ℝ × F, ∀ w u : F, ∀ ρ : ℝ, c ≤ ‖a‖ → ‖d - a‖ ≤ ε → ‖e - a‖ ≤ ε →
      d.1 = 0 → ‖w‖ ≤ K * |e.1| → 0 ≤ ρ → ‖u‖ = 1 → ‖e.2 - w - ρ • u‖ ≤ L * ρ →
        0 < ⟪u, d.2⟫ := by
  set q := (1 - L) / (1 + L)
  have hq : 0 < q := div_pos (by linarith) (by linarith)
  have hq1 : q ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  set ε := q * c / (8 * (1 + K))
  have hε : 0 < ε := by positivity
  refine ⟨ε, hε, fun a d e w u ρ ha hd he hd1 hw hρ hu hball => ?_⟩
  have h8 : 8 * (1 + K) * ε = q * c := by simp only [ε]; field_simp
  have hd' := norm_fst_le (d - a)
  have he' := norm_fst_le (e - a)
  simp only [Prod.fst_sub, Real.norm_eq_abs, hd1, zero_sub, abs_neg] at hd' he'
  have ha1 : |a.1| ≤ ε := hd'.trans hd
  have he1 : |e.1| ≤ 2 * ε := by
    have := abs_add_le (e.1 - a.1) a.1
    rw [sub_add_cancel] at this
    linarith [he'.trans he]
  have hqc : q * c ≤ c := mul_le_of_le_one_left hc.le hq1
  have hKε : 0 ≤ K * ε := mul_nonneg hK hε.le
  have ha2 : c ≤ ‖a.2‖ := by
    rw [Prod.norm_def] at ha
    exact (le_max_iff.1 ha).resolve_left fun h => by
      rw [Real.norm_eq_abs] at h
      linarith
  set v := e.2 - w
  have hv : ‖v - a.2‖ ≤ ε + K * (2 * ε) := by
    rw [show v - a.2 = (e - a).2 - w by simp [v]; abel]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_snd_le _).trans he)
      (hw.trans (mul_le_mul_of_nonneg_left he1 hK)))
  have hvnorm : ‖v‖ ≤ (1 + L) * ρ := by
    have := norm_add_le (v - ρ • u) (ρ • u)
    rw [sub_add_cancel, norm_smul, hu, Real.norm_of_nonneg hρ, mul_one] at this
    linarith
  have hin : (1 - L) * ρ ≤ ⟪u, v⟫ := by
    have h := abs_real_inner_le_norm u (v - ρ • u)
    rw [hu, one_mul, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu,
      one_pow, mul_one] at h
    linarith [(abs_le.1 (h.trans hball)).1]
  have hqv : q * ‖v‖ ≤ ⟪u, v⟫ := by
    refine (mul_le_mul_of_nonneg_left hvnorm hq.le).trans (le_of_eq_of_le ?_ hin)
    simp only [q]
    field_simp
  have hdv : ⟪u, v⟫ - ⟪u, d.2⟫ ≤ ε + (ε + K * (2 * ε)) := by
    rw [← inner_sub_right]
    refine (real_inner_le_norm _ _).trans ?_
    rw [hu, one_mul, show v - d.2 = (v - a.2) - (d - a).2 by simp]
    exact (norm_sub_le _ _).trans (by linarith [(norm_snd_le (d - a)).trans hd])
  have hvlow : c - (ε + K * (2 * ε)) ≤ ‖v‖ := by
    have := norm_sub_norm_le a.2 v
    rw [norm_sub_rev a.2 v] at this
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hvlow hq.le,
    mul_le_mul_of_nonneg_right hq1 (by linarith : 0 ≤ ε + K * (2 * ε)), mul_pos hq hc]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : E → ℝ × F}
  {P' : E → E →L[ℝ] ℝ × F} {B : Set E} {π₀ : E} {f : ℝ → F} {K : NNReal}

/-- Near a point over a Lipschitz graph the images of segments that start over the graph grow, where
their first coordinate stands still, along every unit vector that nearly gives their offset. -/
theorem eventually_inner_pos_of_segment_from_graph (hB : Convex ℝ B)
    (hP : ∀ p ∈ B, HasFDerivWithinAt P (P' p) B p) (hP' : ContinuousWithinAt P' B π₀)
    (hf : LipschitzWith K f) {c R L : ℝ} (hc : 0 < c) (hR : 0 < R) (hL₀ : 0 ≤ L) (hL : L < 1) :
    ∀ᶠ z : E × ℝ in 𝓝 (π₀, 0), ∀ η : E, ‖η‖ ≤ R → c ≤ ‖P' π₀ η‖ → 0 < z.2 → z.1 ∈ B →
      z.1 + z.2 • η ∈ B → (P z.1).2 = f (P z.1).1 → ∀ u : F, ∀ ρ : ℝ, ‖u‖ = 1 → 0 ≤ ρ →
        ‖(P (z.1 + z.2 • η)).2 - f (P (z.1 + z.2 • η)).1 - ρ • u‖ ≤ L * ρ →
          ((P' (z.1 + z.2 • η) η).1 = 0 → 0 < ⟪u, (P' (z.1 + z.2 • η) η).2⟫) ∧
          ∀ μ ∈ Ico (0 : ℝ) 1, (P (z.1 + z.2 • η)).1 = (P (z.1 + (μ * z.2) • η)).1 →
            0 < ⟪u, (P (z.1 + z.2 • η)).2 - (P (z.1 + (μ * z.2) • η)).2⟫ := by
  obtain ⟨ε, hε, hkey⟩ := inner_pos_of_near_graph (F := F) hc K.2 hL₀ hL
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1
    (hP'.preimage_mem_nhdsWithin (show Metric.ball (P' π₀) (ε / R) ∈ 𝓝 (P' π₀) from
      Metric.ball_mem_nhds (α := E →L[ℝ] ℝ × F) (P' π₀) (div_pos hε hR)))
  have hS : ∀ p ∈ B ∩ Metric.ball π₀ r, ‖P' p - P' π₀‖ ≤ ε / R := fun p hp => by
    exact (dist_eq_norm (P' p) (P' π₀)).symm.trans_le (Metric.mem_ball.1 (hball ⟨hp.2, hp.1⟩)).le
  filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds π₀ (half_pos hr))
    (Metric.ball_mem_nhds (0 : ℝ) (show 0 < r / (2 * R) by positivity))] with ⟨π, l⟩ ⟨hπ, hl⟩ η hη
    hηc hl0 hπB hyB hgraph u ρ hu hρ hv
  simp only at hπ hl hl0 hπB hyB hgraph hv ⊢
  set y := π + l • η
  rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hl0.le] at hl
  have hseg : ∀ μ ∈ Icc (0 : ℝ) 1, π + (μ * l) • η ∈ B ∩ Metric.ball π₀ r := fun μ hμ => by
    refine ⟨hB.segment_subset hπB hyB ⟨1 - μ, μ, sub_nonneg.2 hμ.2, hμ.1, sub_add_cancel 1 μ, ?_⟩,
      ?_⟩
    · simp only [y, smul_add, smul_smul, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
    · have h1 : ‖(μ * l) • η‖ ≤ l * R := by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hμ.1 hl0.le)]
        exact mul_le_mul (mul_le_of_le_one_left hl0.le hμ.2) hη (norm_nonneg _) hl0.le
      have h2 : l * R < r / 2 := by
        have := mul_lt_mul_of_pos_right hl hR
        rwa [show r / (2 * R) * R = r / 2 by field_simp] at this
      rw [Metric.mem_ball, dist_eq_norm] at hπ ⊢
      rw [add_sub_right_comm]
      exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)
  have hy : y ∈ B ∩ Metric.ball π₀ r := by simpa using hseg 1 (right_mem_Icc.2 zero_le_one)
  have hmv : ∀ μ ∈ Ico (0 : ℝ) 1,
      ‖((1 - μ) * l)⁻¹ • (P y - P (π + (μ * l) • η)) - P' π₀ η‖ ≤ ε := fun μ hμ => by
    have hpos : 0 < (1 - μ) * l := mul_pos (sub_pos.2 hμ.2) hl0
    have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun p hp => (hP p hp.1).mono inter_subset_left) hS (hB.inter (convex_ball _ _))
      (hseg μ ⟨hμ.1, hμ.2.le⟩) hy
    rw [show y - (π + (μ * l) • η) = ((1 - μ) * l) • η by simp only [y]; module,
      map_smul, norm_smul, Real.norm_of_nonneg hpos.le] at h
    rw [show ((1 - μ) * l)⁻¹ • (P y - P (π + (μ * l) • η)) - P' π₀ η = ((1 - μ) * l)⁻¹ •
        (P y - P (π + (μ * l) • η) - ((1 - μ) * l) • P' π₀ η) by
      rw [smul_sub _ (P y - _), inv_smul_smul₀ hpos.ne'], norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_le_iff₀ hpos]
    refine h.trans ?_
    calc ε / R * ((1 - μ) * l * ‖η‖) ≤ ε / R * ((1 - μ) * l * R) := by gcongr
      _ = (1 - μ) * l * ε := by field_simp
  have he := hmv 0 ⟨le_rfl, one_pos⟩
  simp only [sub_zero, one_mul, zero_mul, zero_smul, add_zero] at he
  set w := l⁻¹ • (f (P y).1 - f (P π).1)
  have hw : ‖w‖ ≤ K * |(l⁻¹ • (P y - P π)).1| := by
    simp only [w, norm_smul, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, abs_mul, Real.norm_eq_abs]
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := hf.dist_le_mul (P y).1 (P π).1
    rwa [dist_eq_norm, Real.dist_eq] at this
  have hv' : ‖(l⁻¹ • (P y - P π)).2 - w - (ρ / l) • u‖ ≤ L * (ρ / l) := by
    rw [show (l⁻¹ • (P y - P π)).2 - w - (ρ / l) • u = l⁻¹ • ((P y).2 - f (P y).1 - ρ • u) by
      simp only [w, Prod.smul_snd, Prod.snd_sub, hgraph, div_eq_inv_mul, mul_smul]; module,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hl0.le), inv_mul_le_iff₀ hl0]
    exact hv.trans_eq (by field_simp)
  refine ⟨fun hd => hkey _ _ _ w u (ρ / l) hηc ?_ he hd hw (by positivity) hu hv',
    fun μ hμ heq => ?_⟩
  · rw [← sub_apply]
    exact ((P' y - P' π₀).le_opNorm η).trans
      ((mul_le_mul (hS y hy) hη (norm_nonneg _) (by positivity)).trans_eq (by field_simp))
  · have hpos : 0 < (1 - μ) * l := mul_pos (sub_pos.2 hμ.2) hl0
    have := hkey _ _ _ w u (ρ / l) hηc (hmv μ hμ) he (by simp [heq]) hw (by positivity) hu hv'
    rw [Prod.smul_snd, Prod.snd_sub, real_inner_smul_right] at this
    exact (mul_pos_iff_of_pos_left (inv_pos.2 hpos)).1 this

end Canon

end
