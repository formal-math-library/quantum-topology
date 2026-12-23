import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Short segments leaving a differentiable graph transversally

A continuously differentiable map into `ℝ × F` takes short segments that start over the graph of a
function, near a point where it is strictly differentiable, with directions transverse to the
graph, to curves that move away from it: along every unit vector that nearly gives their offset,
corrected by any slope near the derivative, they grow.

## Main results

* `Canon.eventually_inner_pos_of_transverse`.
-/

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Canon

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A vector near one that is within `L ρ` of `ρ • u` and not too short grows along `u`. -/
theorem inner_pos_of_near_cone {c L ρ δ : ℝ} (hL₀ : 0 ≤ L) (hρ : 0 ≤ ρ) {u v w : F}
    (hu : ‖u‖ = 1) (hv : ‖v - ρ • u‖ ≤ L * ρ) (hw : ‖v - w‖ ≤ δ) (hc : c ≤ ‖v‖)
    (hδ : (1 + L) * δ < (1 - L) * c) (hL : L < 1) : 0 < ⟪u, w⟫ := by
  have h1 : (1 - L) * ρ ≤ ⟪u, v⟫ := by
    have h := abs_real_inner_le_norm u (v - ρ • u)
    rw [hu, one_mul, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu,
      one_pow, mul_one] at h
    linarith [(abs_le.1 (h.trans hv)).1]
  have h2 : ‖v‖ ≤ (1 + L) * ρ := by
    have := norm_add_le (v - ρ • u) (ρ • u)
    rw [sub_add_cancel, norm_smul, hu, Real.norm_of_nonneg hρ, mul_one] at this
    linarith
  have h3 : ⟪u, v⟫ - ⟪u, w⟫ ≤ δ := by
    rw [← inner_sub_right]
    exact (real_inner_le_norm _ _).trans (by rw [hu, one_mul]; exact hw)
  nlinarith [mul_le_mul_of_nonneg_left (hc.trans h2) (sub_nonneg.2 hL.le)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : E → ℝ × F}
  {P' : E → E →L[ℝ] ℝ × F} {B : Set E} {π₀ : E} {f : ℝ → F} {σ : F}

/-- Near a point over a graph at which it has slope `σ`, the images of segments that start over the
graph in transverse directions grow along every unit vector that nearly gives their offset, after
correction by any slope near `σ`. -/
theorem eventually_inner_pos_of_transverse (hB : Convex ℝ B)
    (hP : ∀ p ∈ B, HasFDerivWithinAt P (P' p) B p) (hP' : ContinuousWithinAt P' B π₀)
    (hπ₀ : π₀ ∈ B) (hf : HasStrictDerivAt f σ (P π₀).1) {c R L : ℝ} (hc : 0 < c) (hR : 0 < R)
    (hL₀ : 0 ≤ L) (hL : L < 1) :
    ∀ᶠ z : (E × ℝ) × F in 𝓝 ((π₀, 0), σ), ∀ η : E, ‖η‖ ≤ R →
      c ≤ ‖(P' π₀ η).2 - (P' π₀ η).1 • σ‖ → 0 < z.1.2 → z.1.1 ∈ B → z.1.1 + z.1.2 • η ∈ B →
      (P z.1.1).2 = f (P z.1.1).1 → ∀ u : F, ∀ ρ : ℝ, ‖u‖ = 1 → 0 ≤ ρ →
        ‖(P (z.1.1 + z.1.2 • η)).2 - f (P (z.1.1 + z.1.2 • η)).1 - ρ • u‖ ≤ L * ρ →
          0 < ⟪u, (P' (z.1.1 + z.1.2 • η) η).2 - (P' (z.1.1 + z.1.2 • η) η).1 • z.2⟫ := by
  set A := ‖P' π₀‖ * R + 1
  have hA : 1 ≤ A := le_add_of_nonneg_left (by positivity)
  set N := 2 + A + ‖σ‖
  have hN : 1 ≤ N := by linarith [norm_nonneg σ]
  -- all errors are below `ε N`
  set ε := min 1 ((1 - L) * c / (32 * N))
  have hε : 0 < ε := lt_min one_pos (div_pos (mul_pos (sub_pos.2 hL) hc) (by positivity))
  have hεN : 32 * (N * ε) ≤ (1 - L) * c := by
    have := (le_div_iff₀ (by positivity)).1 (min_le_right (1 : ℝ) ((1 - L) * c / (32 * N)))
    linarith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1
    (hP'.preimage_mem_nhdsWithin (show Metric.ball (P' π₀) (ε / R) ∈ 𝓝 (P' π₀) from
      Metric.ball_mem_nhds (α := E →L[ℝ] ℝ × F) (P' π₀) (div_pos hε hR)))
  have hS : ∀ p ∈ B ∩ Metric.ball π₀ r, ‖P' p - P' π₀‖ ≤ ε / R := fun p hp =>
    (dist_eq_norm (P' p) (P' π₀)).symm.trans_le (Metric.mem_ball.1 (hball ⟨hp.2, hp.1⟩)).le
  -- the graph moves along `σ` near the point
  have hfst : ContinuousWithinAt (fun p => (P p).1) B π₀ :=
    continuous_fst.continuousAt.comp_continuousWithinAt (hP π₀ hπ₀).continuousWithinAt
  obtain ⟨r', hr', hgraph'⟩ : ∃ r' > 0, ∀ p ∈ B ∩ Metric.ball π₀ r', ∀ p' ∈ B ∩ Metric.ball π₀ r',
      ‖f (P p).1 - f (P p').1 - ((P p).1 - (P p').1) • σ‖ ≤ ε * |(P p).1 - (P p').1| := by
    obtain ⟨s, hs, hs'⟩ := Metric.eventually_nhds_iff.1 (hf.hasStrictFDerivAt.isLittleO.def hε)
    obtain ⟨r', hr', hr's⟩ := Metric.continuousWithinAt_iff.1 hfst s hs
    refine ⟨r', hr', fun p hp p' hp' => ?_⟩
    have := hs' (y := ((P p).1, (P p').1)) (max_lt (hr's hp.1 hp.2) (hr's hp'.1 hp'.2))
    simpa [Real.norm_eq_abs] using this
  set s := min r r'
  have hs : 0 < s := lt_min hr hr'
  filter_upwards [prod_mem_nhds (prod_mem_nhds (Metric.ball_mem_nhds π₀ (half_pos hs))
    (Metric.ball_mem_nhds (0 : ℝ) (show 0 < s / (2 * R) by positivity)))
    (Metric.ball_mem_nhds σ hε)] with ⟨⟨π, l⟩, m⟩ ⟨⟨hπ, hl⟩, hm⟩ η hη hηc hl0 hπB hyB hgraph u ρ
      hu hρ hv
  simp only at hπ hl hm hl0 hπB hyB hgraph hv ⊢
  set y := π + l • η
  rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hl0.le] at hl
  rw [Metric.mem_ball, dist_eq_norm] at hm
  have hy : y ∈ Metric.ball π₀ s := by
    have h1 : ‖l • η‖ ≤ l * R := by
      rw [norm_smul, Real.norm_of_nonneg hl0.le]
      exact mul_le_mul_of_nonneg_left hη hl0.le
    have h2 : l * R < s / 2 := by
      have := mul_lt_mul_of_pos_right hl hR
      rwa [show s / (2 * R) * R = s / 2 by field_simp] at this
    rw [Metric.mem_ball, dist_eq_norm] at hπ ⊢
    rw [show y - π₀ = π - π₀ + l • η by simp only [y]; abel]
    linarith [norm_add_le (π - π₀) (l • η)]
  have hπs : π ∈ Metric.ball π₀ s := Metric.ball_subset_ball (by linarith) hπ
  set a := P' π₀ η
  set d := P' y η
  set e := l⁻¹ • (P y - P π)
  have hd : ‖d - a‖ ≤ ε := by
    rw [show d - a = (P' y - P' π₀) η from rfl]
    refine ((P' y - P' π₀).le_opNorm η).trans ((mul_le_mul (hS y ⟨hyB,
      Metric.ball_subset_ball (min_le_left _ _) hy⟩) hη (norm_nonneg _)
      (by positivity)).trans_eq ?_)
    field_simp
  have he : ‖e - a‖ ≤ ε := by
    have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun p hp => (hP p hp.1).mono inter_subset_left) hS (hB.inter (convex_ball _ _))
      ⟨hπB, Metric.ball_subset_ball (min_le_left _ _) hπs⟩
      ⟨hyB, Metric.ball_subset_ball (min_le_left _ _) hy⟩
    rw [show y - π = l • η by simp [y], map_smul, norm_smul, Real.norm_of_nonneg hl0.le] at h
    rw [show e - a = l⁻¹ • (P y - P π - l • a) by simp only [e]; rw [smul_sub _ (P y - P π),
        inv_smul_smul₀ hl0.ne'], norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hl0.le),
      inv_mul_le_iff₀ hl0]
    refine h.trans ?_
    calc ε / R * (l * ‖η‖) ≤ ε / R * (l * R) := by gcongr
      _ = l * ε := by field_simp
  set w := l⁻¹ • (f (P y).1 - f (P π).1)
  have hw : ‖w - e.1 • σ‖ ≤ ε * |e.1| := by
    have := hgraph' y ⟨hyB, Metric.ball_subset_ball (min_le_right _ _) hy⟩ π
      ⟨hπB, Metric.ball_subset_ball (min_le_right _ _) hπs⟩
    rw [show w - e.1 • σ = l⁻¹ • (f (P y).1 - f (P π).1 - ((P y).1 - (P π).1) • σ) by
      simp only [w, e, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, ← mul_sub, mul_smul, smul_sub],
      norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hl0.le), inv_mul_le_iff₀ hl0]
    refine this.trans_eq ?_
    simp only [e, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hl0]
    field_simp
  have hd' := max_le_iff.1 ((Prod.norm_def (d - a)).symm.trans_le hd)
  have he' := max_le_iff.1 ((Prod.norm_def (e - a)).symm.trans_le he)
  simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] at hd' he'
  have ha1 : |a.1| ≤ ‖P' π₀‖ * R := by
    refine (norm_fst_le a).trans (((P' π₀).le_opNorm η).trans ?_)
    exact mul_le_mul_of_nonneg_left hη (norm_nonneg _)
  have he1 : |e.1| ≤ A := by
    have := abs_add_le (e.1 - a.1) a.1
    rw [sub_add_cancel] at this
    linarith [he'.1, min_le_left (1 : ℝ) ((1 - L) * c / (32 * N))]
  have hd1 : |d.1| ≤ A := by
    have := abs_add_le (d.1 - a.1) a.1
    rw [sub_add_cancel] at this
    linarith [hd'.1, min_le_left (1 : ℝ) ((1 - L) * c / (32 * N))]
  -- the offset and the corrected derivative are both near the transverse part of `a`
  have hva : ‖(e.2 - w) - (a.2 - a.1 • σ)‖ ≤ N * ε := by
    rw [show (e.2 - w) - (a.2 - a.1 • σ) = (e.2 - a.2) - (w - e.1 • σ) - (e.1 - a.1) • σ by module]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [he'.2, hw, mul_le_mul_of_nonneg_left he1 hε.le,
      mul_le_mul_of_nonneg_right he'.1 (norm_nonneg σ)]
  have hda : ‖(d.2 - d.1 • m) - (a.2 - a.1 • σ)‖ ≤ N * ε := by
    rw [show (d.2 - d.1 • m) - (a.2 - a.1 • σ) = (d.2 - a.2) - d.1 • (m - σ) - (d.1 - a.1) • σ
      by module]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [hd'.2, mul_le_mul hd1 hm.le (norm_nonneg _) (le_trans zero_le_one hA),
      mul_le_mul_of_nonneg_right hd'.1 (norm_nonneg σ)]
  refine inner_pos_of_near_cone (ρ := ρ / l) (c := c / 2) (δ := 2 * (N * ε)) hL₀ (by positivity)
    hu (v := e.2 - w) ?_ ?_ ?_ ?_ hL
  · rw [show e.2 - w - (ρ / l) • u = l⁻¹ • ((P y).2 - f (P y).1 - ρ • u) by
      simp only [e, w, Prod.smul_snd, Prod.snd_sub, hgraph, div_eq_inv_mul, mul_smul]; module,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hl0.le), inv_mul_le_iff₀ hl0]
    exact hv.trans_eq (by field_simp)
  · rw [show e.2 - w - (d.2 - d.1 • m) = (e.2 - w - (a.2 - a.1 • σ)) -
      (d.2 - d.1 • m - (a.2 - a.1 • σ)) by abel]
    linarith [norm_sub_le (e.2 - w - (a.2 - a.1 • σ)) (d.2 - d.1 • m - (a.2 - a.1 • σ))]
  · have := norm_sub_norm_le (a.2 - a.1 • σ) (e.2 - w)
    rw [norm_sub_rev] at hva
    nlinarith [mul_nonneg hL₀ hc.le]
  · nlinarith [mul_pos (sub_pos.2 hL) hc, mul_nonneg (mul_nonneg hL₀ hε.le)
      (hN.trans' zero_le_one)]

end Canon

end
