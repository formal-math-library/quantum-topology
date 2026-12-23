/-
The energy of solutions with a large perturbation, by a one-form.
-/
import Canon.Lemmas.SeibergWitten.LargeField.CurvatureBounds
import Canon.Lemmas.SeibergWitten.LargeField.MeanEnergy
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.LargeField.FormEnergy.Basic
import Canon.Lemmas.SeibergWitten.LargeField.MeanEnergy.AbsStarCurvatureLe

/-!
# The energy by a one-form

Let `l` be a one-form on a closed three-manifold that is `-1` on the unit field `v`.  For solutions
with the perturbation `r v` the integral of the curvature against `l` is the energy, up to bounded
terms: it bounds the integrals of the length of the curvature and of `|∇ φ|²`.

## Main results

* `SeibergWitten.LargeField.IsStableField.eventually_hasFrameBounds`: all smooth frames of a closed
  manifold are bounded.
* `SeibergWitten.LargeField.exists_integral_le_of_dotProduct_eq_neg_one`: the bounds.
-/

open scoped ContDiff Manifold Matrix Quaternion Topology
open Filter Set Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ} {K : ℝ}

/-- The curvature of the connection zero is bounded. -/
theorem HasFrameBounds.abs_starCurvature_zero_le (h : HasFrameBounds he u v K) (y : Y) (k : Fin 3) :
    |starCurvature he u 0 y k| ≤ 6 * K ^ 2 :=
  LargeField.abs_starCurvature_zero_le h.contMDiff_direction h.dotProduct_direction
    (fun i k => h.abs_frameDeriv_direction_le i k y) k

variable [CompactSpace Y] [T2Space Y]

omit [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] [IsManifold (𝓡 3) ∞ Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
/-- Continuous functions on a closed manifold are bounded. -/
theorem eventually_abs_le {f : Y → ℝ} (hf : Continuous f) : ∀ᶠ K in atTop, ∀ y, |f y| ≤ K := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  filter_upwards [eventually_ge_atTop B] with K hK y using (hB y (mem_univ y)).trans hK

omit [T2Space Y] in
/-- Smooth frames and fields on a closed manifold are bounded. -/
theorem IsStableField.eventually_hasFrameBounds (h : IsStableField he v)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) :
    ∀ᶠ K in atTop, HasFrameBounds he u v K := by
  have hd {n : Y → Fin 3 → ℝ} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (i k : Fin 3) :=
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i)
      (contMDiff_pi_space.1 hn k)).continuous
  filter_upwards [eventually_ge_atTop ((frameVolume e).real univ),
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun k =>
      eventually_abs_le (contMDiff_structureFunction he i j k).continuous,
    eventually_all.2 fun i => eventually_all.2 fun k => eventually_abs_le (hd h.smooth i k),
    eventually_all.2 fun i => eventually_all.2 fun k => eventually_abs_le (hd hn i k),
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun k =>
      eventually_all.2 fun l => eventually_ge_atTop
        (∫ y, frameDeriv e i (structureFunction he j k l) y ^ 2 ∂frameVolume e),
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun k =>
      eventually_ge_atTop (∫ y, frameDeriv e i (frameDeriv e j fun z => v z k) y ^ 2
        ∂frameVolume e)] with K h1 h2 h3 h4 h5 h6
  exact { h with
    contMDiff_direction := hn
    dotProduct_direction := hn1
    volume_le := h1
    abs_structureFunction_le := h2
    abs_frameDeriv_le := h3
    abs_frameDeriv_direction_le := h4
    integral_structureFunction_le := h5
    integral_frameDeriv_le := h6 }

/-- **The energy bounds the integrals** of the curvature and of the gradient of a solution, if `l`
is `-1` on the field. -/
theorem exists_integral_le_of_dotProduct_eq_neg_one (K : ℝ) :
    ∃ C > 0, ∀ (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (u : (x : Y) → TangentSpace (𝓡 3) x) (v l : Y → Fin 3 → ℝ), HasFrameBounds he u v K →
        ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l → (∀ y, l y ⬝ᵥ v y = -1) → (∀ y k, |l y k| ≤ K) →
        ∀ r ≥ C, ∀ x, IsPath he u v 0 r (fun _ => x) → (∀ y, ‖x.2 y‖ ^ 2 ≤ 2) →
          let I := ∫ y, l y ⬝ᵥ (starCurvature he u x.1 y - starCurvature he u 0 y) ∂frameVolume e
          1 ≤ I + C ∧ -∫ y, v y ⬝ᵥ starCurvature he u x.1 y ∂frameVolume e ≤ C * (I + C) ∧
            ∫ y, ∑ k, |starCurvature he u x.1 y k| ∂frameVolume e ≤ C * (I + C) ∧
            ∫ y, gradientNorm he u (fun _ => x.1) (fun _ => x.2) 0 y ^ 2 ∂frameVolume e ≤
              C * (I + C) := by
  obtain ⟨C, hC⟩ := exists_integral_le_of_energy_le (Y := Y) K
  refine ⟨1 + |C| * (1 + |K|) + 18 * |K| ^ 4, by positivity,
    fun e he u v l h hl hlv hlK r hr x hx hx2 => ?_⟩
  have := isFiniteMeasure_frameVolume he
  have hK : 0 ≤ K := measureReal_nonneg.trans h.volume_le
  rw [abs_of_nonneg hK] at hr ⊢
  set B := 1 + |C| * (1 + K) + 18 * K ^ 4 with hB
  have hC0 := abs_nonneg C
  have hCK : 0 ≤ K * |C| := by positivity
  have hK4 : 0 ≤ K ^ 4 := by positivity
  have hrC : C ≤ r := by linarith [le_abs_self C]
  have hi {f : Y → ℝ} (hf : Continuous f) := integrable_frameVolume he hf
  have hF (z : MonopoleFloer.Field Y) (hz : IsSmoothField z) (k : Fin 3) :
      Continuous fun y => starCurvature he u z.1 y k :=
    ((isSmoothFunctionFamily_starCurvature (he := he) h.contMDiff_direction
      (isSmoothFunctionFamily_const hz.1) k).contMDiff 0).continuous
  have hF1 := hF x (isPath_const_iff.1 hx).1
  have hF0 := hF 0 ⟨contMDiff_const, contMDiff_const⟩
  have hl' (k : Fin 3) : Continuous fun y => l y k := (contMDiff_pi_space.1 hl k).continuous
  have i2 : Integrable (fun y => ∑ k, |starCurvature he u x.1 y k|) (frameVolume e) :=
    hi (continuous_finsetSum _ fun k _ => (hF1 k).abs)
  have hIJ : ∫ y, l y ⬝ᵥ (starCurvature he u x.1 y - starCurvature he u 0 y) ∂frameVolume e =
      ∫ y, l y ⬝ᵥ starCurvature he u x.1 y ∂frameVolume e -
        ∫ y, l y ⬝ᵥ starCurvature he u 0 y ∂frameVolume e := by
    simp only [dotProduct_sub]
    exact integral_sub (hi (continuous_finsetSum _ fun k _ => (hl' k).mul (hF1 k)))
      (hi (continuous_finsetSum _ fun k _ => (hl' k).mul (hF0 k)))
  set I := ∫ y, l y ⬝ᵥ (starCurvature he u x.1 y - starCurvature he u 0 y) ∂frameVolume e
  set J := ∫ y, l y ⬝ᵥ starCurvature he u x.1 y ∂frameVolume e with hJ
  set E := max J 0
  obtain ⟨g1, g2⟩ := hC e he u v (-l) h hl.neg
    (fun y => ⟨by simp [hlv], fun k => by simpa using hlK y k⟩) r hrC x hx hx2 E
      (le_max_right _ _) (by simp [integral_neg, E, ← hJ])
  have hE0 : 0 ≤ E := le_max_right _ _
  have h1 : -(K * |C|) ≤ J ∨ 0 ≤ J := by
    refine or_iff_not_imp_right.2 fun h0 => ?_
    have hE : E = 0 := max_eq_right (not_le.1 h0).le
    rw [hE] at g2
    have h1 := norm_integral_le_of_norm_le (f := fun y => l y ⬝ᵥ starCurvature he u x.1 y)
      (i2.const_mul K) (ae_of_all _ fun y => (norm_sum_le_of_le (s := Finset.univ)
        (f := fun k => l y k * starCurvature he u x.1 y k) fun k _ => (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (hlK y k) (norm_nonneg _))).trans_eq (Finset.mul_sum ..).symm)
    rw [integral_const_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left g2 hK
    have h3 := mul_le_mul_of_nonneg_left (le_abs_self C) hK
    linarith [neg_le_of_abs_le h1]
  have h2 : |∫ y, l y ⬝ᵥ starCurvature he u 0 y ∂frameVolume e| ≤ 18 * K ^ 4 := by
    refine (norm_integral_le_of_norm_le (integrable_const (18 * K ^ 3)) (ae_of_all _ fun y =>
      (norm_sum_le_of_le (s := Finset.univ) (f := fun k => l y k * starCurvature he u 0 y k)
        fun k _ => (norm_mul_le _ _).trans (mul_le_mul (hlK y k) (h.abs_starCurvature_zero_le y k)
          (norm_nonneg _) hK)).trans_eq (by simp; ring))).trans ?_
    rw [integral_const, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_right h.volume_le (by positivity)).trans_eq (by ring)
  have h3 : E + 1 ≤ I + B := by
    have h4 : E ≤ J + K * |C| :=
      max_le (by linarith) (h1.elim (fun h => by linarith) fun h => by linarith)
    linarith [(abs_le.1 h2).2]
  have h4 : C * (E + 1) ≤ B * (I + B) := by
    refine mul_le_mul ?_ h3 (by linarith) (by linarith)
    linarith [le_abs_self C]
  refine ⟨by linarith, (neg_le_abs _).trans (le_trans ?_ (g2.trans h4)), g2.trans h4, g1.trans h4⟩
  exact norm_integral_le_of_norm_le (f := fun y => v y ⬝ᵥ starCurvature he u x.1 y) i2
    (ae_of_all _ fun y => norm_sum_le_of_le _ (f := fun k => v y k * starCurvature he u x.1 y k)
      fun k _ => (norm_mul_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (abs_apply_le_one (h.dotProduct_self y) k)))

end SeibergWitten.LargeField
