/-
Normalised metrics on three-manifolds.
-/
import Canon.Lemmas.Published5.HalfVolume
import Canon.Lemmas.Published5.ScalarCurvature
import Canon.Lemmas.Published5.SectionalCurvatures
import Canon.Lemmas.Riemannian.HamiltonIvey.Normalisation
import Canon.Lemmas.Riemannian.ScaleMetric
import Canon.Published5.RicciSurgery.Normalised

/-!
# Normalised metrics

* `Published5.abs_scalarCurvature_le_six`: the scalar curvature of a normalised metric is between
  `-6` and `6`.
* `Published5.exists_forall_isNormalised`: the large multiples of a metric on a closed
  three-manifold are normalised.
-/

open scoped Manifold ContDiff
open MeasureTheory Riemannian Set

namespace Published5

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]

/-- The scalar curvature of a normalised metric is between `-6` and `6`. -/
theorem abs_scalarCurvature_le_six {g : RicciSurgery.RiemannianMetric 3 M}
    (h : RicciSurgery.IsNormalised g) (x : M) : |RicciSurgery.scalarCurvature g x| ≤ 6 := by
  have hm := isMetricOn_chartMetric g (chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) x)
  have hy := (chartAt (EuclideanSpace ℝ (Fin 3)) x).map_source (mem_chart_source _ x)
  obtain ⟨b, hb⟩ := hm.exists_orthogonal_basis (chartAt (EuclideanSpace ℝ (Fin 3)) x x)
  rw [RicciSurgery.scalarCurvature, sum_inv_gram_mul_ricciTensor]
  refine (congrArg abs (scal_eq_sum_sectionalCurvature hm hy b hb)).trans_le ?_
  calc _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, if i = j then (0 : ℝ) else 1 :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    _ = 6 := by simp [Fin.sum_univ_three]; norm_num
  split_ifs with hij
  · rw [abs_zero]
  · refine abs_le.2 (h.subset_Icc x ⟨b i, b j, LinearIndependent.pair_iff.2 fun s t hst =>
      ⟨?_, ?_⟩, rfl⟩)
    · simpa [hij, Ne.symm hij] using congrArg (b.coord i) hst
    · simpa [hij, Ne.symm hij] using congrArg (b.coord j) hst

variable [T2Space M] [CompactSpace M]

/-- The large multiples of a metric on a closed three-manifold are normalised. -/
theorem exists_forall_isNormalised (g : RicciSurgery.RiemannianMetric 3 M) :
    ∃ C > 0, ∀ c, C ≤ c → RicciSurgery.IsNormalised (scaleMetric g c) := by
  obtain ⟨C, hC, h1⟩ := HamiltonIvey.exists_curvatureNorm_scaleMetric_le_one g
  obtain ⟨r, hr, h2⟩ := exists_half_volume_le g
  refine ⟨max C (r ^ 2)⁻¹, lt_max_of_lt_left hC, fun c hc => ⟨fun x κ hκ => ?_, fun x => ?_⟩⟩
  · obtain ⟨v, w, hvw, rfl⟩ := hκ
    exact abs_le.1 ((Real.abs_le_sqrt (sq_sectionalCurvature_le
      (isMetricOn_chartMetric _ (chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) x))
        ((chartAt (EuclideanSpace ℝ (Fin 3)) x).map_source (mem_chart_source _ x)) hvw)).trans
      (h1 c ((le_max_left _ _).trans hc) x))
  · have hc0 : 0 < c := (lt_max_of_lt_left hC).trans_le hc
    have hs : 0 < √c := Real.sqrt_pos.2 hc0
    have hr' : (√c)⁻¹ ≤ r := by
      rw [inv_le_comm₀ hs hr]
      refine Real.le_sqrt_of_sq_le ?_
      rw [inv_pow]
      exact (le_max_right _ _).trans hc
    have h3 := ball_scaleMetric (g := g) hc0 x (√c)⁻¹
    rw [mul_inv_cancel₀ hs.ne'] at h3
    rw [h3, volumeMeasure_scaleMetric hc0, Measure.smul_apply, smul_eq_mul]
    refine le_of_eq_of_le ?_ (mul_le_mul_right (h2 x _ ⟨inv_pos.2 hs, hr'⟩) _)
    rw [Measure.addHaar_ball_of_pos volume _ (inv_pos.2 hs), finrank_euclideanSpace_fin,
      ← mul_div_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
      mul_inv_cancel₀ hs.ne', one_pow, ENNReal.ofReal_one, one_mul]

end Published5
