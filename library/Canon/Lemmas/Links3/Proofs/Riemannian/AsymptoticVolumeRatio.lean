import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Compactness.VolumeBound
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.VolumeRatio
import Canon.Published3.Riemannian.AsymptoticVolumeRatio

/-!
# Kappa solutions with asymptotic volume ratio zero

The proofs express that kappa solutions have no volume growth of full order by balls, in the slice
at the time zero, whose volume is arbitrarily small compared with the power of the radius. For
complete metrics of nonnegative curvature this says that the official asymptotic volume ratio is
zero.
-/

open scoped Manifold ContDiff ENNReal
open Bundle Set Filter MeasureTheory

set_option maxSynthPendingDepth 3

namespace Published3.Links

open _root_.Riemannian _root_.Riemannian.KappaSolutions
open Published3.Riemannian (asymptoticVolumeRatio)

variable {n : ℕ}

/-- In a complete metric of nonnegative curvature the asymptotic volume ratio is zero exactly when
some balls about the point have arbitrarily small volume ratio. -/
theorem asymptoticVolumeRatio_eq_zero_iff {M : Type*} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)} (hc : IsComplete g)
    (hg : HasNonnegSectionalCurvature g) (p : M) :
    asymptoticVolumeRatio g p = 0 ↔ ∀ θ : ℝ, 0 < θ → ∃ r > 0,
      _root_.Riemannian.volumeMeasure g (ball g p r) < ENNReal.ofReal (θ * r ^ n) := by
  have e : asymptoticVolumeRatio g p = liminf (fun r : ℝ =>
      _root_.Riemannian.volumeMeasure g (ball g p r) / ENNReal.ofReal (r ^ n)) atTop := by
    obtain rfl := BorelSpace.measurable_eq (α := M)
    rfl
  rw [e]
  refine ⟨fun h θ hθ => ?_, fun h => ?_⟩
  · by_contra! hcon
    refine (ENNReal.ofReal_pos.2 hθ).not_ge (h ▸ le_liminf_of_le (by isBoundedDefault) ?_)
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 (pow_pos hr n)).ne')
      (.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hθ.le]
    exact hcon r hr
  · by_contra hne
    obtain ⟨v, hv0, hv⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (pos_iff_ne_zero.2 hne)
    obtain ⟨R, hR⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf hv)
    obtain ⟨m, hm, hd⟩ := exists_metricSpace g
    let _ : MetricSpace M := m.replaceTopology hm.symm
    obtain ⟨r, hr, hlt⟩ := h v (by exact_mod_cast hv0)
    refine hlt.not_ge (mul_pow_le_volumeMeasure_ball_of_forall_add hc hg hd (abs_nonneg R)
      (fun s hs => ?_) hr)
    have hs' : 0 < s + |R| := by positivity
    have := hR (s + |R|) ((le_abs_self R).trans (le_add_of_nonneg_left hs.le))
    rw [ball_eq_metricBall hd, ENNReal.lt_div_iff_mul_lt
      (.inl (ENNReal.ofReal_pos.2 (pow_pos hs' n)).ne') (.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul v.coe_nonneg] at this
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (this.le.trans (measure_mono Metric.ball_subset_closedBall))
    gcongr
    exact le_add_of_nonneg_right (abs_nonneg R)

/-- **Asymptotic volume ratio.** The kappa solutions of dimension `n` with constant `κ` have zero
volume ratio in the sense of the proofs exactly when the official asymptotic volume ratio of the
slice at the time zero of every such solution is zero, at every point. -/
theorem hasZeroVolumeRatio_iff {κ : ℝ} :
    HasZeroVolumeRatio n κ ↔ ∀ (H : Type) [TopologicalSpace H] [T2Space H] [ConnectedSpace H]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) H] [IsManifold (𝓡 n) ∞ H]
      [MeasurableSpace H] [BorelSpace H]
      (h : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : H => TangentSpace (𝓡 n) x)), IsKappaSolution κ h →
      ∀ p : H, asymptoticVolumeRatio (h 0) p = 0 := by
  refine ⟨fun H => ?_, fun H => ?_⟩ <;> intro X _ _ _ _ _ _ _ h hh p
  · exact (asymptoticVolumeRatio_eq_zero_iff (hh.isComplete 0 le_rfl) (hh.nonneg 0 le_rfl) p).2
      (H X h hh p)
  · exact (asymptoticVolumeRatio_eq_zero_iff (hh.isComplete 0 le_rfl) (hh.nonneg 0 le_rfl) p).1
      (H X h hh p)

end Published3.Links
