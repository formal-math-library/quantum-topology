import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Core
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.VisualMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The mean value property of the Poisson kernel

The Poisson kernel of an ideal point, averaged over a hyperbolic ball, takes its value at the
centre.

## Main results

* `Canon.UpperHalfSpace3.setIntegral_poisson_closedBall`
-/

noncomputable section

open MeasureTheory Set

namespace Canon.UpperHalfSpace3

/-- Over a ball about `(0, 1)` the kernel integrates to the volume of the ball. -/
theorem setIntegral_poisson_closedBall_default (r : ℝ) (θ : IdealSphere) :
    ∫ y in Metric.closedBall default r, poisson y θ ∂hyperbolicMeasure =
      (hyperbolicMeasure (Metric.closedBall default r)).toReal := by
  set B := Metric.closedBall (default : UpperHalfSpace3) r
  have hB : IsCompact B := isCompact_closedBall _ _
  have : IsFiniteMeasureOnCompacts hyperbolicMeasure :=
    ⟨fun K hK => (hyperbolicMeasure_ne_top_of_isCompact hK).lt_top⟩
  have : IsFiniteMeasure (hyperbolicMeasure.restrict B) :=
    isFiniteMeasure_restrict.2 hB.measure_lt_top.ne
  have hrot : ∀ η, ∫ y in B, poisson y η ∂hyperbolicMeasure =
      ∫ y in B, poisson y θ ∂hyperbolicMeasure := fun η => by
    obtain ⟨e, he, heη⟩ := IdealSphere.exists_smul_eq θ η
    have hpre : e ⁻¹' B = B := by
      ext y
      conv_lhs => rw [mem_preimage, Metric.mem_closedBall, ← he, e.isometry.dist_eq]
      rfl
    have hi : e⁻¹ default = default := by
      conv_lhs => rw [← he]
      exact IsometryEquiv.inv_apply_self _ _
    rw [← (measurePreserving_isometryEquiv e).setIntegral_preimage_emb
      e.toHomeomorph.measurableEmbedding, hpre, ← heη]
    simp_rw [poisson_smul_smul, hi, poisson_default, div_one]
  have hint : Integrable (fun z : UpperHalfSpace3 × IdealSphere => poisson z.1 z.2)
      ((hyperbolicMeasure.restrict B).prod visualMeasure) := by
    obtain ⟨C, hC⟩ := (hB.prod isCompact_univ).exists_bound_of_continuousOn
      continuous_poisson.continuousOn
    refine Integrable.of_bound continuous_poisson.aestronglyMeasurable C ?_
    refine (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hB.measurableSet)).mono
      fun z hz => hC z ⟨hz, mem_univ _⟩
  calc ∫ y in B, poisson y θ ∂hyperbolicMeasure
      = ∫ η, (∫ y in B, poisson y η ∂hyperbolicMeasure) ∂visualMeasure := by
        simp_rw [hrot, integral_const, probReal_univ, one_smul]
    _ = ∫ y in B, (∫ η, poisson y η ∂visualMeasure) ∂hyperbolicMeasure :=
        (integral_integral_swap hint).symm
    _ = ∫ _ in B, (1 : ℝ) ∂hyperbolicMeasure := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        change ∫ η, poisson y η ∂visualMeasure = 1
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun η => (poisson_pos y η).le)
          (continuous_poisson.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable,
          lintegral_poisson, ENNReal.toReal_one]
    _ = (hyperbolicMeasure B).toReal := by
        simp [measureReal_def]

/-- The kernel of an ideal point has the mean value property on every ball. -/
theorem setIntegral_poisson_closedBall (p : UpperHalfSpace3) (r : ℝ) (θ : IdealSphere) :
    ∫ y in Metric.closedBall p r, poisson y θ ∂hyperbolicMeasure =
      (hyperbolicMeasure (Metric.closedBall p r)).toReal * poisson p θ := by
  obtain ⟨g, hg⟩ := exists_smul_eq_default p
  set e := (toIsometryEquiv g)⁻¹
  have he : e default = p := by
    rw [← hg]
    exact IsometryEquiv.inv_apply_self (toIsometryEquiv g) p
  obtain ⟨η, rfl⟩ : ∃ η, e • η = θ := ⟨e⁻¹ • θ, smul_inv_smul _ _⟩
  have hpre : e ⁻¹' Metric.closedBall p r = Metric.closedBall default r := by
    ext y
    rw [mem_preimage, Metric.mem_closedBall, Metric.mem_closedBall, ← he, e.isometry.dist_eq]
  have hmp := measurePreserving_isometryEquiv e
  rw [← hmp.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding,
    ← hmp.measure_preimage measurableSet_closedBall.nullMeasurableSet, hpre]
  simp_rw [poisson_smul_smul]
  rw [integral_div, setIntegral_poisson_closedBall_default, ← he, poisson_smul_smul,
    poisson_default]
  ring

end Canon.UpperHalfSpace3

end
