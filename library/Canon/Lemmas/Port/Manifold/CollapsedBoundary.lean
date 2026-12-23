import Canon.Lemmas.Port.Manifold.Chart.Degree
import Canon.Lemmas.Port.Manifold.Open.CollarExtension
import Canon.Lemmas.Port.Topology.SingularHomology.OpenManifoldTop
import Canon.Lemmas.Port.Topology.SingularHomology.RationalBetti
import Canon.Lemmas.Port.Manifold.FundamentalClass
import Canon.Lemmas.Port.Notions.Manifold.FundamentalClass
import Canon.Lemmas.Port.Notions.Manifold.TopologicalOrientation
import Canon.Lemmas.Port.Manifold.Hurewicz
import Canon.Lemmas.Port.Manifold.Interior.Connected
import Canon.Lemmas.Port.Manifold.Orientation.Puncture
import Canon.Lemmas.Port.Manifold.Surface.Capped
import Canon.Lemmas.Port.Manifold.SurfaceComplexity.Basic
import Canon.Lemmas.Port.Topology.SingularHomology.MayerVietoris
import Canon.Lemmas.Port.Topology.SingularHomology.Sphere
import Canon.Lemmas.Port.Notions.Manifold.Surface

/-!
# Collapsing the boundary circle of a surface

A collar makes the neighbourhood of the collapsed circle a disc, so the quotient is a closed
surface. It has non-zero second homology while the punctured surface has none, so a multiple of
the small circle around the new point bounds in the punctured surface. As the first homology of
the latter has no torsion, the circle bounds, and first homology does not change.

## Main results

* `Port.IsSurfaceOfType.collapse_boundary`
-/

noncomputable section

open Set Function Filter Topology Metric

namespace Port

variable {A Q : Type} [TopologicalSpace A] [TopologicalSpace Q]

/-- The punctured disc is equivalent to the circle. -/
theorem nonempty_homotopyEquiv_punctured_ball :
    Nonempty (ContinuousMap.HomotopyEquiv ↥(ball (0 : ℂ) 1 \ {0}) (sphere (0 : ℂ) 1)) := by
  have h0 : ∀ w : ↥(ball (0 : ℂ) 1 \ {0}), (0 : ℝ) < ‖(w : ℂ)‖ := fun w => norm_pos_iff.2 w.2.2
  have hunit : ∀ w : ↥(ball (0 : ℂ) 1 \ {0}), ‖(‖(w : ℂ)‖⁻¹ : ℝ) • (w : ℂ)‖ = 1 := fun w => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (h0 w).ne']
  let toS : C(↥(ball (0 : ℂ) 1 \ {0}), sphere (0 : ℂ) 1) :=
    ⟨fun w => ⟨(‖(w : ℂ)‖⁻¹ : ℝ) • (w : ℂ), mem_sphere_zero_iff_norm.2 (hunit w)⟩,
      (((continuous_norm.comp continuous_subtype_val).inv₀ fun w => (h0 w).ne').smul
        continuous_subtype_val).subtype_mk _⟩
  let ofS : C(sphere (0 : ℂ) 1, ↥(ball (0 : ℂ) 1 \ {0})) :=
    ⟨fun u => ⟨(2⁻¹ : ℝ) • (u : ℂ), by
      constructor
      · simp; norm_num
      · simpa using ne_of_mem_sphere u.2 one_ne_zero⟩, by fun_prop⟩
  refine ⟨⟨toS, ofS, ⟨?_⟩, ?_⟩⟩
  · have key : ∀ (s : unitInterval) (w : ↥(ball (0 : ℂ) 1 \ {0})),
        ((1 - (s : ℝ)) * 2⁻¹ + s * ‖(w : ℂ)‖) • ((‖(w : ℂ)‖⁻¹ : ℝ) • (w : ℂ)) ∈
          ball (0 : ℂ) 1 \ {0} := fun s w => by
      have hw := mem_ball_zero_iff.1 w.2.1
      have hpos : 0 < (1 - (s : ℝ)) * 2⁻¹ + s * ‖(w : ℂ)‖ := by
        rcases s.2.2.lt_or_eq with h | h
        · have := mul_nonneg s.2.1 (h0 w).le
          nlinarith
        · simp [h, h0 w]
      refine ⟨mem_ball_zero_iff.2 ?_, fun h => ?_⟩
      · rw [norm_smul, hunit, Real.norm_of_nonneg hpos.le, mul_one]
        rcases s.2.1.lt_or_eq with h | h
        · nlinarith [mul_lt_mul_of_pos_left hw h, s.2.2]
        · rw [← h]; norm_num
      · have := congrArg norm (mem_singleton_iff.1 h)
        rw [norm_smul, hunit, Real.norm_of_nonneg hpos.le, mul_one, norm_zero] at this
        linarith
    exact
      { toFun := fun p => ⟨_, key p.1 p.2⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.smul
            (Continuous.add (by fun_prop)
              (Continuous.mul (by fun_prop)
                (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)))) ?_) _
          exact (((continuous_norm.comp continuous_subtype_val).inv₀ fun w => (h0 w).ne').smul
            continuous_subtype_val).comp continuous_snd
        map_zero_left := fun w => Subtype.ext (by simp [toS, ofS])
        map_one_left := fun w => Subtype.ext (by simp [(h0 w).ne']) }
  · have e : toS.comp ofS = ContinuousMap.id _ := ContinuousMap.ext fun u => Subtype.ext (by
      simp [toS, ofS])
    rw [e]

end Port

end
