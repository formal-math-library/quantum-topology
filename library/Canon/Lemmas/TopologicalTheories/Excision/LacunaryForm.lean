/-
A lacunary series as a form on the four-torus.
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Canon.Lemmas.TopologicalTheories.Excision.FourTorusForms
import Canon.Lemmas.TopologicalTheories.Excision.Lacunary

/-!
# A lacunary series on the four-torus

The partial sums of a lacunary series, as functions of the first coordinate, give smooth periodic
quadruples which converge in square mean with finitely many derivatives.

## Main definitions

* `FarTopology.Excision.FourTorus.firstComponent`: a function of the first coordinate as the first
  component of a quadruple.

## Main results

* `FarTopology.Excision.FourTorus.tendsto_lintegral_partialSum`: convergence in square mean.
-/

noncomputable section

namespace FarTopology.Excision.FourTorus

open scoped ContDiff Topology
open Set Filter MeasureTheory InstantonWeb
open EllipticTorus (IsSmoothPeriodic)

/-- **The partial sums converge in square mean over compact sets** with their derivatives of lower
order than `a`. -/
theorem tendsto_lintegral_partialSum {a j : ℕ} (h : j < a) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (T : ℝ →L[ℝ] F) {C : Set (Coord 4)} (hC : IsCompact C) :
    Tendsto (fun n : ℕ × ℕ => ∫⁻ z in C, ‖iteratedFDeriv ℝ j
      (fun z : Coord 4 => T (partialSum a n.1 (z 0)) - T (partialSum a n.2 (z 0))) z‖ₑ ^ 2) atTop
        (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun b hb => ?_
  obtain ⟨δ, hδ, hδb⟩ : ∃ δ > (0 : ℝ), ENNReal.ofReal δ ^ 2 * volume C ≤ b := by
    have h1 : Tendsto (fun δ : ℝ => ENNReal.ofReal δ ^ 2 * volume C) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Continuous fun δ : ℝ => ENNReal.ofReal δ ^ 2 * volume C :=
        (ENNReal.continuous_mul_const hC.measure_lt_top.ne).comp
          ((ENNReal.continuous_pow 2).comp ENNReal.continuous_ofReal)
      simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨δ, h2, h3⟩ := ((ENNReal.tendsto_nhds_zero.1 h1 b hb).and self_mem_nhdsWithin).exists
    exact ⟨δ, h3, h2⟩
  have hj : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  filter_upwards [eventually_iteratedDeriv_partialSum_sub h (δ := δ / (‖T‖ + 1))
    (by positivity)] with n hn
  refine (setLIntegral_mono' hC.measurableSet fun z _ => ?_).trans
    ((setLIntegral_const C (ENNReal.ofReal δ ^ 2)).trans_le hδb)
  set D : ℝ → ℝ := fun t => partialSum a n.1 t - partialSum a n.2 t
  have hD : ContDiff ℝ ∞ D := (contDiff_partialSum a _).sub (contDiff_partialSum a _)
  have he : (fun z : Coord 4 => T (partialSum a n.1 (z 0)) - T (partialSum a n.2 (z 0))) =
      T ∘ (D ∘ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) := funext fun z => (T.map_sub _ _).symm
  rw [← ofReal_norm, he]
  refine pow_le_pow_left' (ENNReal.ofReal_le_ofReal ((T.norm_iteratedFDeriv_comp_left (hD.comp
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).contDiffAt hj).trans ?_)) 2
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ (hD.of_le hj) z le_rfl]
  have h2 : ‖iteratedFDeriv ℝ j D (z 0)‖ ≤ δ / (‖T‖ + 1) := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hn (z 0)
  calc ‖T‖ * ‖(iteratedFDeriv ℝ j D (z 0)).compContinuousLinearMap fun _ =>
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)‖
      ≤ ‖T‖ * (δ / (‖T‖ + 1)) := by
        gcongr
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
          ((mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
            fun _ _ => ?_)).trans h2)
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
          simpa using PiLp.norm_apply_le z 0
    _ ≤ δ := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg T]

/-- The values of the quadruple `(s, 0, 0, 0)`. -/
def firstMap : ℝ →L[ℝ] (Fin 4 → Fin 3 → ℝ) := ContinuousLinearMap.toSpanSingleton ℝ (Pi.single 0 1)

/-- The quadruple with the function `s` of the first coordinate in the first component. -/
def firstComponent (s : ℝ → ℝ) : Components := fun μ x => firstMap (s (x 0)) μ

/-- The partial sums give smooth periodic quadruples. -/
theorem isSmoothPeriodic_partialSum (a n : ℕ) :
    IsSmoothPeriodic (firstComponent (partialSum a n)) := by
  refine fun μ => ⟨fun x m => congrFun (congrArg firstMap (Finset.sum_congr rfl fun k _ => ?_)) μ,
    contDiff_pi.1 (firstMap.contDiff.comp
      ((contDiff_partialSum a n).comp (contDiff_apply ℝ ℝ (0 : Fin 4)))) μ⟩
  refine congrArg ((2⁻¹ : ℝ) ^ (a * k) * ·) (Eq.trans (congrArg Real.cos ?_)
    (Real.cos_add_int_mul_two_pi (2 * Real.pi * 2 ^ k * x 0) (2 ^ k * m 0)))
  push_cast [Pi.add_apply]
  ring

/-- They converge at every point. -/
theorem tendsto_firstComponent {a : ℕ} (ha : 0 < a) (μ : Fin 4) (x : Fin 4 → ℝ) :
    Tendsto (fun n => firstComponent (partialSum a n) μ x) atTop
      (𝓝 (firstComponent (lacunary a) μ x)) :=
  tendsto_pi_nhds.1 ((firstMap.continuous.tendsto _).comp
    ((tendstoUniformly_partialSum ha).tendsto_at (x 0))) μ

end FarTopology.Excision.FourTorus

end
