/-
Smooth compactly supported approximations of bounded coefficients on the plane.
-/
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Smoothing of bounded coefficients

For an essentially bounded `g : ℂ → ℂ` the function `mollifyCutoff n g` is the product of a cutoff
of radius `n + 2` with the convolution of `g` and a bump of radius `2 / (n + 2)`. It is smooth with
compact support, has no larger bound than `g`, tends to `g` almost everywhere, and depends linearly
and continuously on `g` in `L^∞`, so that it is holomorphic in every parameter in which `g` is.

## Main definitions

* `MeasurableRiemann.mollifyCutoff`: the approximants.
* `MeasurableRiemann.mollifyEval`: their values, as continuous linear forms on `L^∞`.
-/

open Complex ContinuousLinearMap Filter Function MeasureTheory Metric Set Topology
open scoped Convolution ContDiff

noncomputable section

namespace MeasurableRiemann

/-- The bump of radius `2 / (n + 2)` used for smoothing. -/
def smoothingBump (n : ℕ) : ContDiffBump (0 : ℂ) where
  rIn := 1 / (n + 2)
  rOut := 2 / (n + 2)
  rIn_pos := by positivity
  rIn_lt_rOut := div_lt_div_of_pos_right one_lt_two (by positivity)

/-- The cutoff equal to `1` on the disc of radius `n + 1`. -/
def cutoffBump (n : ℕ) : ContDiffBump (0 : ℂ) where
  rIn := n + 1
  rOut := n + 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

/-- The smoothed and truncated function. -/
def mollifyCutoff (n : ℕ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  (cutoffBump n z : ℂ) * ((smoothingBump n).normed volume ⋆[lsmul ℝ ℝ, volume] g) z

variable {g g' : ℂ → ℂ} {k : ℝ}

/-- An essentially bounded function is locally integrable. -/
theorem locallyIntegrable_of_ae_bound (hg : AEStronglyMeasurable g volume)
    (hk : ∀ᵐ z, ‖g z‖ ≤ k) : LocallyIntegrable g volume :=
  (memLp_top_of_bound hg k hk).locallyIntegrable le_top

/-- The convolution defining the approximant exists. -/
theorem integrable_smoothing (hg : LocallyIntegrable g volume) (n : ℕ) (z : ℂ) :
    Integrable fun t => (smoothingBump n).normed volume t • g (z - t) :=
  (smoothingBump n).hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
    (smoothingBump n).continuous_normed hg z

/-- The approximants are smooth. -/
theorem contDiff_mollifyCutoff (hg : LocallyIntegrable g volume) (n : ℕ) :
    ContDiff ℝ ∞ (mollifyCutoff n g) :=
  (ofRealCLM.contDiff.comp (cutoffBump n).contDiff).mul
    ((smoothingBump n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (smoothingBump n).contDiff_normed hg)

/-- The approximants vanish outside the disc of radius `n + 2`. -/
theorem mollifyCutoff_eq_zero {n : ℕ} {z : ℂ} (hz : (n : ℝ) + 2 ≤ ‖z‖) :
    mollifyCutoff n g z = 0 := by
  have h0 : cutoffBump n z = 0 :=
    (cutoffBump n).zero_of_le_dist (by simpa [cutoffBump] using hz)
  simp [mollifyCutoff, h0]

/-- The approximants have compact support. -/
theorem hasCompactSupport_mollifyCutoff (n : ℕ) : HasCompactSupport (mollifyCutoff n g) :=
  HasCompactSupport.intro (isCompact_closedBall 0 ((n : ℝ) + 2)) fun z hz =>
    mollifyCutoff_eq_zero (by simpa using (not_le.1 fun h => hz (mem_closedBall.2 h)).le)

/-- Almost equal functions have the same approximants. -/
theorem mollifyCutoff_congr_ae (h : g =ᵐ[volume] g') (n : ℕ) :
    mollifyCutoff n g = mollifyCutoff n g' := by
  funext z
  rw [mollifyCutoff, mollifyCutoff,
    convolution_congr (L := lsmul ℝ ℝ) (ae_eq_refl ((smoothingBump n).normed volume)) h]

/-- The approximants are bounded by the essential bound of the function. -/
theorem norm_mollifyCutoff_le (hk : ∀ᵐ z, ‖g z‖ ≤ k) (n : ℕ) (z : ℂ) :
    ‖mollifyCutoff n g z‖ ≤ k := by
  have hconv : ‖((smoothingBump n).normed volume ⋆[lsmul ℝ ℝ, volume] g) z‖ ≤ k := by
    rw [convolution_def]
    refine (norm_integral_le_of_norm_le
      (((smoothingBump n).integrable_normed (μ := volume)).mul_const k) ?_).trans_eq ?_
    · have hsub : ∀ᵐ t, ‖g (z - t)‖ ≤ k :=
        (Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving.ae hk
      filter_upwards [hsub] with t ht
      rw [lsmul_apply, norm_smul, Real.norm_of_nonneg ((smoothingBump n).nonneg_normed t)]
      exact mul_le_mul_of_nonneg_left ht ((smoothingBump n).nonneg_normed t)
    · rw [integral_mul_const, (smoothingBump n).integral_normed, one_mul]
  rw [mollifyCutoff, norm_mul, norm_real, Real.norm_of_nonneg (cutoffBump n).nonneg]
  exact (mul_le_of_le_one_left (norm_nonneg _) (cutoffBump n).le_one).trans hconv

/-- The approximants tend to the function almost everywhere. -/
theorem ae_tendsto_mollifyCutoff (hg : LocallyIntegrable g volume) :
    ∀ᵐ z, Tendsto (fun n => mollifyCutoff n g z) atTop (𝓝 (g z)) := by
  have hout : Tendsto (fun n => (smoothingBump n).rOut) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (smoothingBump n).rOut_pos.le) (fun n => ?_)
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2)
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left zero_le_two (by positivity) (by linarith)
  have hratio : ∀ᶠ n in atTop, (smoothingBump n).rOut ≤ 2 * (smoothingBump n).rIn :=
    Eventually.of_forall fun n => by simp [smoothingBump, div_eq_mul_inv]
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hout hratio hg]
    with z hz
  refine hz.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈‖z‖⌉₊] with n hn
  have hmem : z ∈ closedBall (0 : ℂ) (cutoffBump n).rIn := by
    have h1 : ‖z‖ ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
    rw [mem_closedBall_zero_iff]
    show ‖z‖ ≤ (n : ℝ) + 1
    linarith
  simp [mollifyCutoff, (cutoffBump n).one_of_mem_closedBall hmem]

/-- An element of `L^∞` is locally integrable. -/
theorem locallyIntegrable_coeFn (v : Lp ℂ ⊤ (volume : Measure ℂ)) :
    LocallyIntegrable v volume :=
  (Lp.memLp v).locallyIntegrable le_top

/-- An element of `L^∞` is bounded by its norm almost everywhere. -/
theorem ae_norm_coeFn_le (v : Lp ℂ ⊤ (volume : Measure ℂ)) : ∀ᵐ z, ‖v z‖ ≤ ‖v‖ := by
  have h := enorm_ae_le_eLpNormEssSup (v : ℂ → ℂ) (volume : Measure ℂ)
  filter_upwards [h] with z hz
  rw [Lp.norm_def, ← toReal_enorm, eLpNorm_exponent_top]
  refine ENNReal.toReal_mono ?_ hz
  simpa [eLpNorm_exponent_top] using Lp.eLpNorm_ne_top v

/-- The approximants are additive. -/
theorem mollifyCutoff_add (hg : LocallyIntegrable g volume) (hg' : LocallyIntegrable g' volume)
    (n : ℕ) (z : ℂ) :
    mollifyCutoff n (g + g') z = mollifyCutoff n g z + mollifyCutoff n g' z := by
  simp only [mollifyCutoff, convolution_def, lsmul_apply, Pi.add_apply, smul_add]
  rw [integral_add (integrable_smoothing hg n z) (integrable_smoothing hg' n z), mul_add]

/-- The approximants commute with complex scalars. -/
theorem mollifyCutoff_smul (c : ℂ) (g : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    mollifyCutoff n (c • g) z = c * mollifyCutoff n g z := by
  simp only [mollifyCutoff, convolution_def, lsmul_apply, Pi.smul_apply,
    smul_comm _ c]
  rw [integral_smul, smul_eq_mul, mul_left_comm]

/-- The value of the approximant at a point, as a continuous linear form on `L^∞`. -/
def mollifyEval (n : ℕ) (z : ℂ) : Lp ℂ ⊤ (volume : Measure ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun v => mollifyCutoff n v z
      map_add' := fun v w => by
        rw [mollifyCutoff_congr_ae (Lp.coeFn_add v w) n,
          mollifyCutoff_add (locallyIntegrable_coeFn v) (locallyIntegrable_coeFn w)]
      map_smul' := fun c v => by
        rw [mollifyCutoff_congr_ae (Lp.coeFn_smul c v) n, mollifyCutoff_smul, RingHom.id_apply,
          smul_eq_mul] }
    1 fun v => by
      simpa using norm_mollifyCutoff_le
        (ae_norm_coeFn_le v) n z

/-- The linear form gives the value of the approximant. -/
@[simp]
theorem mollifyEval_apply (n : ℕ) (z : ℂ) (v : Lp ℂ ⊤ (volume : Measure ℂ)) :
    mollifyEval n z v = mollifyCutoff n v z :=
  rfl

end MeasurableRiemann
