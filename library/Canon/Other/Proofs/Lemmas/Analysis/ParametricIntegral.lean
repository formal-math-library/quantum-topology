import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth integrals with a parameter, and the lemma of Hadamard

The integral over a fixed interval of a jointly smooth family is smooth in the parameter. Hence
the difference quotient of a smooth map along a segment is smooth, also where the segment has
length zero.
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ContDiff

namespace Canon

/-- The integral over `[0, 1]` of a jointly smooth family is smooth in the parameter. -/
theorem contDiff_integral_unitInterval {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] (n : ℕ) :
    ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {F : E × ℝ → G},
      ContDiff ℝ ∞ F → ContDiff ℝ n fun x => ∫ u in (0 : ℝ)..1, F (x, u) := by
  induction n with
  | zero =>
    intro G _ _ _ F hF
    exact contDiff_zero.2
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x u => F (x, u)) hF.continuous 0 1)
  | succ n ih =>
    intro G _ _ _ F hF
    set F' : E × ℝ → E →L[ℝ] G := fun q =>
      (fderiv ℝ F q).comp (ContinuousLinearMap.inl ℝ E ℝ) with hF'_def
    have hF' : ContDiff ℝ ∞ F' := (hF.fderiv_right (by simp)).clm_comp contDiff_const
    have key : ∀ x, HasFDerivAt (fun x => ∫ u in (0 : ℝ)..1, F (x, u))
        (∫ u in (0 : ℝ)..1, F' (x, u)) x := by
      intro x
      obtain ⟨C, hC⟩ :=
        ((isCompact_closedBall x 1).prod isCompact_uIcc).exists_bound_of_continuousOn
        (f := F') (s := Metric.closedBall x 1 ×ˢ uIcc (0 : ℝ) 1) hF'.continuous.continuousOn
      refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
        (μ := volume) (a := 0) (b := 1) (F := fun y u => F (y, u)) (F' := fun y u => F' (y, u))
        (bound := fun _ => C) (s := Metric.closedBall x 1) (Metric.closedBall_mem_nhds x one_pos)
        ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
      · exact Eventually.of_forall fun y =>
          (hF.continuous.comp (Continuous.prodMk_right y)).aestronglyMeasurable
      · exact (hF.continuous.comp (Continuous.prodMk_right x)).intervalIntegrable 0 1
      · exact (hF'.continuous.comp (Continuous.prodMk_right x)).aestronglyMeasurable
      · exact Eventually.of_forall fun u hu y hy => hC (y, u) ⟨hy, uIoc_subset_uIcc hu⟩
      · refine Eventually.of_forall fun u _ y _ => ?_
        exact ((hF.differentiable (by simp) (y, u)).hasFDerivAt).comp y
          ((hasFDerivAt_id y).prodMk (hasFDerivAt_const u y))
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by simp, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (key x).differentiableAt, fun h => absurd h (by simp), ?_⟩
    rw [funext fun x => (key x).fderiv]
    exact ih hF'

/-- The difference quotient of a smooth map along a segment from a fixed point. -/
def hadamardSlope {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (f : E → G) (a : E) (q : ℝ × E) : G :=
  ∫ u in (0 : ℝ)..1, fderiv ℝ f (a + (u * q.1) • q.2) q.2

section

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {f : E → G} (hf : ContDiff ℝ ∞ f)
  (a : E)
include hf

/-- The difference quotient along segments is smooth, zero length included. -/
theorem contDiff_hadamardSlope : ContDiff ℝ ∞ (hadamardSlope f a) := by
  have : ProperSpace (ℝ × E) := FiniteDimensional.proper ℝ (ℝ × E)
  unfold hadamardSlope
  refine contDiff_infty.2 fun n => contDiff_integral_unitInterval
    (F := fun z : (ℝ × E) × ℝ => fderiv ℝ f (a + (z.2 * z.1.1) • z.1.2) z.1.2) n ?_
  exact ((hf.fderiv_right (by simp)).comp (contDiff_const.add ((contDiff_snd.mul
    (contDiff_fst.comp contDiff_fst)).smul (contDiff_snd.comp contDiff_fst)))).clm_apply
    (contDiff_snd.comp contDiff_fst)

omit [FiniteDimensional ℝ E] in
/-- The length times the difference quotient is the difference. -/
theorem smul_hadamardSlope (τ : ℝ) (v : E) :
    τ • hadamardSlope f a (τ, v) = f (a + τ • v) - f a := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ => f (a + (u * τ) • v))
      (τ • fderiv ℝ f (a + (u * τ) • v) v) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => a + (u * τ) • v) (τ • v) u := by
      simpa using ((((hasDerivAt_id u).mul_const τ).smul_const v).const_add a)
    have h2 := (hf.differentiable (by simp) (a + (u * τ) • v)).hasFDerivAt.comp_hasDerivAt u h1
    simpa only [map_smul, Function.comp_def] using h2
  have hc : Continuous fun u : ℝ => fderiv ℝ f (a + (u * τ) • v) v :=
    ((hf.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
  rw [hadamardSlope, ← intervalIntegral.integral_smul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
      ((hc.const_smul τ).intervalIntegrable 0 1)]
  simp

omit [FiniteDimensional ℝ E] hf in
/-- At length zero the difference quotient is the derivative. -/
theorem hadamardSlope_zero (v : E) : hadamardSlope f a (0, v) = fderiv ℝ f a v := by
  simp [hadamardSlope]

end

end Canon
