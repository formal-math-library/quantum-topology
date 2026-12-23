import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Alexander family of a smooth map

A smooth self-map `Φ` of a finite-dimensional space fixing the origin is shrunk by the family
`x ↦ t⁻¹ Φ (t x)`, which the lemma of Hadamard makes smooth at `t = 0`, where it becomes the
derivative of `Φ` at the origin.

## Main results

* `Canon.contDiff_alexanderFamily`: the family is smooth in time and space together.
* `Canon.alexanderFamily_leftInverse`: the family of a left inverse is a left inverse.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter MeasureTheory

namespace Canon

/-- The integral over the unit interval of a smooth integrand is smooth in the parameter. -/
theorem contDiff_integral_zero_one {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {F : P × ℝ → W} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ fun p => ∫ s in (0 : ℝ)..1, F (p, s) := by
  refine contDiff_infty.2 fun n => ?_
  induction n generalizing W with
  | zero =>
    exact contDiff_zero.2 <|
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun p s => F (p, s)) hF.continuous 0 1
  | succ n ih =>
    set G : P × ℝ → (P →L[ℝ] W) := fun q => (fderiv ℝ F q).comp (.inl ℝ P ℝ) with hG
    have hGs : ContDiff ℝ ∞ G := (hF.fderiv_right (by simp)).clm_comp contDiff_const
    have key : ∀ p : P, HasFDerivAt (fun p => ∫ s in (0 : ℝ)..1, F (p, s))
        (∫ s in (0 : ℝ)..1, G (p, s)) p := fun p => by
      obtain ⟨C, hC⟩ := ((isCompact_closedBall p 1).prod (isCompact_uIcc (a := (0 : ℝ))
        (b := 1))).exists_bound_of_continuousOn hGs.continuous.continuousOn
      refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
        (bound := fun _ => C) (Metric.closedBall_mem_nhds p one_pos)
        (Eventually.of_forall fun q =>
          (hF.continuous.comp (Continuous.prodMk_right q)).aestronglyMeasurable)
        ((hF.continuous.comp (Continuous.prodMk_right p)).intervalIntegrable 0 1)
        (hGs.continuous.comp (Continuous.prodMk_right p)).aestronglyMeasurable
        (ae_of_all _ fun s hs q hq => hC (q, s) ⟨hq, uIoc_subset_uIcc hs⟩)
        intervalIntegrable_const (ae_of_all _ fun s _ q _ => ?_)
      exact (hF.differentiable (by simp) (q, s)).hasFDerivAt.comp q (hasFDerivAt_prodMk_left q s)
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_hasFDerivAt]
    exact ⟨_, ih hGs, key⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The Alexander family of a smooth map fixing the origin. -/
def alexanderFamily (Φ : V → V) (t : ℝ) (x : V) : V :=
  ∫ s in (0 : ℝ)..1, fderiv ℝ Φ ((s * t) • x) x

/-- The Alexander family is smooth in time and space together. -/
lemma contDiff_alexanderFamily {Φ : V → V} (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (Function.uncurry (alexanderFamily Φ)) := by
  refine contDiff_integral_zero_one (F := fun p : (ℝ × V) × ℝ =>
    fderiv ℝ Φ ((p.2 * p.1.1) • p.1.2) p.1.2) ?_
  refine ((hΦ.fderiv_right (by simp)).comp ?_).clm_apply (contDiff_snd.comp contDiff_fst)
  fun_prop

/-- Away from time zero the Alexander family is the rescaled map. -/
lemma smul_alexanderFamily {Φ : V → V} (hΦ : ContDiff ℝ ∞ Φ) (h0 : Φ 0 = 0) (t : ℝ) (x : V) :
    t • alexanderFamily Φ t x = Φ (t • x) := by
  have hc : Continuous fun s : ℝ => fderiv ℝ Φ ((s * t) • x) x :=
    (((hΦ.fderiv_right (m := ∞) (by simp)).continuous).comp (by fun_prop)).clm_apply
      continuous_const
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Φ ((s * t) • x))
      (t • fderiv ℝ Φ ((s * t) • x) x) s := fun s => by
    have h := (((hasDerivAt_id s).mul_const t).smul_const x)
    simpa [one_mul, Function.comp_def] using
      (hΦ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h
  rw [alexanderFamily, ← intervalIntegral.integral_smul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      ((hc.const_smul t).intervalIntegrable _ _)]
  simp [h0]

/-- At time zero the family of a map with derivative the identity at the origin is the identity. -/
lemma alexanderFamily_zero {Φ : V → V} (h1 : fderiv ℝ Φ 0 = 1) (x : V) :
    alexanderFamily Φ 0 x = x := by
  simp [alexanderFamily, h1]

/-- The family of a left inverse is a left inverse of the family. -/
lemma alexanderFamily_leftInverse {Φ Ψ : V → V} (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hΦ0 : Φ 0 = 0) (hΨ0 : Ψ 0 = 0) (hΦ1 : fderiv ℝ Φ 0 = 1) (hΨ1 : fderiv ℝ Ψ 0 = 1)
    (h : Function.LeftInverse Ψ Φ) (t : ℝ) (x : V) :
    alexanderFamily Ψ t (alexanderFamily Φ t x) = x := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [alexanderFamily_zero hΨ1, alexanderFamily_zero hΦ1]
  · apply smul_right_injective V ht
    show t • _ = t • _
    rw [smul_alexanderFamily hΨ hΨ0, smul_alexanderFamily hΦ hΦ0, h]

end Canon

end
