/-
Definitions and first lemmas: the interior estimate on the cylinder.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.JetNorm
import Canon.Lemmas.TopologicalTheories.InstantonFloer.TimeFamily
import Canon.Lemmas.Manifold.FrameDiracType.Garding
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The interior estimate on the cylinder: definitions and first lemmas
-/

open Set Module MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Topology RealInnerProductSpace

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]

omit [T2Space M] [FiniteDimensional ℝ P] [InnerProductSpace ℝ P] in
/-- The square mean of a continuous family is continuous in the parameter. -/
theorem continuous_meanNorm {W : Type*} [TopologicalSpace W] [FirstCountableTopology W]
    [LocallyCompactSpace W] {u : W → M → P} (hu : Continuous fun p : W × M => u p.1 p.2) :
    Continuous fun t => meanNorm e.toFun (u t) := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have h : Continuous fun t => ∫ x, ‖u t x‖ ^ 2 ∂Manifold.frameVolume e.toFun := by
    simpa using continuous_parametric_integral_of_continuous
      (μ := Manifold.frameVolume e.toFun) (f := fun t x => ‖u t x‖ ^ 2) (hu.norm.fun_pow 2)
      isCompact_univ
  refine (Real.continuous_sqrt.comp h).congr fun t => ?_
  have hc : Continuous (u t) := hu.comp (continuous_const.prodMk continuous_id)
  simp only [Function.comp_apply, ← meanNorm_sq e.isFrame hc]
  exact Real.sqrt_sq ENNReal.toReal_nonneg

omit [FiniteDimensional ℝ P] [T2Space M] in
/-- The jet norms of a smooth family are continuous in the time. -/
theorem continuous_jetNorm {u : ℝ → M → P} (hu : IsSmoothFamily u) (k : ℕ) :
    Continuous fun t => jetNorm e.toFun k (u t) := by
  induction k generalizing u with
  | zero => exact continuous_meanNorm e hu.continuous
  | succ k ih =>
    exact (continuous_meanNorm e hu.continuous).add
      (continuous_finsetSum _ fun a _ => ih (contMDiff_deriv_family e hu a))

/-- The square of a sum of four. -/
theorem four_sq_le (p q r s : ℝ) : (p + (q + r + s)) ^ 2 ≤ 4 * (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) := by
  nlinarith [sq_nonneg (p - q), sq_nonneg (p - r), sq_nonneg (p - s), sq_nonneg (q - r),
    sq_nonneg (q - s), sq_nonneg (r - s)]

variable {σ : Fin 3 → P →L[ℝ] P} {Y : M → P →L[ℝ] P}

/-- The derivative in time of a family of functions. -/
def timePartial (u : ℝ → M → P) : ℝ → M → P := fun t x => deriv (fun s => u s x) t

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [FiniteDimensional ℝ P] in
/-- The derivative in time at a point. -/
theorem hasDerivAt_timePartial {u : ℝ → M → P} (hu : IsSmoothFamily u) (t : ℝ) (x : M) :
    HasDerivAt (fun s => u s x) (timePartial u t x) t :=
  ((contDiff_time hu x).differentiable (by simp) t).hasDerivAt

end FarTopology.InstantonClosed
