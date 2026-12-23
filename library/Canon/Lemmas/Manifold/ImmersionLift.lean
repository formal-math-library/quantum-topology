/-
Lifts of smooth maps through immersions of manifolds with boundary.
-/
import Canon.Lemmas.Manifold.ImmersionFactor
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Lifts through immersions

A continuous lift of a smooth map through an immersion of a manifold, possibly with boundary, into
another manifold is smooth.

## Main results

* `Manifold.contMDiff_of_immersion_comp`: the lift is smooth.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ V G}
  {Q : Type*} [TopologicalSpace Q] [T2Space Q] [ChartedSpace G Q] [IsManifold J ∞ Q]

/-- A continuous lift of a smooth map through an immersion of a manifold, possibly with boundary,
is smooth. -/
theorem contMDiff_of_immersion_comp {j : M' → Q} {g : M → Q} {Φ : M → M'}
    (hj : ContMDiff I' J ∞ j) (hd : ∀ x, Injective (mfderiv I' J j x)) (hg : ContMDiff I J ∞ g)
    (hΦc : Continuous Φ) (hΦ : ∀ m, j (Φ m) = g m) : ContMDiff I I' ∞ Φ := by
  intro m
  obtain ⟨b⟩ : Nonempty (SmoothBumpFunction J (j (Φ m))) := inferInstance
  have hf : ContMDiff J 𝓘(ℝ, V) ∞ fun q => b q • extChartAt J (j (Φ m)) q :=
    b.contMDiff_smul contMDiffOn_extChartAt
  refine contMDiffAt_of_comp_eq_of_injective_mfderiv (hf.comp hj) (hf.comp hg) hΦc
    (fun m' => by simp only [comp_apply, hΦ]) ?_
  rw [mfderiv_comp _ (hf.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))]
  have h1 : mfderiv J 𝓘(ℝ, V) (fun q => b q • extChartAt J (j (Φ m)) q) (j (Φ m)) =
      mfderiv J 𝓘(ℝ, V) (extChartAt J (j (Φ m))) (j (Φ m)) :=
    Filter.EventuallyEq.mfderiv_eq (b.eventuallyEq_one.mono fun q hq => by simp [hq])
  rw [h1]
  exact (isInvertible_mfderiv_extChartAt (mem_extChartAt_source _)).injective.comp (hd _)

end Manifold
