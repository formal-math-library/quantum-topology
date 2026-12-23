/-
Maps into an oriented boundary are smooth when they are smooth into the manifold.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Manifold.OrientedBoundary
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Lifting smooth maps to a boundary

A boundary `M` of a manifold with boundary `W` is placed in `W` by a smooth embedding `j` with
injective differentials, so a map `b` into `M` is smooth as soon as `j ∘ b` is.

## Main result

* `Manifold.Orientation.IsBoundary.contMDiff_of_comp`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.Orientation.IsBoundary

variable {n k : ℕ} [NeZero k] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace k) W]
  [IsManifold (𝓡∂ k) ∞ W]
  {EN HN : Type} {N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]
  {oM : Orientation (𝓡 n) M} {oW : Orientation (𝓡∂ k) W} {j : M → W}

/-- A map into an oriented boundary is smooth when its composite with the smooth map that places
the boundary in the manifold is. -/
theorem contMDiff_of_comp (h : oM.IsBoundary j oW) (hj : ContMDiff (𝓡 n) (𝓡∂ k) ∞ j) {b : N → M}
    (hb : ContMDiff IN (𝓡∂ k) ∞ (j ∘ b)) : ContMDiff IN (𝓡 n) ∞ b := by
  have hbc : Continuous b := h.2.1.continuous_iff.2 hb.continuous
  intro x
  let ψ := extChartAt (𝓡∂ k) (j (b x))
  have hψ : MDifferentiableAt (𝓡∂ k) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ψ (j (b x)) :=
    mdifferentiableAt_extChartAt (mem_chart_source _ (j (b x)))
  have hd : Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (ψ ∘ j) (b x)) := by
    rw [mfderiv_comp (b x) hψ ((hj _).mdifferentiableAt (by simp))]
    obtain ⟨e, he⟩ :=
      isInvertible_mfderiv_extChartAt (I := 𝓡∂ k) (mem_extChartAt_source (j (b x)))
    have h1 : Injective (mfderiv (𝓡∂ k) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ψ (j (b x))) := by
      rw [show ψ = extChartAt (𝓡∂ k) (j (b x)) from rfl, ← he]
      exact e.injective
    exact h1.comp (h.2.2.2.1 (b x))
  let D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (ψ ∘ j) (b x)
  obtain ⟨ρ, hρ⟩ := D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hd)
  let ρc : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.toContinuousLinearMap ρ
  have hsrc : ∀ᶠ y in 𝓝 (b x), j y ∈ (chartAt (EuclideanHalfSpace k) (j (b x))).source :=
    hj.continuous.continuousAt.eventually
      ((chartAt _ (j (b x))).open_source.mem_nhds (mem_chart_source _ _))
  have hψj : ∀ᶠ y in 𝓝 (b x),
      ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ (ψ ∘ j) y :=
    hsrc.mono fun y hy => (contMDiffAt_extChartAt' hy).comp y (hj y)
  have hF : ∀ᶠ y in 𝓝 (b x),
      ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (ρc ∘ ψ ∘ j) y :=
    hψj.mono fun y hy => ρc.contMDiff.contMDiffAt.comp y hy
  have hbij : Bijective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (ρc ∘ ψ ∘ j) (b x)) := by
    rw [mfderiv_comp (b x) ρc.mdifferentiableAt
      (hψj.self_of_nhds.mdifferentiableAt (by simp)), ρc.mfderiv_eq]
    have e : ρc ∘L D = ContinuousLinearMap.id ℝ _ :=
      ContinuousLinearMap.ext fun v => LinearMap.congr_fun hρ v
    show Bijective (ρc ∘L D)
    rw [e]
    exact bijective_id
  have hloc : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (ρc ∘ ψ ∘ j) (b x) :=
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 n)) hF hbij
  refine (IsLocalDiffeomorphAt.contMDiffAt_comp_iff_left (I := IN) (f := b) (x := x) hloc
    hbc.continuousAt).1 ?_
  exact ContMDiffAt.comp (I' := 𝓡∂ k) (g := fun w => ρc (ψ w)) (f := j ∘ b) x
    (ρc.contMDiff.contMDiffAt.comp (j (b x)) (contMDiffAt_extChartAt (I := 𝓡∂ k) (x := j (b x))))
    (hb x)

end Manifold.Orientation.IsBoundary
