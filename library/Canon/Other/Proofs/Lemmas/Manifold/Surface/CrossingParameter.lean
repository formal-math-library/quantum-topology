import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Coordinates in which two transverse curves of the plane are the axes

Two curves of the plane through one point whose velocities span it are, near the point, the images
of the axes under a local homeomorphism.

## Main results

* `Canon.exists_crossingParameter`
-/

noncomputable section

open Set Topology

namespace Canon

/-- Two curves from one point of the plane with spanning velocities are the images of the axes
under a local homeomorphism. -/
theorem exists_crossingParameter {c d : ℝ → EuclideanSpace ℝ (Fin 2)} (hc : ContDiff ℝ 1 c)
    (hd : ContDiff ℝ 1 d) (h0 : c 0 = d 0)
    (hspan : Submodule.span ℝ {deriv c 0, deriv d 0} = ⊤) :
    ∃ F : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
      0 ∈ F.source ∧ F 0 = c 0 ∧
      ∀ r, F (EuclideanSpace.single 0 r) = c r ∧ F (EuclideanSpace.single 1 r) = d r := by
  set p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  set p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  set f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun v => c (p0 v) + d (p1 v) - c 0 with hf
  have hfd : ContDiff ℝ 1 f := ((hc.comp p0.contDiff).add (hd.comp p1.contDiff)).sub contDiff_const
  set B := p0.smulRight (deriv c 0) + p1.smulRight (deriv d 0)
  have hB : HasFDerivAt f B 0 := by
    have h1 : HasDerivAt c (deriv c 0) (p0 0) := by
      rw [map_zero]; exact (hc.differentiable one_ne_zero 0).hasDerivAt
    have h2 : HasDerivAt d (deriv d 0) (p1 0) := by
      rw [map_zero]; exact (hd.differentiable one_ne_zero 0).hasDerivAt
    refine (((h1.hasFDerivAt.comp 0 p0.hasFDerivAt).add
      (h2.hasFDerivAt.comp 0 p1.hasFDerivAt)).sub_const (c 0)).congr_fderiv ?_
    ext v
    simp [B]
  have hs : Function.Surjective B := by
    refine (LinearMap.range_eq_top (f := B.toLinearMap)).1 ?_
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ (rfl | rfl)
    · exact ⟨EuclideanSpace.single 0 1, by simp [B, p0, p1]⟩
    · exact ⟨EuclideanSpace.single 1 1, by simp [B, p0, p1]⟩
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearEquiv.ofBijective B.toLinearMap
      ⟨LinearMap.injective_iff_surjective.2 hs, hs⟩).toContinuousLinearEquiv
  have he : HasFDerivAt f (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 :=
    hB.congr_fderiv (ContinuousLinearMap.ext fun v => rfl)
  refine ⟨hfd.contDiffAt.toOpenPartialHomeomorph f he one_ne_zero,
    ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _, ?_, fun r => ⟨?_, ?_⟩⟩
  · simp [f, h0]
  · simp [f, p0, p1, h0]
  · simp [f, p0, p1]

end Canon

end
