/-
Local frames pulled back along maps which are local diffeomorphisms at the points of a set.
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Local frames pulled back

A smooth frame over an open set is pulled back along a map which is a local diffeomorphism at the
points over this set.

## Main result

* `IsLocalFrameOn.mpullback`: the frame.
-/

open scoped Manifold ContDiff
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {M : Type*} [TopologicalSpace M] [ChartedSpace K M] {φ : N → M}

/-- The derivative takes a field which is pulled back to the given one. -/
theorem IsLocalDiffeomorphAt.mfderiv_mpullback {y : N} (hφ : IsLocalDiffeomorphAt I J ∞ φ y)
    (v : (x : M) → TangentSpace J x) :
    mfderiv I J φ y (VectorField.mpullback I J φ v y) = v (φ y) := by
  rw [VectorField.mpullback_apply]
  exact ContinuousLinearMap.IsInvertible.self_apply_inverse
    ⟨hφ.mfderivToContinuousLinearEquiv (by simp), rfl⟩ _

/-- **A frame is pulled back** to a frame. -/
theorem IsLocalFrameOn.mpullback [CompleteSpace E] [IsManifold I ∞ N] [IsManifold J ∞ M]
    {ι : Type*} {e : ι → (x : M) → TangentSpace J x} {u : Set M} {s : Set N}
    (he : IsLocalFrameOn J F ∞ e u) (hu : IsOpen u) (hs : MapsTo φ s u)
    (hφ : ∀ y ∈ s, IsLocalDiffeomorphAt I J ∞ φ y) :
    IsLocalFrameOn I E ∞ (fun i => VectorField.mpullback I J φ (e i)) s := by
  have h1 {y : N} (hy : y ∈ s) : ∃ L : TangentSpace J (φ y) ≃ₗ[ℝ] TangentSpace I y,
      (fun i => VectorField.mpullback I J φ (e i) y) = L ∘ fun i => e i (φ y) := by
    let L := ((hφ y hy).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
    exact ⟨L.symm, funext fun i =>
      (LinearEquiv.eq_symm_apply L).2 ((hφ y hy).mfderiv_mpullback (e i))⟩
  refine ⟨fun {y} hy => ?_, fun {y} hy => ?_, fun i y hy => ?_⟩
  · obtain ⟨L, hL⟩ := h1 hy
    rw [hL]
    exact (he.linearIndependent (hs hy)).map' L.toLinearMap L.ker
  · obtain ⟨L, hL⟩ := h1 hy
    rw [hL, range_comp, ← LinearEquiv.coe_coe, ← Submodule.map_span,
      top_le_iff.1 (he.generating (hs hy)), Submodule.map_top, L.range]
  · exact (ContMDiffAt.mpullback_vectorField_preimage (he.contMDiffAt hu (hs hy) i)
      (hφ y hy).contMDiffAt ⟨(hφ y hy).mfderivToContinuousLinearEquiv (by simp), rfl⟩
        (by simp)).contMDiffWithinAt
