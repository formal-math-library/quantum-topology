import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.DiscTheorem

/-!
# Discs of either orientation

Where `0`-handles can be straightened, a topological disc in a connected oriented three-manifold
either preserves or reverses orientation, so after an orthogonal change of parameter it does
either, with the same image of the closed ball.

## Main results

* `Canon.exists_isometry_preserving_and_reversing`
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

namespace Canon

open Smoothing

/-- A continuous map differentiable at a point and preserving orientation there does so in the
topological sense. -/
theorem PreservesOrientationAt.isTopologicallyOrientationPreservingAt {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) 1 M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) 1 N] {o : ManifoldOrientation (𝓡 n) M} {o' : ManifoldOrientation (𝓡 n) N}
    {f : M → N} {x : M} (h : PreservesOrientationAt o o' f x) (hf : Continuous f)
    (hd : MDifferentiableAt (𝓡 n) (𝓡 n) f x)
    (hb : Bijective (differential (𝓡 n) (𝓡 n) f x)) :
    IsTopologicallyOrientationPreservingAt o o' f x := by
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.ofBijective (differential (𝓡 n) (𝓡 n) f x).toLinearMap hb).toContinuousLinearEquiv
  refine ⟨L, h, (isOrientationPreservingAt_iff_det_pos (L := ContinuousLinearEquiv.refl ℝ _) ?_
    (eventually_continuousAt_chartExpression hf L x)).2 (by simp [ContinuousLinearMap.det])⟩
  have hc := hasFDerivAt_chartExpression hd L
  have he : ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
      (L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
        (differential (𝓡 n) (𝓡 n) f x) :=
    ContinuousLinearMap.ext fun v ↦ (L.symm_apply_apply v).symm
  exact he ▸ hc

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [ConnectedSpace M]

/-- Where `0`-handles can be straightened, every disc of a connected oriented three-manifold
preserves, after a linear isometry of the parameters, either of the two orientations. -/
theorem exists_isometry_preserving_and_reversing (H : HandleStraightens 0)
    (o : ManifoldOrientation (𝓡 3) M) {i : E → M} (hi : IsOpenEmbedding i) :
    ∃ R : Bool → E ≃ₗᵢ[ℝ] E,
      IsTopologicallyOrientationPreserving (standardOrientation 3) o (i ∘ R true) ∧
      IsTopologicallyOrientationPreserving (standardOrientation 3) (-o) (i ∘ R false) := by
  obtain ⟨h, hfix, hl⟩ := exists_homeomorph_regular_centre H hi
  have hh : ∀ o' : ManifoldOrientation (𝓡 3) M, IsTopologicallyOrientationPreserving o' o' h :=
    isTopologicallyOrientationPreserving_of_fixed_off_disc hi hfix
  have hloc : ∀ R : E ≃ₗᵢ[ℝ] E, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (h ∘ i ∘ R) 0 := fun R =>
    (R.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph 0).comp (g := h ∘ i)
      (hg := by
        show IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (h ∘ i) (R 0)
        rwa [map_zero])
  have key : ∀ (R : E ≃ₗᵢ[ℝ] E) (o' : ManifoldOrientation (𝓡 3) M),
      PreservesOrientationAt (standardOrientation 3) o' (h ∘ i ∘ R) 0 →
      IsTopologicallyOrientationPreserving (standardOrientation 3) o' (i ∘ R) := fun R o' hR => by
    have hc : Continuous (h ∘ i ∘ R) := h.continuous.comp (hi.continuous.comp R.continuous)
    have hg : IsTopologicallyOrientationPreserving (standardOrientation 3) o' (h ∘ i ∘ R) :=
      isTopologicallyOrientationPreserving_of_at hc
        (h.injective.comp (hi.injective.comp R.injective))
        (hR.isTopologicallyOrientationPreservingAt hc ((hloc R).mdifferentiableAt (by simp))
          (bijective_differential (hloc R) (by simp)))
    have := (hh o').homeomorph_symm.homeomorph_comp hg
    simpa [← comp_assoc] using this
  have hrefl : ∀ o' : ManifoldOrientation (𝓡 3) M,
      PreservesOrientationAt (standardOrientation 3) (-o') (h ∘ i) 0 →
      PreservesOrientationAt (standardOrientation 3) o' (h ∘ i ∘ PuncturedSum.reflect 2) 0 := by
    intro o' hp
    have h0 : PuncturedSum.reflect 2 (0 : E) = 0 := map_zero _
    exact PreservesOrientationAt.comp (g := h ∘ i) (o' := -standardOrientation 3)
      (by rw [h0]; exact preservesOrientationAt_neg_left_iff.2 hp)
      (isOrientationPreserving_reflect 2 0)
      (by rw [h0]; exact hl.mdifferentiableAt (by simp))
      (((PuncturedSum.reflect 2).toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
        0).mdifferentiableAt (by simp))
  rcases preservesOrientationAt_or_neg (o := standardOrientation 3) (o' := o)
    (bijective_differential hl (by simp)) with h₁ | h₁
  · refine ⟨fun b => if b then .refl ℝ E else PuncturedSum.reflect 2, key _ o (by simpa using h₁),
      key _ (-o) (hrefl (-o) ?_)⟩
    rwa [neg_neg]
  · exact ⟨fun b => if b then PuncturedSum.reflect 2 else .refl ℝ E, key _ o (hrefl o h₁),
      key _ (-o) (by simpa using h₁)⟩

end Canon

end
