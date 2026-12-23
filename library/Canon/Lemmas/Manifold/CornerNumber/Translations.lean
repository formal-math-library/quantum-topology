/-
The frame of translations of three-space in its one-point compactification.
-/
import Canon.Lemmas.Manifold.Pontryagin.SphereFilling

/-!
# The frame of translations is standard at infinity

Let a three-manifold be three-space with a point at infinity, by a parametrisation of the complement
of the point and one of a neighbourhood of it that are glued by the inversion.  The frame of
translations, carried by the first one, is standard at infinity.

## Main results

* `Manifold.isStandardAtInfinity_pushFrame`.
-/

open Set Module Filter Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

open TranslationFilling

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] {o : Orientation (𝓡 3) X} {φ e : EuclideanSpace ℝ (Fin 3) → X} {r : ℝ}

/-- **The frame of translations is standard at infinity.** -/
theorem isStandardAtInfinity_pushFrame (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ)
    (hφi : Injective φ) (hφr : range φ = {e 0}ᶜ) (he : IsEndParametrisation o e)
    (hglue : ∀ w, w ≠ 0 → ‖w‖ < 1 → φ (EuclideanGeometry.inversion 0 1 w) = e w) (hr : 0 < r)
    (hr1 : r ≤ 1) :
    IsStandardAtInfinity o e r
      (pushFrame hφ fun _ => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) := by
  set τ := pushFrame hφ fun _ => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))
  have hτ (x v : EuclideanSpace ℝ (Fin 3)) : τ (φ x) v = mfderiv (𝓡 3) (𝓡 3) φ x v :=
    pushFrame_apply hφ _ hφi x v
  refine ⟨he, hr, hr1, isLocalFrameOn_of_contMDiffOn fun v => ?_, fun p hp => ?_,
    fun w hw hwr v => ?_⟩
  · rw [← hφr, ← image_univ]
    exact contMDiffOn_pushFrame hφ _ hφi v isOpen_univ contDiffOn_const
  · obtain ⟨x, rfl⟩ : p ∈ range φ := hφr ▸ hp
    refine (map_pushFrame hφ _ hφi (preservesAt_of_inversion_eq he hφ hglue x)
      (c := (Orientation.euclidean 3).toFun 0) ?_).1 rfl
    rw [_root_.Orientation.map_refl]
    rfl
  · have hw1 : ‖w‖ < 1 := hwr.trans_le hr1
    have hinv : EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 3)) 1
        (EuclideanGeometry.inversion 0 1 w) = w :=
      EuclideanGeometry.inversion_inversion _ one_ne_zero w
    have h0 : EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 w ≠ 0 := by
      rw [Ne, EuclideanGeometry.inversion_eq_center one_ne_zero]
      exact hw
    have hd : MDifferentiableAt (𝓡 3) (𝓡 3)
        (EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (EuclideanGeometry.inversion 0 1 w) :=
      (EuclideanGeometry.hasFDerivAt_inversion h0).differentiableAt.mdifferentiableAt
    have hev : φ =ᶠ[𝓝 (EuclideanGeometry.inversion 0 1 w)]
        e ∘ EuclideanGeometry.inversion 0 1 := by
      filter_upwards [isOpen_compl_singleton.mem_nhds h0, hd.continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (hinv.symm ▸ mem_ball_zero_iff.2 hw1))] with y hy hy'
      refine (congrArg φ (EuclideanGeometry.inversion_inversion _ one_ne_zero y).symm).trans
        (hglue _ ?_ (mem_ball_zero_iff.1 hy'))
      rw [Ne, EuclideanGeometry.inversion_eq_center one_ne_zero]
      exact hy
    have h (p : X) (hp : p = φ (EuclideanGeometry.inversion 0 1 w)) :
        (show EuclideanSpace ℝ (Fin 3) from τ p v) = (show EuclideanSpace ℝ (Fin 3) from
          mfderiv (𝓡 3) (𝓡 3) φ (EuclideanGeometry.inversion 0 1 w) v) := by
      subst hp
      exact hτ _ v
    refine (h _ (hglue w hw hw1).symm).trans ?_
    rw [hev.mfderiv_eq, mfderiv_comp _ (by
      rw [hinv]
      exact (he.1 ⟨w, mem_ball_zero_iff.2 hw1⟩).contMDiffAt.mdifferentiableAt (by simp)) hd, hinv,
      ← mfderiv_eq_fderiv]
    rfl

end Manifold

end
