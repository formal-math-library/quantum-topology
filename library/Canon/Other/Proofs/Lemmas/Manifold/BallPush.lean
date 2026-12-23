import Canon.Other.Proofs.Knot.Link.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SlabAvoidance

/-!
# Motions of a ball carried into a manifold

An isotopy of space at rest beyond a radius is carried by an embedding of space to an isotopy of
the manifold supported in the image of a larger ball, which it commutes with at every point.

## Main results

* `Canon.AmbientIsotopy.isIsotopicToIdIn_ball`, `Canon.AmbientIsotopy.exists_ballPush`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace Canon.AmbientIsotopy

/-- An isotopy of space at rest beyond a radius is one inside each larger ball. -/
theorem isIsotopicToIdIn_ball (A : AmbientIsotopy) {a b : ℝ} (hab : a < b)
    (hA : ∀ s v, a ≤ ‖v‖ → A.toFun s v = v) :
    IsIsotopicToIdIn (𝓡 3) (ball (0 : EuclideanSpace ℝ (Fin 3)) b) (A.toFun 1) := by
  have hsm : ∀ g : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ (uncurry g) →
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => g p.1 p.2 :=
    fun g hg => by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hg.contMDiff
  refine ⟨fun s =>
    { toFun := A.toFun s
      invFun := A.invFun s
      left_inv := A.left_inv s
      right_inv := A.right_inv s
      contMDiff_toFun := (A.smooth.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (A.smooth_inv.comp (contDiff_const.prodMk contDiff_id)).contMDiff },
    hsm _ A.smooth, hsm _ A.smooth_inv, A.map_zero, rfl, closedBall 0 a, isCompact_closedBall _ _,
    closedBall_subset_ball hab, fun s v hv => hA s v ?_⟩
  exact (not_le.1 fun hle => hv (mem_closedBall_zero_iff.2 hle)).le

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N]

/-- An embedding of space carries an isotopy at rest beyond a radius to one supported in the image
of a larger ball, which commutes with it everywhere. -/
theorem exists_ballPush {φ : EuclideanSpace ℝ (Fin 3) → N}
    (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) (hi : Injective φ) (A : AmbientIsotopy) {a b : ℝ}
    (hab : a < b) (hA : ∀ s v, a ≤ ‖v‖ → A.toFun s v = v) :
    ∃ H, IsIsotopicToIdIn (𝓡 3) (φ '' ball 0 b) H ∧ ∀ v, H (φ v) = φ (A.toFun 1 v) := by
  obtain ⟨H, hH, he⟩ := (A.isIsotopicToIdIn_ball hab hA).exists_push isOpen_ball
    (fun v _ => hφ v) hi.injOn
  refine ⟨H, hH, fun v => ?_⟩
  by_cases hv : v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) b
  · exact he v hv
  · rw [hH.apply_of_notMem fun hm => hv (hi.mem_set_image.1 hm),
      hA 1 v (hab.le.trans (not_lt.1 fun h' => hv (mem_ball_zero_iff.2 h')))]

end Canon.AmbientIsotopy

end
