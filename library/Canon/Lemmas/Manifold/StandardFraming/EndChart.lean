/-
Charts at a point of an oriented three-manifold that reverse the orientation.
-/
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Manifold.Orientation.Euclidean

/-!
# Reversing ball charts

The point reflection of three-space reverses its orientation, so every point of an open set of an
oriented three-manifold is the centre of a ball chart into the set that reverses the orientation.

## Main result

* `Manifold.exists_endChart_subset`: reversing ball charts in an open set.
-/

open Set Module Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

namespace StandardFraming

/-- The point reflection of three-space reverses its orientation. -/
theorem map_neg_std :
    _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))))
      (LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (Orientation.toFun (Orientation.euclidean 3) 0) =
        -(Orientation.toFun (Orientation.euclidean 3) 0) := by
  refine (_root_.Orientation.map_eq_neg_iff_det_neg _ _ (by simp)).2 ?_
  rw [show (LinearEquiv.neg ℝ).toLinearMap =
      (-1 : ℝ) • (LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) from
    LinearMap.ext fun v => by simp, LinearMap.det_smul]
  norm_num

/-- The point reflection of three-space reverses its orientation at every point. -/
theorem preservesAt_neg_pointReflection (w : EuclideanSpace ℝ (Fin 3)) :
    (Orientation.euclidean 3).PreservesAt (-Orientation.euclidean 3) (fun x => -x) w := by
  refine ⟨LinearEquiv.neg ℝ, fun v => ?_, (Orientation.reindex_finCongr_self _ _).trans ?_⟩
  · rw [mfderiv_eq_fderiv, fderiv_fun_neg, fderiv_fun_id]
    rfl
  · exact map_neg_std

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X]

/-- A point of an open set of an oriented three-manifold is the centre of a ball chart into the set
which reverses the orientation. -/
theorem _root_.Manifold.exists_endChart_subset (o : Orientation (𝓡 3) X) {O : Set X}
    (hO : IsOpen O) {x₀ : X} (hx₀ : x₀ ∈ O) :
    ∃ e : EuclideanSpace ℝ (Fin 3) → X, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e ∧ Injective e ∧
      e 0 = x₀ ∧ (∀ w, e w ∈ O) ∧ ∀ w, (Orientation.euclidean 3).PreservesAt (-o) e w := by
  obtain ⟨j, hj, hjinj, hj0⟩ := exists_ballChart (E := EuclideanSpace ℝ (Fin 3)) x₀
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hO.preimage hj.contMDiff.continuous) 0
    (show j 0 ∈ O by rwa [hj0])
  set φ := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) δ
  have hφO : ∀ x, j (φ x) ∈ O := fun x => hball (by
    have h := φ.map_source (x := x) (by simp [φ])
    rwa [OpenPartialHomeomorph.univBall_target _ hδ] at h)
  have hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (j ∘ φ) := fun x =>
    ((partialDiffeomorphUnivBall _ hδ).isLocalDiffeomorphAt _ _ _
      (by simp [partialDiffeomorphUnivBall])).comp _ _ (hj _)
  have hinj : Injective (j ∘ φ) := fun x y h =>
    φ.injOn (by simp [φ]) (by simp [φ]) (hjinj h)
  have hi0 : (j ∘ φ) 0 = x₀ := by
    simp [φ, OpenPartialHomeomorph.univBall_apply_zero, hj0]
  rcases (Orientation.euclidean 3).forall_preservesAt_or_forall_neg o (n := ∞) (by simp)
    (isPreconnected_univ (α := EuclideanSpace ℝ (Fin 3))) (fun x _ => hi x) with h | h
  swap
  · exact ⟨j ∘ φ, hi, hinj, hi0, hφO, fun w => h w trivial⟩
  have hn : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun x : EuclideanSpace ℝ (Fin 3) => -x :=
    (ContinuousLinearEquiv.neg ℝ).toDiffeomorph.isLocalDiffeomorph
  refine ⟨fun x => j (φ (-x)), fun x => (hn x).comp _ _ (hi (-x)), hinj.comp neg_injective,
    by simpa using hi0, fun x => hφO _, fun w => ?_⟩
  exact Orientation.PreservesAt.comp (g := j ∘ φ) (f := fun x => -x) (h _ trivial).neg
    (preservesAt_neg_pointReflection w) ((hi _).contMDiffAt.mdifferentiableAt (by simp))
    ((hn w).contMDiffAt.mdifferentiableAt (by simp))

end StandardFraming

end Manifold

end
