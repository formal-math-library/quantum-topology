/-
Maps of configurations given by changes of horizontal coordinates of clusters.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.ConfigurationScales
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.PairLift

/-!
# Changes of horizontal coordinates of configurations

A change of horizontal coordinates for each cluster of a configuration moves the bulk points by
the maps of the half space it gives and the boundary points by itself.

## Main definitions

* `QuantisationTheory.BVBFV.clusterMap`: the map, and `clusterMapDeriv` its differential.

This file contains lemmas and auxiliary definitions only.
-/

open Module Set
open _root_.BVBFV (ConfigurationVector configurationPosition horizontalProj horizontalLift
  horizontalLift_add_vertical horizontalLift_apply_zero)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n K m : ℕ} {α : Type*} {cl : Fin K ⊕ Fin m → α}
  {φ ψ : α → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- The horizontal part of a point of a configuration. -/
theorem horizontalProj_horizontalLift (h : EuclideanSpace ℝ (Fin n)) :
    horizontalProj n (horizontalLift n h) = h := by
  ext j
  simp [_root_.BVBFV.horizontalProj_apply, _root_.BVBFV.horizontalLift_apply_succ]

/-- The configuration moved by the horizontal maps of its clusters. -/
def clusterMap (cl : Fin K ⊕ Fin m → α)
    (φ : α → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w : ConfigurationVector n K m) : ConfigurationVector n K m :=
  (fun v => horizontalMap (φ (cl (Sum.inl v))) (w.1 v), fun b => φ (cl (Sum.inr b)) (w.2 b))

/-- The differential of `clusterMap`. -/
def clusterMapDeriv (cl : Fin K ⊕ Fin m → α)
    (φ : α → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w : ConfigurationVector n K m) : ConfigurationVector n K m →L[ℝ] ConfigurationVector n K m :=
  (ContinuousLinearMap.pi fun v => (horizontalMapDeriv (fderiv ℝ (φ (cl (Sum.inl v)))
      (horizontalProj n (w.1 v)))).comp
        ((ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _))).prod
    (ContinuousLinearMap.pi fun b => (fderiv ℝ (φ (cl (Sum.inr b))) (w.2 b)).comp
      ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _)))

/-- The position of a moved point. -/
theorem configurationPosition_clusterMap (w : ConfigurationVector n K m) (p : Fin K ⊕ Fin m) :
    configurationPosition p (clusterMap cl φ w) =
      horizontalMap (φ (cl p)) (configurationPosition p w) := by
  rcases p with v | b
  · rfl
  · exact (horizontalMap_horizontalLift _).symm

/-- The velocity of a moved point. -/
theorem configurationPosition_clusterMapDeriv (w x : ConfigurationVector n K m)
    (p : Fin K ⊕ Fin m) :
    configurationPosition p (clusterMapDeriv cl φ w x) =
      horizontalMapDeriv (fderiv ℝ (φ (cl p)) (horizontalProj n (configurationPosition p w)))
        (configurationPosition p x) := by
  rcases p with v | b
  · rfl
  · rw [_root_.BVBFV.configurationPosition_inr, _root_.BVBFV.configurationPosition_inr,
      _root_.BVBFV.configurationPosition_inr, horizontalProj_horizontalLift,
      horizontalMapDeriv_horizontalLift]
    rfl

/-- The differential of the map of configurations. -/
theorem hasFDerivAt_clusterMap {w : ConfigurationVector n K m}
    (h : ∀ p, DifferentiableAt ℝ (φ (cl p)) (horizontalProj n (configurationPosition p w))) :
    HasFDerivAt (clusterMap cl φ) (clusterMapDeriv cl φ w) w := by
  refine HasFDerivAt.prodMk (hasFDerivAt_pi.2 fun v => ?_) (hasFDerivAt_pi.2 fun b => ?_)
  · let L : ConfigurationVector n K m →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
      (ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _)
    exact HasFDerivAt.comp (g := horizontalMap (φ (cl (Sum.inl v)))) (f := ⇑L) w
      (hasFDerivAt_horizontalMap (h (Sum.inl v)).hasFDerivAt) L.hasFDerivAt
  · have hb := h (Sum.inr b)
    rw [_root_.BVBFV.configurationPosition_inr, horizontalProj_horizontalLift] at hb
    let L : ConfigurationVector n K m →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _)
    exact HasFDerivAt.comp (g := φ (cl (Sum.inr b))) (f := ⇑L) w hb.hasFDerivAt L.hasFDerivAt

/-- Horizontal maps with inverses give maps with inverses. -/
theorem horizontalMap_horizontalMap {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {a : EuclideanSpace ℝ (Fin (n + 1))} (h : f (g (horizontalProj n a)) = horizontalProj n a) :
    horizontalMap f (horizontalMap g a) = a := by
  conv_rhs => rw [← horizontalLift_add_vertical a]
  rw [horizontalMap, horizontalMap_apply_zero, horizontalProj_horizontalMap, h]

/-- Inverses of the horizontal maps give the inverse of the map of configurations. -/
theorem clusterMap_clusterMap {w : ConfigurationVector n K m}
    (h : ∀ p, φ (cl p) (ψ (cl p) (horizontalProj n (configurationPosition p w))) =
      horizontalProj n (configurationPosition p w)) :
    clusterMap cl φ (clusterMap cl ψ w) = w := by
  refine Prod.ext (funext fun v => horizontalMap_horizontalMap (h (Sum.inl v))) (funext fun b => ?_)
  have hb := h (Sum.inr b)
  rwa [_root_.BVBFV.configurationPosition_inr, horizontalProj_horizontalLift] at hb

/-- The identity distorts nothing. -/
theorem hasDistortionBound_id :
    HasDistortionBound (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (fderiv ℝ id) univ 1 := by
  refine ⟨le_rfl, fun x _ => ⟨?_, fun y _ => ?_⟩⟩
  · simpa using ContinuousLinearMap.norm_id_le
  · simp [mul_nonneg]

end QuantisationTheory.BVBFV
