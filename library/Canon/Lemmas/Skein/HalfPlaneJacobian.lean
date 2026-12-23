/-
Maps of the half-plane with positive Jacobian preserve its orientation.
-/
import Canon.Skein.Stated
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Surface.PlaneMaps
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The Jacobian criterion in the half-plane

## Main statements

* `Skein.preservesAt_halfPlane_of_hasFDerivAt`: a map of the half-plane to itself with positive
  Jacobian preserves the standard orientation.
-/

open scoped Manifold ContDiff
open Set Module

noncomputable section

namespace Skein

/-- **Positive Jacobian in the half-plane.**  Let `G` be a map of the half-plane to itself which
is the restriction of a map `Q` of the plane whose two coordinates are differentiable at the
point `x`, with differentials `L₀` and `L₁`.  If the Jacobian determinant of `Q` at `x` is
positive, then `G` is differentiable at `x` and preserves the standard orientation there. -/
theorem preservesAt_halfPlane_of_hasFDerivAt {G : EuclideanHalfSpace 2 → EuclideanHalfSpace 2}
    {Q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hG : ∀ y, (G y).1 = Q y.1)
    (x : EuclideanHalfSpace 2) {L₀ L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (h₀ : HasFDerivAt (fun v => Q v 0) L₀ x.1) (h₁ : HasFDerivAt (fun v => Q v 1) L₁ x.1)
    (hdet : 0 < L₀ (EuclideanSpace.single 0 1) * L₁ (EuclideanSpace.single 1 1) -
      L₀ (EuclideanSpace.single 1 1) * L₁ (EuclideanSpace.single 0 1)) :
    MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) G x ∧
      halfPlaneOrientation.PreservesAt halfPlaneOrientation G x := by
  set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![L₀, L₁]) with hD
  have hQ : HasFDerivAt Q D x.1 := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro i
    fin_cases i
    · exact h₀.hasFDerivWithinAt
    · exact h₁.hasFDerivWithinAt
  have hcont : ContinuousAt G x := by
    refine Topology.IsEmbedding.subtypeVal.isInducing.continuousAt_iff.2 ?_
    have e : (Subtype.val ∘ G) = Q ∘ Subtype.val := funext hG
    rw [e]
    exact hQ.continuousAt.comp continuous_subtype_val.continuousAt
  obtain ⟨hmd, hDer⟩ := Manifold.mfderiv_modelSpace_of_eqOn (I := 𝓡∂ 2) hcont
    hQ.differentiableAt (fun y hy => by
      obtain ⟨z, rfl⟩ := hy
      rw [(𝓡∂ 2).left_inv]
      exact hG z)
  refine ⟨hmd, ?_⟩
  have hpos : 0 < LinearMap.det (fderiv ℝ Q x.1 :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    rw [hQ.fderiv, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
      Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, hD]
    linarith
  have hcard : Fintype.card (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) =
      finrank ℝ (EuclideanSpace ℝ (Fin 2)) := Fintype.card_fin _
  have hu : IsUnit (LinearMap.det (fderiv ℝ Q x.1 :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) := hpos.ne'.isUnit
  let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := LinearMap.equivOfIsUnitDet hu
  refine ⟨A, fun v => ?_, ?_⟩
  · exact (LinearMap.equivOfIsUnitDet_apply hu v).trans
      (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v)
        hDer).symm
  · refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
    refine (_root_.Orientation.map_eq_iff_det_pos _ A hcard).2 ?_
    rw [LinearMap.coe_equivOfIsUnitDet]
    exact hpos

end Skein
