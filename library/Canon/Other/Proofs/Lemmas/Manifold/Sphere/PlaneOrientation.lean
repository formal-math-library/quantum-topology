import Canon.Other.Proofs.Lemmas.Manifold.Circle.Classification
import Canon.Other.Proofs.Lemmas.Manifold.Disc.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Plane
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Stereographic coordinates from the south pole are positive

The parametrisation of the sphere by stereographic coordinates from the south pole is a positive
open embedding of the plane: at the north pole the outward normal and the two axes form a positive
frame of space.

## Main results

* `Canon.SpherePlane.isLocalDiffeomorph_point`
* `Canon.SpherePlane.isOrientationPreserving_point`
-/

noncomputable section

open Metric Module Set
open scoped Manifold ContDiff

namespace Canon.SpherePlane

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Different coordinates give different points. -/
lemma injective_point : Function.Injective point := fun v w h ↦ by
  rw [← projection_embedding v, ← projection_embedding w]
  exact congrArg (fun X : UnitSphere 2 ↦ projection X) h

lemma bijective_differential_point (w : E2) :
    Function.Bijective (differential (𝓡 2) (𝓡 2) point w) := by
  have hinj : Function.Injective (differential (𝓡 2) (𝓡 2) point w) :=
    (injective_iff_map_eq_zero _).2 fun (v : E2) hv ↦
      by_contra fun h ↦ differential_point_ne_zero w v h hv
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (differential (𝓡 2) (𝓡 2) point w).toLinearMap)).1 hinj⟩

theorem isLocalDiffeomorph_point : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ point :=
  isLocalDiffeomorph_of_bijective_mfderiv contMDiff_point bijective_differential_point

/-- The frame at the north pole: the outward normal, then twice the two axes. -/
private def poleFrame : ℝ × E2 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ !₂[2 * v.2 0, 2 * v.2 1, v.1]
      map_add' := fun v w ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring }

private lemma preservesOrientation_poleFrame :
    PreservesOrientation poleFrame.toLinearMap
      (prodOrientation realOrientation (euclideanOrientation 2)) (euclideanOrientation 3) := by
  have hA : Function.Bijective poleFrame.toLinearMap := by
    refine ⟨fun v w h ↦ ?_, fun w ↦ ⟨(w 2, !₂[w 0 / 2, w 1 / 2]), ?_⟩⟩
    · have h0 := congrArg (fun z : E3 ↦ z 0) h
      have h1 := congrArg (fun z : E3 ↦ z 1) h
      have h2 := congrArg (fun z : E3 ↦ z 2) h
      simp [poleFrame] at h0 h1 h2
      refine Prod.ext h2 (PiLp.ext fun i ↦ ?_)
      fin_cases i
      exacts [h0, h1]
    · ext i; fin_cases i <;> simp [poleFrame] <;> ring
  have e₂ := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)
  have h : finrank ℝ E3 = finrank ℝ (ℝ × E2) := by simp [finrank_prod]
  set u := ⇑((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)) with hu
  set w := ⇑((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (finCongr e₂.symm)) with hw
  refine preservesOrientation_of_isPositiveFrame hA ((isPositiveFrame_prodOrientation_iff _ _ u w).2
    (Or.inl ⟨isPositiveFrame_orientation_self _, isPositiveFrame_orientation_self _⟩)) h ?_
  unfold euclideanOrientation
  rw [Basis.isPositiveFrame_orientation, Basis.det_reindex, Basis.det_apply,
    show ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix
      (frameMap poleFrame.toLinearMap h (prodFrame u w) ∘ finCongr finrank_euclideanSpace_fin.symm))
        = !![0, 2, 0; 0, 0, 2; 1, 0, 0] from ?_]
  · rw [Matrix.det_fin_three]
    simp
  · ext i j
    simp only [Basis.toMatrix_apply, Function.comp_apply, frameMap, prodFrame]
    match j with
    | 0 =>
      rw [show (prodFrameEquiv ℝ E2).symm
        (Fin.cast h (finCongr finrank_euclideanSpace_fin.symm (0 : Fin 3))) =
          Sum.inl (Fin.cast (finrank_self ℝ).symm 0) from
            (Equiv.symm_apply_eq _).2 (Fin.ext (by simp [prodFrameEquiv]))]
      fin_cases i <;> simp [poleFrame, u]
    | 1 =>
      rw [show (prodFrameEquiv ℝ E2).symm
        (Fin.cast h (finCongr finrank_euclideanSpace_fin.symm (1 : Fin 3))) =
          Sum.inr (Fin.cast e₂.symm 0) from
            (Equiv.symm_apply_eq _).2 (Fin.ext (by simp [prodFrameEquiv]))]
      fin_cases i <;> simp [poleFrame, w]
    | 2 =>
      rw [show (prodFrameEquiv ℝ E2).symm
        (Fin.cast h (finCongr finrank_euclideanSpace_fin.symm (2 : Fin 3))) =
          Sum.inr (Fin.cast e₂.symm 1) from
            (Equiv.symm_apply_eq _).2 (Fin.ext (by simp [prodFrameEquiv]))]
      fin_cases i <;> simp [poleFrame, w]

/-- The differential of the embedding at the origin doubles. -/
private lemma fderiv_embedding_zero (v : E2) :
    fderiv ℝ embedding 0 v = !₂[2 * v 0, 2 * v 1, 0] := by
  have hd : DifferentiableAt ℝ embedding 0 := contDiff_embedding.differentiable (by simp) _
  have hline : HasDerivAt (fun t : ℝ ↦ (0 : E2) + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (0 : E2)
  refine (HasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (by simpa using hd.hasFDerivAt : HasFDerivAt embedding (fderiv ℝ embedding 0)
      ((0 : E2) + (0 : ℝ) • v)) hline).unique ?_
  have hq : HasDerivAt (fun t : ℝ ↦ (1 + ((t * v 0) ^ 2 + (t * v 1) ^ 2))) 0 0 := by
    have h := ((((hasDerivAt_id' (0 : ℝ)).mul_const (v 0)).pow 2).add
      (((hasDerivAt_id' (0 : ℝ)).mul_const (v 1)).pow 2)).const_add 1
    simpa using h
  have hh : ∀ c : ℝ, HasDerivAt (fun t : ℝ ↦ 2 * (t * c) /
      (1 + ((t * v 0) ^ 2 + (t * v 1) ^ 2))) (2 * c) 0 := fun c ↦ by
    have h := (((hasDerivAt_id' (0 : ℝ)).mul_const c).const_mul 2).div hq (by simp)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t ↦ rfl)
    simp
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 - ((t * v 0) ^ 2 + (t * v 1) ^ 2)) /
      (1 + ((t * v 0) ^ 2 + (t * v 1) ^ 2))) 0 0 := by
    have hn : HasDerivAt (fun t : ℝ ↦ (1 - ((t * v 0) ^ 2 + (t * v 1) ^ 2))) 0 0 := by
      have h := ((((hasDerivAt_id' (0 : ℝ)).mul_const (v 0)).pow 2).add
        (((hasDerivAt_id' (0 : ℝ)).mul_const (v 1)).pow 2)).const_sub 1
      simpa using h
    refine ((hn.div hq (by simp)).congr_deriv (by simp)).congr_of_eventuallyEq
      (.of_forall fun t ↦ rfl)
  refine hasFDerivWithinAt_univ.1 (hasFDerivWithinAt_euclidean.2 fun i ↦ ?_)
  refine HasFDerivWithinAt.congr_fderiv
    (f' := ContinuousLinearMap.toSpanSingleton ℝ ((!₂[2 * v 0, 2 * v 1, 0] : E3) i))
    (hasFDerivWithinAt_univ.2 ?_) (by ext; simp)
  show HasDerivAt (fun t : ℝ ↦ embedding (0 + t • v) i) ((!₂[2 * v 0, 2 * v 1, 0] : E3) i) 0
  fin_cases i
  · simpa [embedding] using hh (v 0)
  · simpa [embedding] using hh (v 1)
  · simpa [embedding] using h2

/-- At the north pole the parametrisation is positive. -/
private lemma preservesOrientationAt_point_zero :
    PreservesOrientationAt (standardOrientation 2) (ManifoldOrientation.sphere 2) point 0 := by
  have : Fact (finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set D := (differential (𝓡 2) (𝓡 2) point (0 : E2)).toLinearMap with hD
  have hN : (point 0 : E3) = !₂[0, 0, 1] := by
    show embedding 0 = _
    ext i; fin_cases i <;> simp [embedding]
  have hcomp : (sphereNormalMap (point 0)).toLinearMap ∘ₗ LinearMap.id.prodMap D =
      poleFrame.toLinearMap := by
    refine LinearMap.ext fun p ↦ ?_
    show p.1 • (point 0 : E3) + differential (𝓡 2) (𝓡 3) (Subtype.val : UnitSphere 2 → E3)
      (point 0) (differential (𝓡 2) (𝓡 2) point (0 : E2) p.2) = _
    have hc := mfderiv_comp (0 : E2) ((contMDiff_coe_sphere (m := ∞) (E := E3)
        (n := 2)).mdifferentiableAt (x := point 0) (by simp))
      (contMDiff_point.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hc
    rw [show differential (𝓡 2) (𝓡 3) (Subtype.val : UnitSphere 2 → E3) (point 0)
      (differential (𝓡 2) (𝓡 2) point (0 : E2) p.2) = fderiv ℝ embedding 0 p.2 from
        (DFunLike.congr_fun hc p.2).symm, fderiv_embedding_zero, hN]
    ext i; fin_cases i <;> simp [poleFrame]
  have h := (preservesOrientation_sphereNormalMap (point 0)).of_comp_left
    (hcomp ▸ preservesOrientation_poleFrame)
  show PreservesOrientation D (euclideanOrientation 2) (sphereTangentOrientation (point 0))
  rcases preservesOrientation_or_neg (A := D) (bijective_differential_point 0)
    (euclideanOrientation 2) (sphereTangentOrientation (point 0)) with h' | h'
  · exact h'
  · have h3 := (preservesOrientation_id realOrientation).prodMap h'
    rw [prodOrientation_neg_right] at h3
    exact absurd h3 h.not_neg

/-- The stereographic coordinates from the south pole preserve orientations. -/
theorem isOrientationPreserving_point :
    IsOrientationPreserving (standardOrientation 2) (ManifoldOrientation.sphere 2) point :=
  fun w ↦ PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun y _ ↦ (contMDiff_point y).of_le (by simp)) (fun y _ ↦ bijective_differential_point y)
    (mem_univ 0) preservesOrientationAt_point_zero (mem_univ w)

end Canon.SpherePlane

end
