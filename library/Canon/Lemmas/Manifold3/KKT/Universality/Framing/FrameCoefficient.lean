/-
Framings read in a parametrisation by `ℝ × ℂ`.
-/
import Canon.Lemmas.Gauge.KirkKlassen.TubeIntegral
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Framings read in a parametrisation

A framing of a three-manifold and a parametrisation by `ℝ × ℂ` of an open piece give at each
point a linear map of `ℝ × ℂ`: the coordinates, in the parametrisation, of the vectors of the
framing.  It is smooth where both are, and of positive determinant when both are positive.

## Main definitions and results

* `Manifold3.KKT.frameCoefficient`: the linear map.
* `Manifold3.KKT.contDiffAt_frameCoefficient`, `Manifold3.KKT.det_frameCoefficient_pos`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Module Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.KKT

open Manifold

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

private abbrev V₃ : Type := ℝ × ℂ


variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The vectors of a framing at `κ x`, read in the parametrisation `κ`, as a linear map of
`ℝ × ℂ`. -/
def frameCoefficient (κ : V₃ → M) (σ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (x : V₃) :
    V₃ →L[ℝ] V₃ :=
  (show E₃ →L[ℝ] V₃ from (mfderiv 𝓘(ℝ, V₃) (𝓡 3) κ x).inverse).comp
    ((show E₃ →L[ℝ] E₃ from (σ (κ x)).toLinearMap.toContinuousLinearMap).comp
      (Gauge.tubeCoord.symm : V₃ →L[ℝ] E₃))

variable {κ : V₃ → M} {σ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {x : V₃}

/-- A bijective linear map from `ℝ × ℂ` to three-space is invertible. -/
theorem isInvertible_of_bijective {f : V₃ →L[ℝ] E₃} (h : Bijective f) : f.IsInvertible :=
  ⟨(LinearEquiv.ofBijective (f : V₃ →ₗ[ℝ] E₃) h).toContinuousLinearEquiv, rfl⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential carries the coefficient to the framing. -/
theorem mfderiv_frameCoefficient (hb : Bijective (mfderiv 𝓘(ℝ, V₃) (𝓡 3) κ x)) (v : V₃) :
    (mfderiv 𝓘(ℝ, V₃) (𝓡 3) κ x (frameCoefficient κ σ x v) : E₃) =
      σ (κ x) (Gauge.tubeCoord.symm v) :=
  ContinuousLinearMap.IsInvertible.self_apply_inverse
    (isInvertible_of_bijective (f := mfderiv 𝓘(ℝ, V₃) (𝓡 3) κ x) hb) _

omit [IsManifold (𝓡 3) ∞ M] in
/-- The coefficient is determined by its image under the differential. -/
theorem frameCoefficient_eq_of_mfderiv (hb : Bijective (mfderiv 𝓘(ℝ, V₃) (𝓡 3) κ x))
    (A : V₃ →L[ℝ] V₃)
    (h : ∀ v, (mfderiv 𝓘(ℝ, V₃) (𝓡 3) κ x (A v) : E₃) = σ (κ x) (Gauge.tubeCoord.symm v)) :
    frameCoefficient κ σ x = A :=
  ContinuousLinearMap.ext fun v => hb.1 ((mfderiv_frameCoefficient hb v).trans (h v).symm)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The coefficient of a framing at a point is bijective. -/
theorem bijective_frameCoefficient (hb : Bijective (mfderiv 𝓘(ℝ, V₃) (𝓡 3) κ x)) :
    Bijective (frameCoefficient κ σ x) := by
  have hinj : Injective (frameCoefficient κ σ x) := fun a b h => by
    have := congrArg (fun v => (mfderiv 𝓘(ℝ, V₃) (𝓡 3) κ x v : E₃)) h
    simp only [mfderiv_frameCoefficient hb] at this
    exact Gauge.tubeCoord.symm.injective ((σ (κ x)).injective this)
  exact ⟨hinj, LinearMap.injective_iff_surjective.1
    (show Injective (frameCoefficient κ σ x).toLinearMap from hinj)⟩

/-- The coefficient is smooth where the framing and the parametrisation are. -/
theorem contDiffAt_frameCoefficient {U : Set M} (hU : IsOpen U)
    (hσ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => σ p (EuclideanSpace.single i 1)) U)
    (hx : κ x ∈ U) (hκ : ContMDiffAt 𝓘(ℝ, V₃) (𝓡 3) ∞ κ x)
    (hb : Bijective (mfderiv 𝓘(ℝ, V₃) (𝓡 3) κ x)) :
    ContDiffAt ℝ ∞ (frameCoefficient κ σ) x := by
  suffices h : ∀ v, ContDiffAt ℝ ∞ (fun z => frameCoefficient κ σ z v) x by
    let e := Gauge.tubeCoord.symm.trans (EuclideanSpace.equiv (Fin 3) ℝ)
    let e₂ := (e.arrowCongr (ContinuousLinearEquiv.refl ℝ V₃)).trans
      (ContinuousLinearEquiv.piRing (Fin 3))
    rw [← id_comp (frameCoefficient κ σ), ← e₂.symm_comp_self]
    exact e₂.symm.contDiff.contDiffAt.comp x (contDiffAt_pi.2 fun i => h _)
  intro v
  have hi : ∀ i : Fin 3, ContDiffAt ℝ ∞
      (fun z => frameCoefficient κ σ z (Gauge.tubeCoord (EuclideanSpace.single i 1))) x := by
    intro i
    have h := contMDiffAt_vectorSpace_iff_contDiffAt.1
      ((hσ.contMDiffAt hU hx i).mpullback_vectorField_preimage hκ
        (isInvertible_of_bijective (f := mfderiv 𝓘(ℝ, V₃) (𝓡 3) κ x) hb) (m := ∞) le_rfl)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    show (mfderiv 𝓘(ℝ, V₃) (𝓡 3) κ z).inverse (σ (κ z)
      (Gauge.tubeCoord.symm (Gauge.tubeCoord (EuclideanSpace.single i 1)))) = _
    rw [Gauge.tubeCoord.symm_apply_apply]
    rfl
  have hv : v = ∑ i : Fin 3, (Gauge.tubeCoord.symm v) i •
      Gauge.tubeCoord (EuclideanSpace.single i 1) := by
    conv_lhs => rw [← Gauge.tubeCoord.apply_symm_apply v,
      ← (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr (Gauge.tubeCoord.symm v)]
    simp [map_sum, map_smul, EuclideanSpace.basisFun_apply]
  have he : (fun z => frameCoefficient κ σ z v) = fun z => ∑ i : Fin 3,
      (Gauge.tubeCoord.symm v) i •
        frameCoefficient κ σ z (Gauge.tubeCoord (EuclideanSpace.single i 1)) := funext fun z => by
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul]
  rw [he]
  exact ContDiffAt.sum fun i _ => (hi i).const_smul _

/-- The coordinates `ℝ × ℂ` of three-space carry the standard orientation to the Euclidean
one. -/
theorem reindex_map_tubeCoord_symm :
    _root_.Orientation.reindex ℝ E₃ (finCongr Gauge.tubeCoord.symm.toLinearEquiv.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ V₃)) Gauge.tubeCoord.symm.toLinearEquiv
        stdOrientationRealComplex) = (Orientation.euclidean 3).toFun 0 := by
  rw [stdOrientationRealComplex_eq, ← Basis.orientation_map, ← Basis.orientation_reindex,
    show (Orientation.euclidean 3).toFun 0 = _root_.Orientation.reindex ℝ E₃
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation from rfl,
    ← Basis.orientation_reindex]
  congr 1
  refine Basis.eq_of_apply_eq fun i => ?_
  simp only [Basis.reindex_apply, Basis.map_apply]
  apply Gauge.tubeCoord.injective
  rw [Gauge.tubeCoord_basisFun]
  simp

/-- **The coefficient of a positive framing in a positive parametrisation has positive
determinant.** -/
theorem det_frameCoefficient_pos {o : Manifold.Orientation (𝓡 3) M}
    (hκ : (Manifold.Orientation.ofModel 𝓘(ℝ, V₃) stdOrientationRealComplex).PreservesAt o κ x)
    (hσ : _root_.Orientation.map (Fin (finrank ℝ E₃)) (σ (κ x))
      ((Orientation.euclidean 3).toFun 0) = o.toFun (κ x)) :
    0 < (frameCoefficient κ σ x).det := by
  obtain ⟨A, hA, hAo⟩ := hκ
  have hb : Bijective (mfderiv 𝓘(ℝ, V₃) (𝓡 3) κ x) := by
    rw [show ⇑(mfderiv 𝓘(ℝ, V₃) (𝓡 3) κ x) = ⇑A from funext fun v => (hA v).symm]
    exact A.bijective
  let C : V₃ ≃ₗ[ℝ] V₃ :=
    (Gauge.tubeCoord.symm.toLinearEquiv.trans (σ (κ x))).trans A.symm
  have hC : (C : V₃ →ₗ[ℝ] V₃) = (frameCoefficient κ σ x : V₃ →ₗ[ℝ] V₃) := by
    refine LinearMap.ext fun v => A.injective ?_
    exact (A.apply_symm_apply _).trans ((mfderiv_frameCoefficient hb v).symm.trans (hA _).symm)
  show 0 < LinearMap.det (frameCoefficient κ σ x : V₃ →ₗ[ℝ] V₃)
  rw [← hC]
  refine (_root_.Orientation.map_eq_iff_det_pos stdOrientationRealComplex C (by simp)).1 ?_
  have hCA : C.trans A = Gauge.tubeCoord.symm.toLinearEquiv.trans (σ (κ x)) :=
    LinearEquiv.ext fun v => A.apply_symm_apply _
  have h2 := Orientation.PreservesAt.reindex_map_trans C A C.finrank_eq A.finrank_eq
    (C.trans A).finrank_eq stdOrientationRealComplex
  have h3 := Orientation.PreservesAt.reindex_map_trans Gauge.tubeCoord.symm.toLinearEquiv (σ (κ x))
    Gauge.tubeCoord.symm.toLinearEquiv.finrank_eq rfl
    (C.trans A).finrank_eq stdOrientationRealComplex
  rw [reindex_map_tubeCoord_symm, hσ, Orientation.reindex_finCongr_self, ← hCA] at h3
  have h4 : _root_.Orientation.reindex ℝ V₃ (finCongr C.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ V₃)) C stdOrientationRealComplex) =
      stdOrientationRealComplex :=
    (_root_.Orientation.map _ A).injective
      ((_root_.Orientation.reindex ℝ _ (finCongr A.finrank_eq)).injective
        ((h2.symm.trans h3).trans hAo.symm))
  rwa [Orientation.reindex_finCongr_self] at h4

end Manifold3.KKT

end
