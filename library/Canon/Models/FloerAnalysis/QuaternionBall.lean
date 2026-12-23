/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.EulerStructure.SphereField
import Canon.Lemmas.FloerAnalysis.SpinCFour.Quaternion
import Canon.Lemmas.Manifold.QuaternionFrame
import Canon.Manifold.Models.ClosedBallBoundary

/-!
# Quaternion structures on the four-ball and the Hopf field

Left multiplication by a unit imaginary quaternion squares to `-1` and is positive for the
standard orientation of `ℝ⁴ = ℍ`; it gives the complex structures of the four-ball that are
constant in the coordinates.  On the unit sphere `q ↦ i q` is a field without zeros.

## Main definitions

* `FloerAnalysis.QuaternionModel.fieldOf A`: an endomorphism of `ℝ⁴` as a field on the ball.
* `FloerAnalysis.QuaternionModel.hopfField`: the field `q ↦ i q` of the three-sphere.
-/

open scoped Manifold ContDiff
open Module Manifold

noncomputable section

namespace FloerAnalysis.QuaternionModel

/-- The four-ball. -/
abbrev D4 : Type := Manifold.ClosedBall 4

/-- The three-sphere. -/
abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- An endomorphism of `ℝ⁴` read as a field on the ball through the inclusion in `ℝ⁴`. -/
def fieldOf (A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (x : D4) :
    TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x :=
  (ClosedBall.derivEquiv x).symm.toContinuousLinearMap ∘L A ∘L
    (ClosedBall.derivEquiv x).toContinuousLinearMap

/-- The image in `ℝ⁴` of the value of a field read through the inclusion. -/
theorem derivEquiv_fieldOf (A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (x : D4)
    (v : TangentSpace (𝓡∂ 4) x) :
    ClosedBall.derivEquiv x (fieldOf A x v) = A (ClosedBall.derivEquiv x v) :=
  (ClosedBall.derivEquiv x).apply_symm_apply _

/-- The endomorphisms of a continuous family act continuously on the tangent bundle of the
ball. -/
theorem continuous_fieldOf {A : ℝ → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hA : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 4) => A p.1 p.2) :
    Continuous fun p : ℝ × TangentBundle (𝓡∂ 4) D4 =>
      (⟨p.2.1, fieldOf (A p.1) p.2.1 p.2.2⟩ : TangentBundle (𝓡∂ 4) D4) := by
  have h2 := (ClosedBall.tangentHomeomorph 4).continuous.comp
    (continuous_snd (X := ℝ) (Y := TangentBundle (𝓡∂ 4) D4))
  exact (ClosedBall.tangentHomeomorph 4).symm.continuous.comp
    ((continuous_fst.comp h2).prodMk
      (hA.comp (continuous_fst.prodMk (continuous_snd.comp h2))))

/-- A field of unit quaternion multiplication squares to `-1`. -/
theorem fieldOf_sq {u : Fin 3 → ℝ} (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) (x : D4)
    (v : TangentSpace (𝓡∂ 4) x) :
    fieldOf (mulUnit u) x (fieldOf (mulUnit u) x v) = -v := by
  apply (ClosedBall.derivEquiv x).injective
  rw [derivEquiv_fieldOf, derivEquiv_fieldOf, mulUnit_sq hu]
  exact (map_neg (ClosedBall.derivEquiv x) v).symm

/-- A complex frame of such a field has the standard orientation. -/
theorem orientation_fieldOf (u : Fin 3 → ℝ) (x : D4)
    (b : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) x)) (h1 : b 1 = fieldOf (mulUnit u) x (b 0))
    (h3 : b 3 = fieldOf (mulUnit u) x (b 2)) :
    (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
      (ClosedBall.orientation 4).toFun x := by
  refine (ClosedBall.orientation_eq_iff_det_pos x _).2 ?_
  refine det4_pos u _ ?_ ?_ ?_
  · simp only [Basis.reindex_apply, Equiv.symm_apply_apply, h1]
    exact derivEquiv_fieldOf _ x _
  · simp only [Basis.reindex_apply, Equiv.symm_apply_apply, h3]
    exact derivEquiv_fieldOf _ x _
  · simp only [Basis.reindex_apply, Equiv.symm_apply_apply]
    let e : TangentSpace (𝓡∂ 4) x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (ClosedBall.derivEquiv x).toLinearEquiv
    exact isUnit_iff_ne_zero.1 <| ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.is_basis_iff_det).1
      ⟨(b.map e).linearIndependent, (b.map e).span_eq⟩

/-- The coefficients of `q ↦ i q` in the frame `q i, q j, q k`. -/
def hopfCoeff (q : S3) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q.1 0 ^ 2 + q.1 1 ^ 2 - q.1 2 ^ 2 - q.1 3 ^ 2, 2 * (q.1 1 * q.1 2 - q.1 0 * q.1 3),
    2 * (q.1 1 * q.1 3 + q.1 0 * q.1 2)]

/-- The field `q ↦ i q` of the sphere. -/
def hopfField (q : S3) : TangentSpace (𝓡 3) q :=
  Manifold.quatFrame q (hopfCoeff q)

/-- Seen in `ℝ⁴` the field is `q ↦ i q`. -/
theorem mvfderiv_hopfField (q : S3) :
    mvfderiv (𝓡 3) (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) q (hopfField q) =
      mulI (q : EuclideanSpace ℝ (Fin 4)) := by
  rw [hopfField, mvfderiv_coe_quatFrame]
  have h := sum_sq_of_mem_sphere_fin_four q
  set x : EuclideanSpace ℝ (Fin 4) := q.1 with hx
  ext i
  fin_cases i <;>
    simp [quatMul_apply_zero, quatMul_apply_one, quatMul_apply_two, quatMul_apply_three,
      hopfCoeff, mulI_apply, ← hx]
  · linear_combination (-x 1) * h
  · linear_combination (x 0) * h
  · linear_combination (-x 3) * h
  · linear_combination (x 2) * h

/-- The field `q ↦ i q` is a relative vector field. -/
theorem isRelativeVectorField_hopfField :
    SmoothEulerStructure.IsRelativeVectorField (𝓡 3) hopfField := by
  refine ⟨continuous_quatFrame.comp (continuous_id.prodMk (by fun_prop [hopfCoeff])),
    fun q h => ?_, fun q hq => ?_⟩
  · have h1 := mvfderiv_hopfField q
    rw [h, map_zero] at h1
    have h2 := congrArg mulI h1
    rw [map_zero, mulI_mulI] at h2
    exact ne_zero_of_mem_unit_sphere q (neg_eq_zero.1 h2.symm)
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hq
    exact absurd hq (Set.notMem_empty q)

/-- The derivative of the inclusion of the sphere into the ball, seen in `ℝ⁴`. -/
theorem derivEquiv_incl (q : S3) (v : TangentSpace (𝓡 3) q) :
    ClosedBall.derivEquiv (ClosedBall.sphereInclusion 3 q)
        (mfderiv (𝓡 3) (𝓡∂ 4) (ClosedBall.sphereInclusion 3) q v) =
      mvfderiv (𝓡 3) (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) q v :=
  ClosedBall.mvfderiv_val_mfderiv_sphereInclusion 3 q v

/-- Tangent vectors of the sphere are orthogonal to the position. -/
theorem inner_mvfderiv (q : S3) (v : TangentSpace (𝓡 3) q) :
    inner ℝ (q : EuclideanSpace ℝ (Fin 4))
      (mvfderiv (𝓡 3) (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) q v) = 0 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  refine Submodule.mem_orthogonal_singleton_iff_inner_right.1 ?_
  rw [← range_mvfderiv_subtypeVal (n := 3) q]
  exact ⟨v, rfl⟩

/-- The determinant test of orientation for a basis `(v, e, I e)` with `v` seen as `I q`. -/
theorem orientation_of_frame (q : S3) (b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) q))
    (h0 : mvfderiv (𝓡 3) (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) q (b 0) =
      mulI (q : EuclideanSpace ℝ (Fin 4)))
    (h2 : mvfderiv (𝓡 3) (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) q (b 2) =
      mulI (mvfderiv (𝓡 3) (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) q (b 1))) :
    (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
      (Manifold.sphereOrientation 3).toFun q := by
  refine (basis_orientation_eq_sphereOrientation_iff 3 q _).2 ?_
  have key := sphereForm_ne_zero 3 q
  refine det4_pos (turn 0) _ ?_ ?_ ?_
  · simpa [mulUnit_turn_zero, Basis.reindex_apply] using h0
  · simp only [mulUnit_turn_zero, Basis.reindex_apply, Equiv.symm_apply_apply]
    exact h2
  · intro h
    apply key
    refine AlternatingMap.ext fun w => ?_
    obtain ⟨c, hc⟩ : ∃ c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
        (TangentSpace (𝓡 3) q), c = b.reindex (finCongr finrank_euclideanSpace_fin.symm) :=
      ⟨_, rfl⟩
    rw [(sphereForm 3 q).eq_smul_basis_det c, sphereForm_apply, hc]
    rw [AlternatingMap.smul_apply]
    simp only [Basis.reindex_apply] at h ⊢
    exact mul_eq_zero_of_left h _

end FloerAnalysis.QuaternionModel
