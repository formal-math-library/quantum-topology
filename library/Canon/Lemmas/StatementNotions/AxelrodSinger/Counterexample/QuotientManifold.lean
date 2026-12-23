/-
The quotients of the unit quaternions as closed oriented framed manifolds.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Manifold3.LensSpace.SmoothModel
import Canon.Lemmas.Manifold3.SphereCover
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.BergerMetric
import Canon.Manifold3.RationalHomologySphere

/-!
# The quotients of the unit quaternions

The orbit space of the unit quaternions under left multiplication by a finite subgroup is oriented
by the right-invariant frame and framed by the left-invariant one.  It is a rational homology
sphere.

* `StatementNotions.Berger.quotientManifold`.
* `StatementNotions.Berger.quotientFraming`.
* `StatementNotions.Berger.isRationalHomologySphere_quotientManifold`.

This file contains lemmas and auxiliary definitions only.
-/

open Metric Module Set Filter Gauge.AxelrodSinger StatementNotions.AxelrodSinger
open Manifold3 (SphereQuotient)
open scoped Quaternion Manifold ContDiff Topology

noncomputable section

namespace StatementNotions.Berger

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere Quaternion.lieGroup_three_unitSphere

/-- **The sphere has an orientation for which the right-invariant frame is positive.** -/
theorem exists_orientation_rightFrame : ∃ o : Manifold.Orientation (𝓡 3) S3, ∀ x,
    _root_.Orientation.congr (rightFrame x) ((Manifold.Orientation.euclidean 3).toFun 0) =
      o.toFun x := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))),
      x₀ = (Manifold.Orientation.euclidean 3).toFun 0 := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o : Manifold.Orientation (𝓡 3) S3,
      _root_.Orientation.congr (rightFrame 1) x₀ = o.toFun 1 := by
    have h : ∀ a b : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))), a = b ∨ a = -b := fun a b =>
      a.eq_or_eq_neg b (by simp)
    rcases h (_root_.Orientation.congr (rightFrame 1) x₀) (Quaternion.sphereOrientation.toFun 1)
      with h | h
    · exact ⟨_, h⟩
    · exact ⟨-Quaternion.sphereOrientation, h⟩
  refine ⟨o, fun x => ?_⟩
  rw [← hx₀]
  obtain ⟨A, hA, hAo⟩ := Quaternion.preserves_mul_left o x 1
  have h1 : (rightFrame 1).trans A =
      (turnEquiv x).toLinearEquiv.trans (rightFrame (x * 1)) := LinearEquiv.ext fun a =>
    (hA _).trans (mfderiv_mul_left_rightFrame x 1 a)
  have h2 : _root_.Orientation.congr (turnEquiv x).toLinearEquiv x₀ = x₀ := by
    rw [_root_.Orientation.congr_self]
    exact (_root_.Orientation.map_eq_iff_det_pos _ _ (by simp)).2 ((det_turn x).symm ▸ one_pos)
  have h3 : _root_.Orientation.congr (rightFrame (x * 1)) x₀ = o.toFun (x * 1) := by
    rw [← hAo, ← ho]
    refine Eq.trans ?_ ((_root_.Orientation.congr_trans_apply (rightFrame 1) A x₀))
    rw [h1, _root_.Orientation.congr_trans_apply, h2]
  rwa [mul_one] at h3

variable (Γ : Subgroup S3) [Finite Γ]

/-- The orientation of a quotient of the sphere for which the right-invariant frame is positive. -/
def quotientOrientation : Manifold.Orientation (𝓡 3) (SphereQuotient Γ) :=
  (SphereQuotient.existsUnique_preserves_mk Γ exists_orientation_rightFrame.choose).exists.choose

/-- The right-invariant frame is positive in the quotient. -/
theorem map_eq_quotientOrientation (x : S3)
    (A : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) (SphereQuotient.mk Γ x))
    (hA : ∀ a, A a = mfderiv (𝓡 3) (𝓡 3) (SphereQuotient.mk Γ) x (rightFrame x a)) :
    _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) A
      ((Manifold.Orientation.euclidean 3).toFun 0) =
        (quotientOrientation Γ).toFun (SphereQuotient.mk Γ x) := by
  obtain ⟨D, hD, h⟩ := (SphereQuotient.existsUnique_preserves_mk Γ
    exists_orientation_rightFrame.choose).exists.choose_spec x
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))),
      x₀ = (Manifold.Orientation.euclidean 3).toFun 0 := ⟨_, rfl⟩
  have h1 : A = (rightFrame x).trans D := LinearEquiv.ext fun a => (hA a).trans (hD _).symm
  have h2 : _root_.Orientation.congr (rightFrame x) x₀ =
      exists_orientation_rightFrame.choose.toFun x :=
    hx₀ ▸ exists_orientation_rightFrame.choose_spec x
  rw [← hx₀, ← congr_eq_map, h1, _root_.Orientation.congr_trans_apply, h2]
  exact h

/-- **The quotient of the sphere**, oriented by the right-invariant frame. -/
def quotientManifold : BordismB.ClosedOrientedManifold 3 where
  carrier := SphereQuotient Γ
  isManifold := IsManifold.of_le (n := ω) le_top
  orientation := quotientOrientation Γ

/-- The projection of the sphere onto the quotient. -/
def toQuotient (x : S3) : (quotientManifold Γ).carrier :=
  SphereQuotient.mk Γ x

/-- The projection is a local diffeomorphism. -/
theorem isLocalDiffeomorph_toQuotient : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (toQuotient Γ) :=
  (SphereQuotient.isLocalDiffeomorph_mk Γ).of_le le_top

/-- The projection is onto. -/
theorem surjective_toQuotient : Function.Surjective (toQuotient Γ) :=
  SphereQuotient.mk_surjective Γ

/-- The fibres of the projection are the orbits. -/
theorem toQuotient_eq_iff (x y : S3) :
    toQuotient Γ x = toQuotient Γ y ↔ ∃ γ ∈ Γ, y = γ * x :=
  SphereQuotient.mk_eq_mk_iff Γ

/-- The left-invariant fields give a framing of the quotient. -/
theorem exists_quotientFraming :
    ∃ τ : (p : (quotientManifold Γ).carrier) →
        EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p,
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
        (fun i p => τ p (EuclideanSpace.single i 1)) univ ∧
      ∀ x a, τ (toQuotient Γ x) a =
        mfderiv (𝓡 3) (𝓡 3) (toQuotient Γ) x (rightFrame x (turn x a)) :=
  exists_framing_of_equivariant (isLocalDiffeomorph_toQuotient Γ) (surjective_toQuotient Γ)
    (toQuotient_eq_iff Γ) (B := fun x => (turnEquiv x).toLinearEquiv) contMDiff_turn
    fun γ _ x a => turn_mul γ x a

/-- **The framing of the quotient** by the left-invariant fields. -/
def quotientFraming : (p : (quotientManifold Γ).carrier) →
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p :=
  (exists_quotientFraming Γ).choose

/-- The framing is smooth. -/
theorem isLocalFrameOn_quotientFraming : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i p => quotientFraming Γ p (EuclideanSpace.single i 1)) univ :=
  (exists_quotientFraming Γ).choose_spec.1

/-- **The Berger metric** with fibres of length `t` on a quotient that keeps the fibres. -/
theorem exists_quotientMetric (hΓ : PreservesFibre Γ) {t : ℝ} (ht : 0 < t) :
    ∃ (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : (quotientManifold Γ).carrier => TangentSpace (𝓡 3) x))
      (τ : (p : (quotientManifold Γ).carrier) →
        EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p),
      IsOrthonormalFraming g (quotientManifold Γ).orientation τ ∧
      ∀ x a, τ (toQuotient Γ x) a =
        mfderiv (𝓡 3) (𝓡 3) (toQuotient Γ) x (rightFrame x (shrink t (turn x a))) :=
  exists_bergerMetric (isLocalDiffeomorph_toQuotient Γ) (surjective_toQuotient Γ)
    (toQuotient_eq_iff Γ) hΓ (map_eq_quotientOrientation Γ) ht

/-- **The quotients of the sphere are rational homology spheres.** -/
theorem isRationalHomologySphere_quotientManifold :
    Manifold3.IsRationalHomologySphere (𝓡 3) (quotientManifold Γ).carrier :=
  ⟨finrank_euclideanSpace_fin, inferInstance, inferInstance, inferInstance,
    inferInstanceAs (ConnectedSpace (SphereQuotient Γ)), SphereQuotient.finite_homology_one Γ⟩

end StatementNotions.Berger

end
