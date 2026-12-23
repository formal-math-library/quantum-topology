/-
The oriented frame bundle of the unit sphere as a space of tuples of vectors of Euclidean space.
-/
import Canon.Manifold.Models.BoundaryFrame
import Canon.Lemmas.Manifold.TangentAmbient
import Canon.Lemmas.Manifold.SphereTangent
import Canon.Lemmas.Manifold.PositiveFramesOrthonormal

/-!
# The frames of the sphere read in the ambient space

A positive frame `(e_1, …, e_n)` of the unit sphere `Sⁿ` at a point `x` gives the tuple
`(x, dι e_1, …, dι e_n)` of vectors of `ℝⁿ⁺¹`, where `ι` is the inclusion of the sphere: a
tuple of positive determinant whose first vector has norm one and is orthogonal to the others.
This identifies the oriented frame bundle of the sphere, for its standard orientation, with the
space of such tuples, by a homeomorphism.

## Main definitions

* `Manifold.ClosedBall.SphereFrames n`: the tuples `(x, u_1, …, u_n)` of vectors of `ℝⁿ⁺¹` of
  positive determinant with `‖x‖ = 1` and `u_i` orthogonal to `x`.
* `Manifold.ClosedBall.sphereFrameHomeomorph n`: the homeomorphism from the oriented frame
  bundle of `Sⁿ` to `SphereFrames n`.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Manifold

namespace ClosedBall

variable {n : ℕ}

/-- The frames of the unit sphere `Sⁿ` read in `ℝⁿ⁺¹`: the tuples `(x, u_1, …, u_n)` of vectors
of `ℝⁿ⁺¹` of positive determinant such that `x` has norm one and is orthogonal to every
`u_i`. -/
def SphereFrames (n : ℕ) : Set (Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) :=
  {w | w ∈ PositiveFrames (n + 1) ∧ ‖w 0‖ = 1 ∧ ∀ i : Fin n, inner ℝ (w 0) (w i.succ) = 0}

/-- The position vector followed by the images of the vectors of a positive frame of the sphere
is a frame of the sphere read in `ℝⁿ⁺¹`. -/
theorem boundaryVectors_mem_sphereFrames (p : OrientedFrameBundle (sphereOrientation n)) :
    boundaryVectors n p ∈ SphereFrames n := by
  refine ⟨boundaryVectors_mem p, ?_, fun i => ?_⟩
  · rw [boundaryVectors_zero]
    exact mem_sphere_zero_iff_norm.1 p.1.1.2
  · have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
    rw [boundaryVectors_zero, boundaryVectors_succ]
    have h : mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) p.1.1
        (OrientedFrameBundle.vec p (finCongr finrank_euclideanSpace_fin.symm i)) ∈
        (ℝ ∙ (p.1.1 : EuclideanSpace ℝ (Fin (n + 1))))ᗮ := by
      rw [← range_mvfderiv_subtypeVal (n := n)]
      exact LinearMap.mem_range_self _ _
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 h

namespace SphereFrames

/-- The point of the sphere at which a frame read in `ℝⁿ⁺¹` is based: its first vector. -/
def point (w : SphereFrames n) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨(w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) 0, mem_sphere_zero_iff_norm.2 w.2.2.1⟩

theorem continuous_point : Continuous (point : SphereFrames n → _) :=
  ((continuous_apply 0).comp continuous_subtype_val).subtype_mk _

/-- The vectors after the first of a frame of the sphere read in `ℝⁿ⁺¹` are the images of a
basis of the tangent space of the sphere at its first vector. -/
theorem exists_basis (w : SphereFrames n) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) (point w)),
      ∀ j : Fin n, mvfderiv (𝓡 n) (Subtype.val :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)))
          (point w) (b (finCongr finrank_euclideanSpace_fin.symm j)) =
        (w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) j.succ :=
  exists_basis_tangentSpace_sphere n (point w)
    (fun j => (w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) j.succ)
    ((PositiveFrames.linearIndependent_and_span_eq_top w.2.1).1.comp Fin.succ
      (Fin.succ_injective n)) w.2.2.2

/-- The basis of the tangent space of the sphere whose images are the vectors after the first
of a frame read in `ℝⁿ⁺¹`. -/
def basis (w : SphereFrames n) :
    Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) (point w)) :=
  Classical.choose (exists_basis w)

theorem mvfderiv_basis (w : SphereFrames n) (j : Fin n) :
    mvfderiv (𝓡 n) (Subtype.val :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)))
        (point w) (basis w (finCongr finrank_euclideanSpace_fin.symm j)) =
      (w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) j.succ :=
  Classical.choose_spec (exists_basis w) j

/-- The positive frame of the sphere given by a frame read in `ℝⁿ⁺¹`. -/
def frame (w : SphereFrames n) : OrientedFrameBundle (sphereOrientation n) :=
  ⟨(point w, fun i => ⟨point w, basis w i⟩), basis w, by
    rw [basis_orientation_eq_sphereOrientation_iff]
    simp only [mvfderiv_basis]
    have h : (Fin.cons ((point w : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
        EuclideanSpace ℝ (Fin (n + 1))) fun j : Fin n =>
          (w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) j.succ) =
        (w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) :=
      Fin.cons_self_tail _
    rw [h]
    exact w.2.1, fun _ => rfl⟩

theorem boundaryVectors_frame (w : SphereFrames n) :
    boundaryVectors n (frame w) = (w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · rfl
  · rw [boundaryVectors_succ]
    exact mvfderiv_basis w j

theorem continuous_frame : Continuous (frame : SphereFrames n → _) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  refine Continuous.subtype_mk (continuous_point.prodMk (continuous_pi fun i => ?_)) _
  have hu : Continuous fun w : SphereFrames n =>
      (w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)))
        (finCongr finrank_euclideanSpace_fin i).succ :=
    (continuous_apply _).comp continuous_subtype_val
  refine continuous_totalSpaceMk_of_mvfderiv_eq (I := 𝓡 n)
    (f := (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      EuclideanSpace ℝ (Fin (n + 1)))) (contMDiff_coe_sphere.of_le le_top)
    injective_mvfderiv_subtypeVal_sphere continuous_point hu (fun w => basis w i) fun w => ?_
  have h := mvfderiv_basis w (finCongr finrank_euclideanSpace_fin i)
  have hi : finCongr finrank_euclideanSpace_fin.symm (finCongr finrank_euclideanSpace_fin i) = i :=
    Fin.ext rfl
  rwa [hi] at h

end SphereFrames

/-- The oriented frame bundle of the unit sphere `Sⁿ`, for its standard orientation, is
homeomorphic to the space of the frames of the sphere read in `ℝⁿ⁺¹`: a frame `(e_1, …, e_n)`
at `x` goes to `(x, dι e_1, …, dι e_n)`. -/
def sphereFrameHomeomorph (n : ℕ) :
    OrientedFrameBundle (sphereOrientation n) ≃ₜ SphereFrames n where
  toFun p := ⟨boundaryVectors n p, boundaryVectors_mem_sphereFrames p⟩
  invFun := SphereFrames.frame
  left_inv p := by
    obtain ⟨b, hb, hv⟩ := p.2
    refine Subtype.ext (Prod.ext rfl (funext fun i => ?_))
    rw [hv i]
    refine totalSpace_mk_congr rfl ?_
    have hvec : OrientedFrameBundle.vec p i = b i := by
      change (p.1.2 i).2 = b i
      rw [hv i]
    have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
    have hi : finCongr finrank_euclideanSpace_fin.symm
        (finCongr finrank_euclideanSpace_fin i) = i :=
      Fin.ext rfl
    have h1 : mvfderiv (𝓡 n) (Subtype.val :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)))
        p.1.1 (SphereFrames.basis ⟨boundaryVectors n p, boundaryVectors_mem_sphereFrames p⟩ i) =
        boundaryVectors n p (finCongr finrank_euclideanSpace_fin i).succ := by
      have h := SphereFrames.mvfderiv_basis
        ⟨boundaryVectors n p, boundaryVectors_mem_sphereFrames p⟩
        (finCongr finrank_euclideanSpace_fin i)
      rwa [hi] at h
    rw [boundaryVectors_succ, hi, hvec] at h1
    exact injective_mvfderiv_subtypeVal_sphere p.1.1 h1
  right_inv w := Subtype.ext (SphereFrames.boundaryVectors_frame w)
  continuous_toFun := (continuous_boundaryVectors n).subtype_mk _
  continuous_invFun := SphereFrames.continuous_frame

theorem coe_sphereFrameHomeomorph (p : OrientedFrameBundle (sphereOrientation n)) :
    (sphereFrameHomeomorph n p : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) =
      boundaryVectors n p :=
  rfl

end ClosedBall

end Manifold
