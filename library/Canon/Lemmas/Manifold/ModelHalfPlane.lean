/-
The closed half-plane as a manifold with boundary modelled on itself: orientation and edge.
-/
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Orientation

/-!
# The closed half-plane

The model space `ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)`, the closed
half-plane `ℝ × [0, ∞)`, is the simplest surface with boundary. Its boundary is the line
`ModelHalfPlane.edge`, and its tangent spaces are copies of `ℝ¹ × ℝ¹` with the standard basis
`(e₁, e₂)`, where `e₁` spans the edge direction and `e₂` points into the half-plane. This file
computes, with no reference to a notion of this library, how the standard orientation of the
half-plane compares with the orientations of its edge:

* `ModelHalfPlane.orientation_eq_iff_of_outward_last`: completing a basis of the edge by an
  outward vector in the last place gives a positive basis exactly when the edge basis is
  negative;
* `ModelHalfPlane.orientation_eq_iff_of_outward_first`: putting the outward vector in the first
  place gives a positive basis exactly when the edge basis is positive.

So the two usual rules for orienting a boundary differ by a sign on this surface.
-/

open Set Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ModelHalfPlane

/-- The two coordinates on the model tangent space `ℝ¹ × ℝ¹` of the half-plane, as a linear
equivalence. -/
def coordEquiv :
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃ₗ[ℝ] (Fin (1 + 1) → ℝ) where
  toFun v := ![WithLp.ofLp v.1 0, WithLp.ofLp v.2 0]
  map_add' u v := by
    ext i
    fin_cases i <;> rfl
  map_smul' r v := by
    ext i
    fin_cases i <;> rfl
  invFun f := (EuclideanSpace.single (0 : Fin 1) (f 0), EuclideanSpace.single (0 : Fin 1) (f 1))
  left_inv v := by
    refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;>
    · rw [Subsingleton.elim i 0]
      exact PiLp.single_eq_same _ _ _
  right_inv f := by
    ext i
    fin_cases i <;> exact PiLp.single_eq_same _ _ _

/-- The standard basis `(e₁, e₂)` of the model tangent space `ℝ¹ × ℝ¹` of the half-plane: `e₁`
spans the edge direction and `e₂` points into the half-plane. -/
def basis : Basis (Fin (1 + 1)) ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
  Basis.ofEquivFun coordEquiv

/-- The determinant of two vectors of `ℝ¹ × ℝ¹` with respect to the standard basis. -/
theorem det_basis (f : Fin (1 + 1) → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    basis.det f = WithLp.ofLp (f 0).1 0 * WithLp.ofLp (f 1).2 0 -
      WithLp.ofLp (f 1).1 0 * WithLp.ofLp (f 0).2 0 := by
  rw [Basis.det_apply]
  exact Matrix.det_fin_two _

/-- Two vectors of `ℝ¹ × ℝ¹` with nonzero determinant are the vectors of a basis. -/
theorem exists_basis {u v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)}
    (h : WithLp.ofLp u.1 0 * WithLp.ofLp v.2 0 - WithLp.ofLp v.1 0 * WithLp.ofLp u.2 0 ≠ 0) :
    ∃ c : Basis (Fin (1 + 1)) ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
      c 0 = u ∧ c 1 = v := by
  have hb := (basis.is_basis_iff_det (v := ![u, v])).2
    (isUnit_iff_ne_zero.2 (by rw [det_basis]; exact h))
  exact ⟨Basis.mk hb.1 hb.2.ge, by rw [Basis.coe_mk]; rfl, by rw [Basis.coe_mk]; rfl⟩

/-- A basis of `ℝ¹ × ℝ¹` has the orientation of the standard one exactly when its determinant
is positive. -/
theorem orientation_eq_basis_iff
    (c : Basis (Fin (1 + 1)) ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :
    c.orientation = basis.orientation ↔
      0 < WithLp.ofLp (c 0).1 0 * WithLp.ofLp (c 1).2 0 -
        WithLp.ofLp (c 1).1 0 * WithLp.ofLp (c 0).2 0 := by
  rw [eq_comm, Basis.orientation_eq_iff_det_pos, det_basis]

/-- The standard basis of the line. -/
def lineBasis : Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) :=
  (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis

/-- A basis of the line has the orientation of the standard one exactly when its vector has a
positive coordinate. -/
theorem orientation_eq_lineBasis_iff (e : Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1))) :
    e.orientation = lineBasis.orientation ↔ 0 < WithLp.ofLp (e 0) 0 := by
  rw [eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_apply, Matrix.det_unique]
  rfl

/-- A basis of the line has the orientation opposite to the standard one exactly when its vector
has a negative coordinate. -/
theorem orientation_eq_neg_lineBasis_iff (e : Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1))) :
    e.orientation = -lineBasis.orientation ↔ WithLp.ofLp (e 0) 0 < 0 := by
  have hne : WithLp.ofLp (e 0) 0 ≠ 0 := by
    have h := (lineBasis.isUnit_det e).ne_zero
    rwa [Basis.det_apply, Matrix.det_unique] at h
  rw [← Basis.orientation_ne_iff_eq_neg, Ne, orientation_eq_lineBasis_iff, not_lt]
  exact ⟨fun h => lt_of_le_of_ne h hne, le_of_lt⟩

/-- The inclusion of the line as the edge of the closed half-plane. -/
def edge (y : EuclideanSpace ℝ (Fin 1)) :
    ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1) :=
  (y, 0)

/-- In the coordinates of the half-plane the edge inclusion is `x ↦ (x, 0)`. -/
theorem writtenInExtChartAt_edge (y : EuclideanSpace ℝ (Fin 1)) :
    writtenInExtChartAt (𝓡 1) ((𝓡 1).prod (𝓡∂ 1)) y edge =
      fun x => (x, (0 : EuclideanSpace ℝ (Fin 1))) := by
  ext x : 1
  simp only [writtenInExtChartAt, extChartAt, edge, chartAt_self_eq, mfld_simps]
  rfl

/-- The edge inclusion is differentiable. -/
theorem mdifferentiableAt_edge (y : EuclideanSpace ℝ (Fin 1)) :
    MDifferentiableAt (𝓡 1) ((𝓡 1).prod (𝓡∂ 1)) edge y := by
  rw [mdifferentiableAt_iff]
  refine ⟨(continuous_id.prodMk continuous_const).continuousAt, ?_⟩
  rw [writtenInExtChartAt_edge]
  exact (differentiableAt_id.prodMk (differentiableAt_const _)).differentiableWithinAt

/-- The derivative of the edge inclusion carries a vector `v` of the line to `(v, 0)`. -/
theorem mfderiv_edge (y v : EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓡 1) ((𝓡 1).prod (𝓡∂ 1)) edge y v = (v, (0 : EuclideanSpace ℝ (Fin 1))) := by
  rw [(mdifferentiableAt_edge y).mfderiv, writtenInExtChartAt_edge]
  simp only [mfld_simps]
  rw [fderivWithin_univ]
  have h : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) => (x, (0 : EuclideanSpace ℝ (Fin 1))))
      ((ContinuousLinearMap.id ℝ _).prod (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] _)) y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const _ _)
  change (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 1) => (x, (0 : EuclideanSpace ℝ (Fin 1)))) y) v =
    (v, 0)
  rw [h.fderiv]
  rfl

/-- The standard orientation of the closed half-plane: at every point, the orientation of the
standard basis `(e₁, e₂)` of its tangent space. -/
def stdOrientation (x : ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) :
    Orientation ℝ (TangentSpace ((𝓡 1).prod (𝓡∂ 1)) x) (Fin (1 + 1)) :=
  basis.orientation

/-- The standard orientation of the closed half-plane has a continuous positive frame: the two
constant vector fields `e₁` and `e₂`. -/
theorem exists_frame_stdOrientation
    (x₀ : ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) :
    ∃ U ∈ 𝓝 x₀, ∃ v : Fin (1 + 1) → ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1) →
        TangentBundle ((𝓡 1).prod (𝓡∂ 1))
          (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)),
      (∀ i, ContinuousOn (v i) U) ∧ ∃ s : Bool, ∀ x ∈ U,
        ∃ b : Basis (Fin (1 + 1)) ℝ (TangentSpace ((𝓡 1).prod (𝓡∂ 1)) x),
          (∀ i, (v i x).proj = x ∧ b i = (v i x).2) ∧ (b.orientation = stdOrientation x ↔ s) :=
  ⟨univ, Filter.univ_mem, fun i x => ⟨x, basis i⟩,
    fun _ => ((tangentBundleModelSpaceHomeomorph ((𝓡 1).prod (𝓡∂ 1))).symm.continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn, true,
    fun _ _ => ⟨basis, fun _ => ⟨rfl, rfl⟩, iff_of_true rfl rfl⟩⟩

/-- The boundary orientation of the edge with the outward vector last: if a basis `e` of the
line, carried to the half-plane by the edge inclusion and followed by a vector pointing out of
the half-plane, is a basis `c`, then `c` is positive for the standard orientation of the
half-plane exactly when `e` is negative for the standard orientation of the line. -/
theorem orientation_eq_iff_of_outward_last (y : EuclideanSpace ℝ (Fin 1))
    (c : Basis (Fin (1 + 1)) ℝ (TangentSpace ((𝓡 1).prod (𝓡∂ 1)) (edge y)))
    (e : Basis (Fin 1) ℝ (TangentSpace (𝓡 1) y))
    (hc : ∀ i, c (Fin.castSucc i) = mfderiv (𝓡 1) ((𝓡 1).prod (𝓡∂ 1)) edge y (e i))
    (hout : WithLp.ofLp (c (Fin.last 1)).2 0 < 0) :
    c.orientation = stdOrientation (edge y) ↔ e.orientation = -lineBasis.orientation := by
  have h0 : c 0 = (e 0, (0 : EuclideanSpace ℝ (Fin 1))) := (hc 0).trans (mfderiv_edge y (e 0))
  have h1 : WithLp.ofLp (c 1).2 0 < 0 := hout
  have hA : WithLp.ofLp (c 0).1 0 = WithLp.ofLp (e 0) 0 := by rw [h0]
  have hB : WithLp.ofLp (c 0).2 0 = 0 := by rw [h0]; rfl
  have key : 0 < WithLp.ofLp (c 0).1 0 * WithLp.ofLp (c 1).2 0 -
      WithLp.ofLp (c 1).1 0 * WithLp.ofLp (c 0).2 0 ↔ WithLp.ofLp (e 0) 0 < 0 := by
    rw [hA, hB, mul_zero, sub_zero]
    exact ⟨fun h => neg_of_mul_pos_left h h1.le, fun h => mul_pos_of_neg_of_neg h h1⟩
  exact ((orientation_eq_basis_iff c).trans key).trans (orientation_eq_neg_lineBasis_iff e).symm

/-- The boundary orientation of the edge with the outward vector first: if a vector pointing out
of the half-plane, followed by a basis `e` of the line carried to the half-plane by the edge
inclusion, is a basis `c`, then `c` is positive for the standard orientation of the half-plane
exactly when `e` is positive for the standard orientation of the line. -/
theorem orientation_eq_iff_of_outward_first (y : EuclideanSpace ℝ (Fin 1))
    (c : Basis (Fin (1 + 1)) ℝ (TangentSpace ((𝓡 1).prod (𝓡∂ 1)) (edge y)))
    (e : Basis (Fin 1) ℝ (TangentSpace (𝓡 1) y))
    (hc : ∀ i, c (Fin.succ i) = mfderiv (𝓡 1) ((𝓡 1).prod (𝓡∂ 1)) edge y (e i))
    (hout : WithLp.ofLp (c 0).2 0 < 0) :
    c.orientation = stdOrientation (edge y) ↔ e.orientation = lineBasis.orientation := by
  have h1 : c 1 = (e 0, (0 : EuclideanSpace ℝ (Fin 1))) := (hc 0).trans (mfderiv_edge y (e 0))
  have hA : WithLp.ofLp (c 1).1 0 = WithLp.ofLp (e 0) 0 := by rw [h1]
  have hB : WithLp.ofLp (c 1).2 0 = 0 := by rw [h1]; rfl
  have key : 0 < WithLp.ofLp (c 0).1 0 * WithLp.ofLp (c 1).2 0 -
      WithLp.ofLp (c 1).1 0 * WithLp.ofLp (c 0).2 0 ↔ 0 < WithLp.ofLp (e 0) 0 := by
    rw [hA, hB, mul_zero, zero_sub, neg_pos]
    exact ⟨fun h => pos_of_mul_neg_left h hout.le, fun h => mul_neg_of_pos_of_neg h hout⟩
  exact ((orientation_eq_basis_iff c).trans key).trans (orientation_eq_lineBasis_iff e).symm

/-- At every point of the edge there is a basis of the tangent plane made of the image of the
standard vector of the line followed by a vector pointing out of the half-plane. -/
theorem exists_basis_outward_last (y : EuclideanSpace ℝ (Fin 1)) :
    ∃ c : Basis (Fin (1 + 1)) ℝ (TangentSpace ((𝓡 1).prod (𝓡∂ 1)) (edge y)),
      (∀ i, c (Fin.castSucc i) = mfderiv (𝓡 1) ((𝓡 1).prod (𝓡∂ 1)) edge y (lineBasis i)) ∧
        WithLp.ofLp (c (Fin.last 1)).2 0 < 0 := by
  obtain ⟨c, h0, h1⟩ := exists_basis
    (u := (EuclideanSpace.single (0 : Fin 1) (1 : ℝ), (0 : EuclideanSpace ℝ (Fin 1))))
    (v := ((0 : EuclideanSpace ℝ (Fin 1)), EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)))
    (by simp)
  refine ⟨c, fun i => ?_, ?_⟩
  · rw [Subsingleton.elim i 0, mfderiv_edge]
    exact h0.trans (by rw [lineBasis, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply])
  · have h : WithLp.ofLp (c 1).2 0 < 0 := by
      rw [h1]
      simp
    exact h

/-- At every point of the edge there is a basis of the tangent plane made of a vector pointing
out of the half-plane followed by the image of the standard vector of the line. -/
theorem exists_basis_outward_first (y : EuclideanSpace ℝ (Fin 1)) :
    ∃ c : Basis (Fin (1 + 1)) ℝ (TangentSpace ((𝓡 1).prod (𝓡∂ 1)) (edge y)),
      (∀ i, c (Fin.succ i) = mfderiv (𝓡 1) ((𝓡 1).prod (𝓡∂ 1)) edge y (lineBasis i)) ∧
        WithLp.ofLp (c 0).2 0 < 0 := by
  obtain ⟨c, h0, h1⟩ := exists_basis
    (u := ((0 : EuclideanSpace ℝ (Fin 1)), EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)))
    (v := (EuclideanSpace.single (0 : Fin 1) (1 : ℝ), (0 : EuclideanSpace ℝ (Fin 1))))
    (by simp)
  refine ⟨c, fun i => ?_, ?_⟩
  · rw [Subsingleton.elim i 0, mfderiv_edge]
    exact h1.trans (by rw [lineBasis, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply])
  · have h : WithLp.ofLp (c 0).2 0 < 0 := by
      rw [h0]
      simp
    exact h

end ModelHalfPlane
