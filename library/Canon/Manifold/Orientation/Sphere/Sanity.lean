/-
Tests for the standard orientation of the sphere.
-/
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Canon.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Knot.StereographicOrientation

/-!
# Tests for `Manifold.sphereOrientation`

The value of the standard orientation of `Sⁿ` at the point `e₀` (on the circle: the
counterclockwise direction; on the 0-sphere: the point `1` is positive and the point `-1`
negative, as for the boundary of the interval `[-1, 1]`), the characterisation of positive
bases by a determinant, the
action of linear isometries (positive determinant preserves, negative reverses; reflections
reverse; the antipodal map preserves exactly in odd dimension), the fact that a sphere of
positive dimension has no orientation besides the standard one and its reverse, the link
with the stereographic picture `S³ = ℝ³ ∪ {∞}`: the standard orientation of the 3-sphere is the
one for which the inverse stereographic projection from `ℝ³` preserves orientation, and the
round sphere of any centre `c` and radius `r > 0` as the image of the unit sphere under
`x ↦ c + r • x`, a map carrying the standard orientation to the boundary orientation of the ball
of centre `c` and radius `r`, outward normal first.
-/

namespace Manifold

open scoped Manifold
open Module

/-- Characterisation: tangent vectors `v₁, …, vₙ` at `x` forming a basis are positively
oriented exactly when the determinant of `x, dι v₁, …, dι vₙ` is positive. -/
theorem sphereOrientation_positive_basis_iff (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) x)) :
    b.orientation = (sphereOrientation n).toFun x ↔
      0 < (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
        (Fin.cons (x : EuclideanSpace ℝ (Fin (n + 1))) fun j : Fin n =>
          mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
            EuclideanSpace ℝ (Fin (n + 1))) x (b (finCongr finrank_euclideanSpace_fin.symm j))) :=
  basis_orientation_eq_sphereOrientation_iff n x b

/-- The convention with the outward normal last: tangent vectors `v₁, …, vₙ` at `x` forming a
basis are positively oriented exactly when `(-1)ⁿ det (dι v₁, …, dι vₙ, x) > 0`.  Putting the
normal last thus gives the same orientation of the spheres of even dimension and the opposite
orientation of the spheres of odd dimension, the circle and the 3-sphere among them. -/
theorem sphereOrientation_positive_basis_iff_normal_last (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) x)) :
    b.orientation = (sphereOrientation n).toFun x ↔
      0 < (-1 : ℝ) ^ n * (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
        (Fin.snoc (fun j : Fin n =>
          mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
            EuclideanSpace ℝ (Fin (n + 1))) x (b (finCongr finrank_euclideanSpace_fin.symm j)))
          (x : EuclideanSpace ℝ (Fin (n + 1)))) :=
  basis_orientation_eq_sphereOrientation_iff_snoc n x b

/-- Value: at the point `e₀` of `Sⁿ`, a basis of the tangent space whose image in `ℝⁿ⁺¹` is
`e₁, …, eₙ`, in this order, is positively oriented. -/
theorem sphereOrientation_positive_basis_at_single (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hx : (x : EuclideanSpace ℝ (Fin (n + 1))) = EuclideanSpace.single 0 1)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) x))
    (hb : ∀ j : Fin n, mvfderiv (𝓡 n) (Subtype.val :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) x
        (b (finCongr finrank_euclideanSpace_fin.symm j)) = EuclideanSpace.single j.succ 1) :
    b.orientation = (sphereOrientation n).toFun x :=
  basis_orientation_eq_sphereOrientation_of_eq_single n x hx b hb

/-- The previous test is not empty: such a basis exists at the point `e₀`. -/
theorem sphereOrientation_exists_basis_at_single (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hx : (x : EuclideanSpace ℝ (Fin (n + 1))) = EuclideanSpace.single 0 1) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) x),
      (∀ j : Fin n, mvfderiv (𝓡 n) (Subtype.val :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) x
          (b (finCongr finrank_euclideanSpace_fin.symm j)) = EuclideanSpace.single j.succ 1) ∧
        b.orientation = (sphereOrientation n).toFun x := by
  obtain ⟨b, hb⟩ := exists_basis_mvfderiv_coe_sphere_eq_single n x hx
  exact ⟨b, hb, basis_orientation_eq_sphereOrientation_of_eq_single n x hx b hb⟩

/-- Value on the circle: at the point `(1, 0)` a tangent vector pointing in the direction
`(0, 1)` is positive, so the circle is oriented counterclockwise. -/
theorem sphereOrientation_circle_counterclockwise
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hx : (x : EuclideanSpace ℝ (Fin 2)) = EuclideanSpace.single 0 1)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (TangentSpace (𝓡 1) x))
    (hb : mvfderiv (𝓡 1) (Subtype.val :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) x
        (b (finCongr finrank_euclideanSpace_fin.symm 0)) = EuclideanSpace.single 1 1) :
    b.orientation = (sphereOrientation 1).toFun x :=
  basis_orientation_eq_sphereOrientation_of_eq_single 1 x hx b fun j => by
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    exact hb

/-- Value on the 0-sphere `{1, -1}` of the line: the empty family, the only basis of the zero
tangent space at a point `x`, is positively oriented exactly when the coordinate of `x` is
positive. -/
theorem sphereOrientation_zero_positive_basis_iff
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (TangentSpace (𝓡 0) x)) :
    b.orientation = (sphereOrientation 0).toFun x ↔ 0 < (x : EuclideanSpace ℝ (Fin 1)) 0 := by
  rw [basis_orientation_eq_sphereOrientation_iff, Basis.det_apply]
  simp [Basis.toMatrix_apply]

/-- The 0-sphere is oriented as the boundary of the interval `[-1, 1]`: the point `1` is
positive and the point `-1` is negative.  At `1` the basis of the tangent space is positively
oriented for the standard orientation, at `-1` for its reverse. -/
theorem sphereOrientation_zero_boundary_interval
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
    (hx : (x : EuclideanSpace ℝ (Fin 1)) = EuclideanSpace.single 0 1)
    (hy : (y : EuclideanSpace ℝ (Fin 1)) = EuclideanSpace.single 0 (-1))
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (TangentSpace (𝓡 0) x))
    (b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (TangentSpace (𝓡 0) y)) :
    b.orientation = (sphereOrientation 0).toFun x ∧
      b'.orientation = (-sphereOrientation 0).toFun y := by
  refine ⟨(sphereOrientation_zero_positive_basis_iff x b).2 (by rw [hx]; simp), ?_⟩
  have hne : (sphereOrientation 0).toFun y ≠ b'.orientation := fun h =>
    absurd ((sphereOrientation_zero_positive_basis_iff y b').1 h.symm) (by rw [hy]; simp)
  rw [Orientation.neg_toFun, (Basis.orientation_ne_iff_eq_neg b' _).1 hne]
  exact (neg_neg b'.orientation).symm

/-- The previous test is not empty: the 0-sphere has the points `1` and `-1`, the first
positive and the second negative. -/
theorem sphereOrientation_zero_exists_positive_negative :
    ∃ (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (TangentSpace (𝓡 0) x))
      (b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (TangentSpace (𝓡 0) y)),
      (x : EuclideanSpace ℝ (Fin 1)) = EuclideanSpace.single 0 1 ∧
        (y : EuclideanSpace ℝ (Fin 1)) = EuclideanSpace.single 0 (-1) ∧
        b.orientation = (sphereOrientation 0).toFun x ∧
        b'.orientation = (-sphereOrientation 0).toFun y := by
  let x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨EuclideanSpace.single 0 (-1), by simp⟩
  obtain ⟨b, -⟩ := exists_basis_tangentSpace_sphere 0 x (fun j => j.elim0)
    linearIndependent_empty_type fun j => j.elim0
  obtain ⟨b', -⟩ := exists_basis_tangentSpace_sphere 0 y (fun j => j.elim0)
    linearIndependent_empty_type fun j => j.elim0
  exact ⟨x, y, b, b', rfl, rfl, sphereOrientation_zero_boundary_interval x y rfl rfl b b'⟩

/-- A linear isometry of `ℝⁿ⁺¹` restricts to an orientation-preserving map of the sphere exactly
when its determinant is positive. -/
theorem sphereOrientation_preserves_isometry_iff (n : ℕ)
    (A : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    (sphereOrientation n).Preserves (sphereOrientation n) (sphereEquiv A) ↔
      0 < LinearMap.det (A.toLinearEquiv :
        EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :=
  preserves_sphereEquiv_iff n A

/-- A linear isometry of `ℝⁿ⁺¹` restricts to an orientation-reversing map of the sphere exactly
when its determinant is negative. -/
theorem sphereOrientation_reverses_isometry_iff (n : ℕ)
    (A : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    (sphereOrientation n).Reverses (sphereOrientation n) (sphereEquiv A) ↔
      LinearMap.det (A.toLinearEquiv :
        EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) < 0 :=
  reverses_sphereEquiv_iff n A

/-- The reflection in the hyperplane orthogonal to a nonzero vector reverses the standard
orientation of the sphere. -/
theorem sphereOrientation_reverses_reflection (n : ℕ) (v : EuclideanSpace ℝ (Fin (n + 1)))
    (hv : v ≠ 0) :
    (sphereOrientation n).Reverses (sphereOrientation n)
      (sphereEquiv (Submodule.span ℝ {v})ᗮ.reflection) := by
  rw [reverses_sphereEquiv_iff]
  have h : LinearMap.det ((Submodule.span ℝ {v})ᗮ.reflection.toLinearEquiv :
      EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) = -1 := by
    have h1 := (Submodule.span ℝ {v})ᗮ.det_reflection
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at h1
    exact h1
  rw [h]
  norm_num

/-- The antipodal map of `Sⁿ` preserves the standard orientation exactly when `n` is odd. -/
theorem sphereOrientation_preserves_antipodal_iff (n : ℕ) :
    (sphereOrientation n).Preserves (sphereOrientation n)
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => -x) ↔ Odd n :=
  preserves_neg_sphereOrientation_iff n

/-- The antipodal map of the 3-sphere preserves the standard orientation. -/
theorem sphereOrientation_three_preserves_antipodal :
    (sphereOrientation 3).Preserves (sphereOrientation 3)
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => -x) :=
  (preserves_neg_sphereOrientation_iff 3).2 (by decide)

/-- The antipodal map of the 2-sphere does not preserve the standard orientation. -/
theorem sphereOrientation_two_not_preserves_antipodal :
    ¬ (sphereOrientation 2).Preserves (sphereOrientation 2)
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => -x) :=
  fun h => absurd ((preserves_neg_sphereOrientation_iff 2).1 h) (by decide)

/-- The sphere is orientable. -/
theorem sphereOrientation_isOrientable (n : ℕ) :
    IsOrientableB (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  isOrientable_sphere n

/-- The standard orientation is not its own reverse. -/
theorem sphereOrientation_ne_neg_self (n : ℕ) : sphereOrientation n ≠ -sphereOrientation n :=
  sphereOrientation_ne_neg n

/-- A sphere of positive dimension has exactly two orientations, the standard one and its
reverse. -/
theorem sphereOrientation_eq_or_eq_neg (n : ℕ) (hn : 1 ≤ n)
    (o : Orientation (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :
    o = sphereOrientation n ∨ o = -sphereOrientation n :=
  eq_sphereOrientation_or_eq_neg n hn o

/-- A map of `ℝⁿ` into `Sⁿ` preserves orientation at a point, for the standard orientations of
`ℝⁿ` and of the sphere, exactly when the image point followed by the partial derivatives of the
map there has positive determinant. -/
theorem sphereOrientation_preservesAt_euclidean_iff (n : ℕ)
    {f : EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    {x : EuclideanSpace ℝ (Fin n)} (hf : MDifferentiableAt (𝓡 n) (𝓡 n) f x) :
    (Orientation.euclidean n).PreservesAt (sphereOrientation n) f x ↔
      0 < (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
        (Fin.cons (f x : EuclideanSpace ℝ (Fin (n + 1))) fun j : Fin n =>
          fderiv ℝ (fun y => (f y : EuclideanSpace ℝ (Fin (n + 1)))) x
            (EuclideanSpace.single j (1 : ℝ))) :=
  preservesAt_euclidean_sphereOrientation_iff n hf

/-- Link with the stereographic picture of the 3-sphere: the inverse stereographic projection
`Knot.stereoInv : ℝ³ → S³` preserves orientation, for the standard orientation of `ℝ³` and the
standard orientation of the 3-sphere. -/
theorem sphereOrientation_three_preserves_stereoInv :
    (Orientation.euclidean 3).Preserves (sphereOrientation 3) Knot.stereoInv :=
  Knot.preserves_stereoInv

/-- The inverse stereographic projection does not reverse orientation. -/
theorem sphereOrientation_three_not_reverses_stereoInv :
    ¬ (Orientation.euclidean 3).Reverses (sphereOrientation 3) Knot.stereoInv :=
  Knot.not_reverses_stereoInv

/-- The standard orientation of the 3-sphere is the only orientation for which the inverse
stereographic projection from `ℝ³` preserves orientation. -/
theorem sphereOrientation_three_eq_iff_preserves_stereoInv
    (o : Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    (Orientation.euclidean 3).Preserves o Knot.stereoInv ↔ o = sphereOrientation 3 :=
  Knot.preserves_stereoInv_iff o

/-- The round sphere of centre `c` and radius `r > 0` is the image of the unit sphere under the
similarity `y ↦ c + r • y` of `ℝⁿ⁺¹`. -/
theorem image_unit_sphere_eq_sphere (n : ℕ) (c : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ}
    (hr : 0 < r) :
    (fun y : EuclideanSpace ℝ (Fin (n + 1)) => c + r • y) '' Metric.sphere 0 1 =
      Metric.sphere c r := by
  ext y
  simp only [Set.mem_image, mem_sphere_iff_norm, sub_zero]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [add_sub_cancel_left, norm_smul, hx, mul_one, Real.norm_of_nonneg hr.le]
  · intro hy
    refine ⟨r⁻¹ • (y - c), ?_, ?_⟩
    · rw [norm_smul, hy, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne']
    · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]

/-- The general round sphere, read as the image of the unit sphere: for a centre `c` and a
radius `r > 0`, a basis `v₁, …, vₙ` of the tangent space of the unit sphere at `x` is positively
oriented exactly when the outward vector `(c + r • x) - c` at the point `c + r • x` of the
sphere of centre `c` and radius `r`, followed by the images of `dι v₁, …, dι vₙ` under the
derivative of the similarity `y ↦ c + r • y`, has positive determinant.  So the similarity
carries the standard orientation to the boundary orientation of the ball of centre `c` and
radius `r`, outward normal first. -/
theorem sphereOrientation_positive_basis_iff_similarity (n : ℕ)
    (c : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ} (hr : 0 < r)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) x)) :
    b.orientation = (sphereOrientation n).toFun x ↔
      0 < (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
        (Fin.cons ((c + r • (x : EuclideanSpace ℝ (Fin (n + 1)))) - c) fun j : Fin n =>
          fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (n + 1)) => c + r • y)
            (x : EuclideanSpace ℝ (Fin (n + 1)))
            (mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
              EuclideanSpace ℝ (Fin (n + 1))) x
                (b (finCongr finrank_euclideanSpace_fin.symm j)))) := by
  rw [basis_orientation_eq_sphereOrientation_iff]
  have hd : ∀ w : EuclideanSpace ℝ (Fin (n + 1)),
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (n + 1)) => c + r • y)
        (x : EuclideanSpace ℝ (Fin (n + 1))) w = r • w := by
    intro w
    have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) => c + r • y)
        (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))))
        (x : EuclideanSpace ℝ (Fin (n + 1))) :=
      ((hasFDerivAt_id _).const_smul r).const_add c
    rw [h.fderiv]
    rfl
  have hcons : (Fin.cons ((c + r • (x : EuclideanSpace ℝ (Fin (n + 1)))) - c) fun j : Fin n =>
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (n + 1)) => c + r • y)
        (x : EuclideanSpace ℝ (Fin (n + 1)))
        (mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
          EuclideanSpace ℝ (Fin (n + 1))) x
            (b (finCongr finrank_euclideanSpace_fin.symm j))) :
        Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) =
      fun i => (fun _ : Fin (n + 1) => r) i •
        (Fin.cons (x : EuclideanSpace ℝ (Fin (n + 1))) fun j : Fin n =>
          mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
            EuclideanSpace ℝ (Fin (n + 1))) x
              (b (finCongr finrank_euclideanSpace_fin.symm j)) :
          Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) i := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero, add_sub_cancel_left]
    · simp only [Fin.cons_succ, hd]
  rw [hcons, AlternatingMap.map_smul_univ, Finset.prod_const, smul_eq_mul]
  exact (mul_pos_iff_of_pos_left (pow_pos hr _)).symm

/-- The circle of centre `c` and radius `r > 0` is run counterclockwise: at its point
`c + r • (1, 0)`, which lies in the direction `(1, 0)` from the centre, the image under the
similarity `y ↦ c + r • y` of a positive tangent vector of the unit circle at `(1, 0)`, one
pointing in the direction `(0, 1)`, is the positive multiple `r • (0, 1)` of `(0, 1)`, and
the outward vector `r • (1, 0)` followed by this image has positive determinant. -/
theorem sphereOrientation_circle_counterclockwise_similarity (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 < r) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hx : (x : EuclideanSpace ℝ (Fin 2)) = EuclideanSpace.single 0 1)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (TangentSpace (𝓡 1) x))
    (hb : mvfderiv (𝓡 1) (Subtype.val :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) x
        (b (finCongr finrank_euclideanSpace_fin.symm 0)) = EuclideanSpace.single 1 1) :
    b.orientation = (sphereOrientation 1).toFun x ∧
      (c + r • (x : EuclideanSpace ℝ (Fin 2))) - c = r • EuclideanSpace.single 0 1 ∧
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) => c + r • y) (x : EuclideanSpace ℝ (Fin 2))
          (mvfderiv (𝓡 1) (Subtype.val :
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) x
              (b (finCongr finrank_euclideanSpace_fin.symm 0))) =
        r • EuclideanSpace.single 1 1 ∧
      0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
        ![r • EuclideanSpace.single 0 1, r • EuclideanSpace.single 1 1] := by
  refine ⟨sphereOrientation_circle_counterclockwise x hx b hb, ?_, ?_, ?_⟩
  · rw [add_sub_cancel_left, hx]
  · have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => c + r • y)
        (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
        (x : EuclideanSpace ℝ (Fin 2)) :=
      ((hasFDerivAt_id _).const_smul r).const_add c
    rw [h.fderiv, hb]
    rfl
  · rw [Module.Basis.det_apply, Matrix.det_fin_two]
    simpa [Module.Basis.toMatrix_apply] using mul_pos hr hr

end Manifold
