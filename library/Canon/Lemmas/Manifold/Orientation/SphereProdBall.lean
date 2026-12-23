/-
Maps of the product of a sphere with a Euclidean space, and its product orientation.
-/
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold3.FlatCrossing

/-!
# The product orientation of `Sᵏ × ℝᵐ`

The product `Sᵏ × ℝᵐ` of the unit sphere of `ℝᵏ⁺¹` with a Euclidean space carries the product of
the standard orientations.  This file computes the effect on it of two families of maps:

* `Manifold.Orientation.preservesAt_prodMap_sphereEquiv_of_det_pos`,
  `Manifold.Orientation.preservesAt_neg_prodMap_sphereEquiv_of_det_neg`: the map
  `(x, y) ↦ (A x, y)`, for a linear isometry `A` of `ℝᵏ⁺¹`, preserves the orientation when
  `det A > 0` and reverses it when `det A < 0`;
* `Manifold.Orientation.preservesAt_zeroSphereScale_of_pos`,
  `Manifold.Orientation.preservesAt_neg_zeroSphereScale_of_neg`: the map
  `(x, y) ↦ x • (c + a • y)` of `S⁰ × ℝ¹` into the line preserves the orientation when `a > 0` and
  reverses it when `a < 0`.

* `Manifold.Orientation.preservesAt_inl_fst_sphere_zero`,
  `Manifold.Orientation.preservesAt_neg_inl_neg_fst_sphere_zero`: of the two maps of `S⁰ × ℝ⁰`
  onto the first copy of `S⁰` in the disjoint union `S⁰ ⊔ S⁰`, the projection `(x, y) ↦ x`
  preserves the orientation and the map `(x, y) ↦ -x` reverses it.

It also records that two maps of `Sᵏ × ℝᵐ` that agree on `Sᵏ × Dᵐ` agree near every point of its
interior (`Manifold.eventuallyEq_of_eqOn_sphere_prod_closedBall`).
-/

open scoped Manifold Topology ContDiff
open Module Metric

noncomputable section

namespace Manifold

/-! ### Maps that agree on `Sᵏ × Dᵐ` -/

/-- Two maps of `Sᵏ × ℝᵐ` that agree on `Sᵏ × Dᵐ` agree on a neighbourhood of every point
`(x, y)` with `‖y‖ < 1`, that is, of every point of the interior of `Sᵏ × Dᵐ`. -/
theorem eventuallyEq_of_eqOn_sphere_prod_closedBall {k m : ℕ} {X : Type*}
    {F G : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × EuclideanSpace ℝ (Fin m) → X}
    (h : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin m)) 1, F (p.1, p.2) = G (p.1, p.2))
    (x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) {y : EuclideanSpace ℝ (Fin m)}
    (hy : ‖y‖ < 1) : F =ᶠ[𝓝 (x, y)] G := by
  have hU : IsOpen {p : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × EuclideanSpace ℝ (Fin m) |
      p.2 ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1} := isOpen_ball.preimage continuous_snd
  have hx : (x, y) ∈
      {p : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × EuclideanSpace ℝ (Fin m) |
        p.2 ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1} := mem_ball_zero_iff.2 hy
  filter_upwards [hU.mem_nhds hx] with p hp
  exact h (p.1, ⟨p.2, ball_subset_closedBall hp⟩)

/-! ### Isometries of the sphere factor -/

/-- The map `(x, y) ↦ (A x, y)` of `Sᵏ × ℝᵐ`, for a linear isometry `A` of `ℝᵏ⁺¹`, is smooth. -/
theorem contMDiff_prodMap_sphereEquiv (k m : ℕ)
    (A : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1))) :
    ContMDiff ((𝓡 k).prod (𝓡 m)) ((𝓡 k).prod (𝓡 m)) ∞
      (Prod.map (sphereEquiv A) (id : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (k + 1))
  exact ((contMDiff_sphereEquiv (n := k) A).of_le le_top).prodMap contMDiff_id

/-- For a linear isometry `A` of `ℝᵏ⁺¹` of positive determinant, the map `(x, y) ↦ (A x, y)`
preserves the product orientation of `Sᵏ × ℝᵐ` at every point. -/
theorem Orientation.preservesAt_prodMap_sphereEquiv_of_det_pos (k m : ℕ)
    (A : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (hA : 0 < LinearMap.det (A.toLinearEquiv :
      EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1))))
    (p : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × EuclideanSpace ℝ (Fin m)) :
    ((sphereOrientation k).prod (Orientation.euclidean m)).PreservesAt
      ((sphereOrientation k).prod (Orientation.euclidean m))
      (Prod.map (sphereEquiv A) (id : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))) p := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (k + 1))
  exact PreservesAt.prodMap ((preserves_sphereEquiv_iff k A).2 hA p.1)
    (Orientation.preservesAt_id _ p.2)
    ((contMDiff_sphereEquiv (n := k) A).mdifferentiable (by simp) p.1) mdifferentiableAt_id

/-- For a linear isometry `A` of `ℝᵏ⁺¹` of negative determinant, the map `(x, y) ↦ (A x, y)`
reverses the product orientation of `Sᵏ × ℝᵐ` at every point. -/
theorem Orientation.preservesAt_neg_prodMap_sphereEquiv_of_det_neg (k m : ℕ)
    (A : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (hA : LinearMap.det (A.toLinearEquiv :
      EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1))) < 0)
    (p : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × EuclideanSpace ℝ (Fin m)) :
    ((sphereOrientation k).prod (Orientation.euclidean m)).PreservesAt
      (-((sphereOrientation k).prod (Orientation.euclidean m)))
      (Prod.map (sphereEquiv A) (id : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))) p := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (k + 1))
  rw [← neg_prod]
  exact PreservesAt.prodMap ((reverses_sphereEquiv_iff k A).2 hA p.1)
    (Orientation.preservesAt_id _ p.2)
    ((contMDiff_sphereEquiv (n := k) A).mdifferentiable (by simp) p.1) mdifferentiableAt_id

/-- The reflection of `ℝᵏ⁺¹` in the hyperplane orthogonal to a nonzero vector has determinant
`-1`. -/
theorem det_reflection_orthogonal_span_singleton {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (hv : v ≠ 0) :
    LinearMap.det ((Submodule.span ℝ {v})ᗮ.reflection.toLinearEquiv :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = -1 := by
  have h1 := (Submodule.span ℝ {v})ᗮ.det_reflection
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at h1
  exact h1

/-! ### The zero-sphere times the line -/

/-- The coordinate of a point of the zero-sphere `S⁰` of the line is `1` or `-1`. -/
theorem coe_sphere_zero_apply_eq_one_or (x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    (x : EuclideanSpace ℝ (Fin 1)) 0 = 1 ∨ (x : EuclideanSpace ℝ (Fin 1)) 0 = -1 := by
  have h : ‖(x : EuclideanSpace ℝ (Fin 1))‖ = 1 := by simp
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at h
  exact sq_eq_one_iff.1 h

/-- At a point of positive coordinate the zero-sphere carries the sign `+`: its standard
orientation is there the orientation of the empty basis. -/
theorem sphereOrientation_zero_toFun_of_pos (x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
    (hx : 0 < (x : EuclideanSpace ℝ (Fin 1)) 0) :
    (sphereOrientation 0).toFun x = (finBasis ℝ (EuclideanSpace ℝ (Fin 0))).orientation := by
  have h := basis_orientation_eq_sphereOrientation_iff 0 x
    (show Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (TangentSpace (𝓡 0) x) from
      finBasis ℝ (EuclideanSpace ℝ (Fin 0)))
  rw [Basis.det_apply] at h
  simp [Basis.toMatrix_apply] at h
  exact (h.2 hx).symm

/-- At a point of negative coordinate the zero-sphere carries the sign `-`: the reverse of its
standard orientation is there the orientation of the empty basis. -/
theorem neg_sphereOrientation_zero_toFun_of_neg (x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
    (hx : (x : EuclideanSpace ℝ (Fin 1)) 0 < 0) :
    (-sphereOrientation 0).toFun x = (finBasis ℝ (EuclideanSpace ℝ (Fin 0))).orientation := by
  have h := basis_orientation_eq_sphereOrientation_iff 0 x
    (show Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (TangentSpace (𝓡 0) x) from
      finBasis ℝ (EuclideanSpace ℝ (Fin 0)))
  rw [Basis.det_apply] at h
  simp [Basis.toMatrix_apply] at h
  have hne : (sphereOrientation 0).toFun x ≠
      (show Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (TangentSpace (𝓡 0) x) from
        finBasis ℝ (EuclideanSpace ℝ (Fin 0))).orientation :=
    fun h' => absurd (h.1 h'.symm) (not_lt.2 hx.le)
  rw [Orientation.neg_toFun, (Basis.orientation_ne_iff_eq_neg _ _).1 hne]
  exact neg_neg (show _root_.Orientation ℝ (TangentSpace (𝓡 0) x)
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) from
      (finBasis ℝ (EuclideanSpace ℝ (Fin 0))).orientation)

/-- An affine map `y ↦ c + b • y` of the line is differentiable. -/
theorem differentiableAt_affine_line (c : EuclideanSpace ℝ (Fin 1)) (b : ℝ)
    (y : EuclideanSpace ℝ (Fin 1)) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 1) => c + b • y) y := by
  fun_prop

/-- An affine map `y ↦ c + b • y` of the line with `b > 0` preserves the standard orientation. -/
theorem Orientation.euclidean_one_preservesAt_affine_of_pos (c : EuclideanSpace ℝ (Fin 1))
    {b : ℝ} (hb : 0 < b) (y : EuclideanSpace ℝ (Fin 1)) :
    (Orientation.euclidean 1).PreservesAt (Orientation.euclidean 1) (fun y => c + b • y) y := by
  rw [Orientation.euclidean_preservesAt_iff_det_pos]
  have h1 : (fun j => fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) => c + b • y) y
      (EuclideanSpace.single j (1 : ℝ))) = fun j => b • EuclideanSpace.single j (1 : ℝ) := by
    funext j
    have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) => c + b • y)
        (b • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) y :=
      ((hasFDerivAt_id y).const_smul b).const_add c
    rw [h.fderiv]
    rfl
  rw [h1, Basis.det_apply]
  simp [Basis.toMatrix_apply, hb]

/-- An affine map `y ↦ c + b • y` of the line with `b < 0` reverses the standard orientation. -/
theorem Orientation.euclidean_one_preservesAt_neg_affine_of_neg (c : EuclideanSpace ℝ (Fin 1))
    {b : ℝ} (hb : b < 0) (y : EuclideanSpace ℝ (Fin 1)) :
    (Orientation.euclidean 1).PreservesAt (-Orientation.euclidean 1) (fun y => c + b • y) y := by
  refine Orientation.euclidean_preservesAt_neg_of_det_neg ?_
  have h1 : (fun j => fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) => c + b • y) y
      (EuclideanSpace.single j (1 : ℝ))) = fun j => b • EuclideanSpace.single j (1 : ℝ) := by
    funext j
    have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) => c + b • y)
        (b • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) y :=
      ((hasFDerivAt_id y).const_smul b).const_add c
    rw [h.fderiv]
    rfl
  rw [h1, Basis.det_apply]
  simp [Basis.toMatrix_apply, hb]

/-- The map `(x, y) ↦ x • (c + a • y)` of `S⁰ × ℝ¹` into the line, where the point `x = ±1` of the
zero-sphere acts through its coordinate: on the sheet `x = 1` it is `y ↦ c + a • y` and on the
sheet `x = -1` it is `y ↦ -c - a • y`. -/
def zeroSphereScale (a : ℝ) (c : EuclideanSpace ℝ (Fin 1)) :
    sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 × EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) :=
  fun p => (p.1 : EuclideanSpace ℝ (Fin 1)) 0 • (c + a • p.2)

/-- The value of the map `(x, y) ↦ x • (c + a • y)`. -/
theorem zeroSphereScale_apply (a : ℝ) (c : EuclideanSpace ℝ (Fin 1))
    (p : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 × EuclideanSpace ℝ (Fin 1)) :
    zeroSphereScale a c p = (p.1 : EuclideanSpace ℝ (Fin 1)) 0 • (c + a • p.2) := rfl

/-- The map `(x, y) ↦ x • (c + a • y)` of `S⁰ × ℝ¹` is smooth. -/
theorem contMDiff_zeroSphereScale (a : ℝ) (c : EuclideanSpace ℝ (Fin 1)) :
    ContMDiff ((𝓡 0).prod (𝓡 1)) (𝓡 1) ∞ (zeroSphereScale a c) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (0 + 1))
  have h1 : ContMDiff ((𝓡 0).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 × EuclideanSpace ℝ (Fin 1) =>
        (p.1 : EuclideanSpace ℝ (Fin 1)) 0) :=
    ((EuclideanSpace.proj (0 : Fin 1) (𝕜 := ℝ)).contDiff.contMDiff).comp
      ((contMDiff_coe_sphere (n := 0)).comp contMDiff_fst)
  have h2 : ContMDiff ((𝓡 0).prod (𝓡 1)) (𝓡 1) ∞
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 × EuclideanSpace ℝ (Fin 1) =>
        c + a • p.2) :=
    (show ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 1) => c + a • y) by
      fun_prop).contMDiff.comp contMDiff_snd
  exact h1.smul h2

/-- Near a point of the sheet `x = 1` the map `(x, y) ↦ x • (c + a • y)` is `y ↦ c + a • y`. -/
theorem zeroSphereScale_eventuallyEq_of_pos (a : ℝ) (c : EuclideanSpace ℝ (Fin 1))
    (p : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 × EuclideanSpace ℝ (Fin 1))
    (hp : 0 < (p.1 : EuclideanSpace ℝ (Fin 1)) 0) :
    (fun y : EuclideanSpace ℝ (Fin 1) => c + a • y) ∘ Prod.snd =ᶠ[𝓝 p] zeroSphereScale a c := by
  have hc : Continuous (fun q : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ×
      EuclideanSpace ℝ (Fin 1) => (q.1 : EuclideanSpace ℝ (Fin 1)) 0) :=
    (EuclideanSpace.proj (0 : Fin 1) (𝕜 := ℝ)).continuous.comp
      (continuous_subtype_val.comp continuous_fst)
  filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hp] with q hq
  rcases coe_sphere_zero_apply_eq_one_or q.1 with h | h
  · simp [zeroSphereScale_apply, h]
  · rw [h] at hq
    norm_num at hq

/-- Near a point of the sheet `x = -1` the map `(x, y) ↦ x • (c + a • y)` is
`y ↦ -c + (-a) • y`. -/
theorem zeroSphereScale_eventuallyEq_of_neg (a : ℝ) (c : EuclideanSpace ℝ (Fin 1))
    (p : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 × EuclideanSpace ℝ (Fin 1))
    (hp : (p.1 : EuclideanSpace ℝ (Fin 1)) 0 < 0) :
    (fun y : EuclideanSpace ℝ (Fin 1) => -c + (-a) • y) ∘ Prod.snd =ᶠ[𝓝 p]
      zeroSphereScale a c := by
  have hc : Continuous (fun q : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ×
      EuclideanSpace ℝ (Fin 1) => (q.1 : EuclideanSpace ℝ (Fin 1)) 0) :=
    (EuclideanSpace.proj (0 : Fin 1) (𝕜 := ℝ)).continuous.comp
      (continuous_subtype_val.comp continuous_fst)
  filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hp] with q hq
  rcases coe_sphere_zero_apply_eq_one_or q.1 with h | h
  · rw [h] at hq
    norm_num at hq
  · simp [zeroSphereScale_apply, h, smul_add]

/-- The projection `S⁰ × ℝ¹ → ℝ¹` preserves orientation on the sheet `x = 1`. -/
theorem Orientation.preservesAt_snd_sphere_zero_of_pos
    (p : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 × EuclideanSpace ℝ (Fin 1))
    (hp : 0 < (p.1 : EuclideanSpace ℝ (Fin 1)) 0) :
    ((sphereOrientation 0).prod (Orientation.euclidean 1)).PreservesAt (Orientation.euclidean 1)
      Prod.snd p :=
  Orientation.preservesAt_snd_of_unique (sphereOrientation 0) (Orientation.euclidean 1) p
    (sphereOrientation_zero_toFun_of_pos p.1 hp)

/-- The projection `S⁰ × ℝ¹ → ℝ¹` reverses orientation on the sheet `x = -1`. -/
theorem Orientation.preservesAt_neg_snd_sphere_zero_of_neg
    (p : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 × EuclideanSpace ℝ (Fin 1))
    (hp : (p.1 : EuclideanSpace ℝ (Fin 1)) 0 < 0) :
    ((sphereOrientation 0).prod (Orientation.euclidean 1)).PreservesAt
      (-Orientation.euclidean 1) Prod.snd p := by
  have h := Orientation.preservesAt_snd_of_unique (-sphereOrientation 0) (Orientation.euclidean 1)
    p (neg_sphereOrientation_zero_toFun_of_neg p.1 hp)
  rw [neg_prod] at h
  exact h.of_neg_left

/-- For `a > 0` the map `(x, y) ↦ x • (c + a • y)` of `S⁰ × ℝ¹` into the line preserves
orientation at every point: on the sheet `x = 1`, of sign `+`, it is increasing, and on the sheet
`x = -1`, of sign `-`, it is decreasing. -/
theorem Orientation.preservesAt_zeroSphereScale_of_pos {a : ℝ} (ha : 0 < a)
    (c : EuclideanSpace ℝ (Fin 1))
    (p : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 × EuclideanSpace ℝ (Fin 1)) :
    ((sphereOrientation 0).prod (Orientation.euclidean 1)).PreservesAt (Orientation.euclidean 1)
      (zeroSphereScale a c) p := by
  rcases coe_sphere_zero_apply_eq_one_or p.1 with h | h
  · have hp : 0 < (p.1 : EuclideanSpace ℝ (Fin 1)) 0 := by rw [h]; norm_num
    refine Orientation.PreservesAt.congr_of_eventuallyEq ?_
      (zeroSphereScale_eventuallyEq_of_pos a c p hp)
    exact (Orientation.euclidean_one_preservesAt_affine_of_pos c ha p.2).comp
      (Orientation.preservesAt_snd_sphere_zero_of_pos p hp)
      (differentiableAt_affine_line c a p.2).mdifferentiableAt mdifferentiableAt_snd
  · have hp : (p.1 : EuclideanSpace ℝ (Fin 1)) 0 < 0 := by rw [h]; norm_num
    refine Orientation.PreservesAt.congr_of_eventuallyEq ?_
      (zeroSphereScale_eventuallyEq_of_neg a c p hp)
    exact (Orientation.euclidean_one_preservesAt_neg_affine_of_neg (-c)
        (neg_lt_zero.2 ha) p.2).of_neg_right.comp
      (Orientation.preservesAt_neg_snd_sphere_zero_of_neg p hp)
      (differentiableAt_affine_line (-c) (-a) p.2).mdifferentiableAt mdifferentiableAt_snd

/-- For `a < 0` the map `(x, y) ↦ x • (c + a • y)` of `S⁰ × ℝ¹` into the line reverses
orientation at every point. -/
theorem Orientation.preservesAt_neg_zeroSphereScale_of_neg {a : ℝ} (ha : a < 0)
    (c : EuclideanSpace ℝ (Fin 1))
    (p : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 × EuclideanSpace ℝ (Fin 1)) :
    ((sphereOrientation 0).prod (Orientation.euclidean 1)).PreservesAt
      (-Orientation.euclidean 1) (zeroSphereScale a c) p := by
  rcases coe_sphere_zero_apply_eq_one_or p.1 with h | h
  · have hp : 0 < (p.1 : EuclideanSpace ℝ (Fin 1)) 0 := by rw [h]; norm_num
    refine Orientation.PreservesAt.congr_of_eventuallyEq ?_
      (zeroSphereScale_eventuallyEq_of_pos a c p hp)
    exact (Orientation.euclidean_one_preservesAt_neg_affine_of_neg c ha p.2).comp
      (Orientation.preservesAt_snd_sphere_zero_of_pos p hp)
      (differentiableAt_affine_line c a p.2).mdifferentiableAt mdifferentiableAt_snd
  · have hp : (p.1 : EuclideanSpace ℝ (Fin 1)) 0 < 0 := by rw [h]; norm_num
    refine Orientation.PreservesAt.congr_of_eventuallyEq ?_
      (zeroSphereScale_eventuallyEq_of_neg a c p hp)
    exact (Orientation.euclidean_one_preservesAt_affine_of_pos (-c)
        (neg_pos.2 ha) p.2).neg_neg.comp
      (Orientation.preservesAt_neg_snd_sphere_zero_of_neg p hp)
      (differentiableAt_affine_line (-c) (-a) p.2).mdifferentiableAt mdifferentiableAt_snd

/-! ### The zero-sphere times a point, and two copies of the zero-sphere -/

/-- The standard orientation of `ℝ⁰` is the orientation of the empty basis. -/
theorem Orientation.euclidean_zero_toFun (y : EuclideanSpace ℝ (Fin 0)) :
    (Orientation.euclidean 0).toFun y = (finBasis ℝ (EuclideanSpace ℝ (Fin 0))).orientation := by
  have h : ∀ b c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (EuclideanSpace ℝ (Fin 0)),
      b = c := fun b c => Basis.eq_of_apply_eq fun i => Subsingleton.elim _ _
  change _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 0))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0)).symm)
      (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.orientation = _
  rw [← Basis.orientation_reindex]
  exact congrArg Basis.orientation (h _ _)

/-- The projection `Sᵏ × ℝ⁰ → Sᵏ` preserves orientation at every point. -/
theorem Orientation.preservesAt_fst_sphere_prod_zero (k : ℕ)
    (o : Orientation (𝓡 k) (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1))
    (p : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × EuclideanSpace ℝ (Fin 0)) :
    (o.prod (Orientation.euclidean 0)).PreservesAt o Prod.fst p := by
  have h1 : (o.prod (Orientation.euclidean 0)).PreservesAt ((Orientation.euclidean 0).prod o)
      Prod.swap p :=
    Orientation.preserves_prod_swap_of_even o (Orientation.euclidean 0)
      (by rw [finrank_euclideanSpace_fin (n := 0)]; simp) p
  have h2 : ((Orientation.euclidean 0).prod o).PreservesAt o Prod.snd p.swap :=
    Orientation.preservesAt_snd_of_unique _ _ _ (Orientation.euclidean_zero_toFun _)
  exact h2.comp h1 mdifferentiableAt_snd (mdifferentiableAt_snd.prodMk mdifferentiableAt_fst)

/-- The projection `S⁰ × ℝ⁰ → S⁰` followed by the inclusion of the first copy of `S⁰` in
`S⁰ ⊔ S⁰` preserves orientation at every point. -/
theorem Orientation.preservesAt_inl_fst_sphere_zero
    (p : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 × EuclideanSpace ℝ (Fin 0)) :
    ((sphereOrientation 0).prod (Orientation.euclidean 0)).PreservesAt
      ((sphereOrientation 0).sum (sphereOrientation 0))
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 × EuclideanSpace ℝ (Fin 0) =>
        (Sum.inl p.1 : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 ⊕
          sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1)) p :=
  (Orientation.preservesAt_inl_comp_iff _ _ _ _ p).2
    (Orientation.preservesAt_fst_sphere_prod_zero 0 (sphereOrientation 0) p)

/-- The antipodal map of the line has determinant `-1`, which is negative. -/
theorem det_neg_euclideanSpace_one_neg :
    LinearMap.det ((LinearIsometryEquiv.neg ℝ
      (E := EuclideanSpace ℝ (Fin (0 + 1)))).toLinearEquiv :
      EuclideanSpace ℝ (Fin (0 + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (0 + 1))) < 0 := by
  have h : ((LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin (0 + 1)))).toLinearEquiv :
      EuclideanSpace ℝ (Fin (0 + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (0 + 1))) =
      (-1 : ℝ) • LinearMap.id := by
    ext v
    simp
  rw [h, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
  norm_num

/-- The map `S⁰ × ℝ⁰ → S⁰ ⊔ S⁰`, `(x, y) ↦ -x` in the first copy, is smooth. -/
theorem contMDiff_inl_neg_fst_sphere_zero :
    ContMDiff ((𝓡 0).prod (𝓡 0)) (𝓡 0) ∞
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 × EuclideanSpace ℝ (Fin 0) =>
        (Sum.inl (sphereEquiv (LinearIsometryEquiv.neg ℝ) p.1) :
          sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 ⊕
            sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1)) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (0 + 1))
  exact ContMDiff.inl.comp (((contMDiff_sphereEquiv (n := 0) _).of_le le_top).comp contMDiff_fst)

/-- The map `S⁰ × ℝ⁰ → S⁰ ⊔ S⁰`, `(x, y) ↦ -x` in the first copy, reverses orientation at every
point. -/
theorem Orientation.preservesAt_neg_inl_neg_fst_sphere_zero
    (p : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 × EuclideanSpace ℝ (Fin 0)) :
    ((sphereOrientation 0).prod (Orientation.euclidean 0)).PreservesAt
      (-((sphereOrientation 0).sum (sphereOrientation 0)))
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 × EuclideanSpace ℝ (Fin 0) =>
        (Sum.inl (sphereEquiv (LinearIsometryEquiv.neg ℝ) p.1) :
          sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 ⊕
            sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1)) p := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (0 + 1))
  have h1 := Orientation.preservesAt_fst_sphere_prod_zero 0 (sphereOrientation 0) p
  have h2 : (sphereOrientation 0).PreservesAt (-sphereOrientation 0)
      (sphereEquiv (LinearIsometryEquiv.neg ℝ)) p.1 :=
    (reverses_sphereEquiv_iff 0 _).2 det_neg_euclideanSpace_one_neg p.1
  rw [Orientation.neg_sum]
  exact (Orientation.preservesAt_inl_comp_iff _ _ _ _ p).2
    (h2.comp h1 ((contMDiff_sphereEquiv (n := 0) _).mdifferentiable (by simp) p.1)
      mdifferentiableAt_fst)

end Manifold
