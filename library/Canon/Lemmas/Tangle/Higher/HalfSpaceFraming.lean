import Canon.Lemmas.Bordism.Higher.TautologicalBundle
import Canon.Lemmas.Tangle.Higher.TangentSpaceAtKer
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Submanifolds of a half-space: transverse to the boundary, or not

The Euclidean half-space `{x ∈ ℝ^n | 0 ≤ x_0}` is a manifold with boundary, framed by the
identity of `ℝ^n` (the constant framing `HigherTangle.StableFraming.const` that forgets the
trivial stabilising summand).  This file tests the transversality clause of
`HigherTangle.IsLocalEquationAt` on its coordinate hyperplanes.

* For `j ≠ 0` the hyperplane `{x_j = 0}` crosses the boundary transversely: the coordinate `x_j`
  is a local equation at each of its points, on the boundary too; its tangent space is the
  hyperplane `{v_j = 0}`, its Gauss plane is the `j`-th axis, and the constant homotopy frames
  it.
* The boundary `{x_0 = 0}` itself has no transverse local equation of positive codimension at
  any of its points: an equation vanishes along the boundary, so that its derivative kills the
  directions of the boundary, which are the only ones that the transversality clause allows.

## Main definitions

* `HigherTangle.halfSpaceHyperplaneFraming j hj`: the framing of the hyperplane `{x_j = 0}`.

## Main statements

* `HigherTangle.apply_zero_nonneg_of_mem_posTangentConeAt`: the tangent cone of the half-space at
  a boundary point.
* `HigherTangle.isLocalEquationAt_halfSpace_hyperplane`,
  `HigherTangle.tangentSpaceAt_halfSpace_hyperplane`,
  `HigherTangle.gaussPlane_halfSpace_hyperplane`: the hyperplanes `{x_j = 0}`, `j ≠ 0`.
* `HigherTangle.not_isLocalEquationAt_halfSpace_boundary`: the boundary is not transverse to
  itself.
-/

open scoped Manifold ContDiff Topology

open Set Filter

namespace HigherTangle

variable {n : ℕ} [NeZero n]

/-- A vector of the positive tangent cone of the half-space at a boundary point points inwards:
its coordinate `0` is not negative. -/
theorem apply_zero_nonneg_of_mem_posTangentConeAt {p v : EuclideanSpace ℝ (Fin n)}
    (hp : p 0 = 0) (hv : v ∈ posTangentConeAt (range (𝓡∂ n)) p) : 0 ≤ v 0 := by
  obtain ⟨α, l, hl, c, d, -, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hv
  have hcont : Tendsto (fun a => (c a • d a) 0) l (𝓝 (v 0)) :=
    ((EuclideanSpace.proj (0 : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.tendsto
      v).comp hcd
  refine ge_of_tendsto hcont ?_
  filter_upwards [hds] with a ha
  rw [range_modelWithCornersEuclideanHalfSpace] at ha
  have h1 : 0 ≤ (p + d a) 0 := ha
  have h2 : 0 ≤ d a 0 := by
    simpa [hp] using h1
  have h3 : (c a • d a) 0 = (c a : ℝ) * d a 0 := rfl
  rw [h3]
  exact mul_nonneg (c a).2 h2

/-- The chart of the half-space at any point is the inclusion into `ℝ^n`. -/
theorem extChartAt_halfSpace_apply (x y : EuclideanHalfSpace n) :
    extChartAt (𝓡∂ n) x y = y.1 :=
  rfl

/-- The target of the chart of the half-space is the half-space. -/
theorem extChartAt_halfSpace_target (x : EuclideanHalfSpace n) :
    (extChartAt (𝓡∂ n) x).target = {y | 0 ≤ y 0} := by
  rw [extChartAt_target, chartAt_self_eq, OpenPartialHomeomorph.refl_target, preimage_univ,
    univ_inter, range_modelWithCornersEuclideanHalfSpace]

/-- The inverse of the chart of the half-space is the inclusion, on the half-space. -/
theorem extChartAt_halfSpace_symm_apply (x : EuclideanHalfSpace n)
    {y : EuclideanSpace ℝ (Fin n)} (hy : 0 ≤ y 0) :
    ((extChartAt (𝓡∂ n) x).symm y).1 = y := by
  have h : y ∈ (extChartAt (𝓡∂ n) x).target := by
    rw [extChartAt_halfSpace_target]
    exact hy
  exact (extChartAt (𝓡∂ n) x).right_inv h

section Hyperplane

/-- The coordinate `x_j` as a map to `ℝ^1`. -/
noncomputable def coordEq (j : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] Fin 1 → ℝ :=
  ContinuousLinearMap.pi fun _ => (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)

omit [NeZero n] in
/-- The value of `HigherTangle.coordEq`. -/
theorem coordEq_apply (j : Fin n) (y : EuclideanSpace ℝ (Fin n)) (i : Fin 1) :
    coordEq j y i = y j :=
  rfl

/-- For `j ≠ 0`, the coordinate `x_j` is a transverse local equation of the hyperplane
`{x_j = 0}` of the half-space at each of its points, also on the boundary. -/
theorem isLocalEquationAt_halfSpace_hyperplane {j : Fin n} (hj : j ≠ 0)
    (x : EuclideanHalfSpace n) :
    IsLocalEquationAt (𝓡∂ n) {y : EuclideanHalfSpace n | y.1 j = 0} x (coordEq j) := by
  have hcone : ∀ s : ℝ, EuclideanSpace.single j s ∈
      posTangentConeAt (range (𝓡∂ n)) (extChartAt (𝓡∂ n) x x) := by
    intro s
    rw [range_modelWithCornersEuclideanHalfSpace, extChartAt_halfSpace_apply]
    refine mem_posTangentConeAt_of_segment_subset
      ((EuclideanHalfSpace.convex (n := n)).segment_subset x.2 ?_)
    show 0 ≤ (x.1 + EuclideanSpace.single j s) 0
    simpa [hj.symm] using x.2
  refine ⟨(coordEq j).contDiff, fun w => ⟨EuclideanSpace.single j (w 0), hcone _, ?_, ?_⟩, univ,
    isOpen_univ, mem_univ _, ?_⟩
  · have h := hcone (-(w 0))
    rwa [show EuclideanSpace.single j (-(w 0)) = -EuclideanSpace.single j (w 0) by
      ext i; by_cases hi : i = j <;> simp [hi]] at h
  · rw [(coordEq j).fderiv]
    ext i
    rw [Subsingleton.elim i 0]
    simp [coordEq_apply]
  · ext y
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_univ, and_true,
      mem_singleton_iff]
    refine and_congr_left fun h => ?_
    rw [extChartAt_halfSpace_target] at h
    rw [extChartAt_halfSpace_symm_apply x h]
    constructor
    · intro hy
      ext i
      exact hy
    · intro hy
      exact congrFun hy 0

/-- For `j ≠ 0`, the tangent space of the hyperplane `{x_j = 0}` of the half-space at each of
its points is the hyperplane `{v_j = 0}`. -/
theorem tangentSpaceAt_halfSpace_hyperplane {j : Fin n} (hj : j ≠ 0)
    (x : EuclideanHalfSpace n) (hx : x.1 j = 0) :
    tangentSpaceAt (𝓡∂ n) {y : EuclideanHalfSpace n | y.1 j = 0} x =
      LinearMap.ker (coordEq j : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Fin 1 → ℝ) := by
  rw [tangentSpaceAt_eq_ker (show x ∈ {y : EuclideanHalfSpace n | y.1 j = 0} from hx)
    (isLocalEquationAt_halfSpace_hyperplane hj x), (coordEq j).fderiv]

/-- For `j ≠ 0`, the Gauss plane of the hyperplane `{x_j = 0}` of the framed half-space at each
of its points is the `j`-th axis. -/
theorem gaussPlane_halfSpace_hyperplane {j : Fin n} (hj : j ≠ 0)
    (x : EuclideanHalfSpace n) (hx : x.1 j = 0) :
    (StableFraming.const (𝓡∂ n)
        (ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin n)) (Fin 0 → ℝ))).gaussPlane
        {y : EuclideanHalfSpace n | y.1 j = 0} x =
      ℝ ∙ (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n)) := by
  have h : ((tangentSpaceAt (𝓡∂ n) {y : EuclideanHalfSpace n | y.1 j = 0} x).prod ⊤).map
      ((StableFraming.const (𝓡∂ n)
        (ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin n)) (Fin 0 → ℝ))).1 x :
        TangentSpace (𝓡∂ n) x × (Fin 0 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      (ℝ ∙ (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n)))ᗮ := by
    rw [tangentSpaceAt_halfSpace_hyperplane hj x hx]
    ext v
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, EuclideanSpace.inner_single_left]
    constructor
    · rintro ⟨⟨u, w⟩, ⟨hu, -⟩, rfl⟩
      have hu' : coordEq j u = 0 := hu
      have h1 : coordEq j u 0 = 0 := congrFun hu' 0
      show (starRingEnd ℝ) 1 * coordEq j u 0 = 0
      rw [h1, mul_zero]
    · intro hv
      have hv' : (v : EuclideanSpace ℝ (Fin n)) j = 0 := by simpa using hv
      exact ⟨(v, 0), ⟨funext fun _ => hv', Submodule.mem_top⟩, rfl⟩
  rw [StableFraming.gaussPlane, h, Submodule.orthogonal_orthogonal]

/-- For `j ≠ 0`, the hyperplane `{x_j = 0}` of the framed half-space is a framed submanifold of
codimension one: the constant homotopy at the `j`-th axis. -/
noncomputable def halfSpaceHyperplaneFraming {j : Fin n} (hj : j ≠ 0) :
    Framing (StableFraming.const (𝓡∂ n)
        (ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin n)) (Fin 0 → ℝ))) 1
      {y : EuclideanHalfSpace n | y.1 j = 0}
      (ℝ ∙ (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n))) where
  isSubmanifold x _ := ⟨_, isLocalEquationAt_halfSpace_hyperplane hj x⟩
  toFun _ _ := RealGrassmannian.ofSubmodule _ (finrank_span_singleton (by simp))
  continuous_toFun := continuous_const
  map_zero x := by
    rw [RealGrassmannian.toSubmodule_ofSubmodule, gaussPlane_halfSpace_hyperplane hj x.1 x.2]
  map_one _ := RealGrassmannian.toSubmodule_ofSubmodule _ _

end Hyperplane

/-- **The boundary of the half-space is not transverse to itself.**  At a point of the boundary
`{x_0 = 0}` of the half-space, no map to `ℝ^(c+1)` is a transverse local equation of the
boundary: the only directions `v` with `v` and `-v` in the tangent cone are those of the
boundary, and an equation of the boundary has zero derivative along them. -/
theorem not_isLocalEquationAt_halfSpace_boundary (x : EuclideanHalfSpace n) (hx : x.1 0 = 0)
    {c : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin (c + 1) → ℝ) :
    ¬ IsLocalEquationAt (𝓡∂ n) {y : EuclideanHalfSpace n | y.1 0 = 0} x F := by
  rintro ⟨hF, htr, U, hU, hpU, hUeq⟩
  rw [extChartAt_halfSpace_apply] at hpU
  obtain ⟨v, hv, hnv, hvw⟩ := htr fun _ => 1
  rw [extChartAt_halfSpace_apply] at hv hnv hvw
  have hv0 : v 0 = 0 := by
    have h1 := apply_zero_nonneg_of_mem_posTangentConeAt hx hv
    have h2 := apply_zero_nonneg_of_mem_posTangentConeAt hx hnv
    have h3 : (-v) 0 = -(v 0) := rfl
    rw [h3] at h2
    linarith
  -- the equation vanishes along the line through the point with direction `v`
  have hline : ∀ t : ℝ, (x.1 + t • v) 0 = 0 := fun t => by
    show x.1 0 + t * v 0 = 0
    rw [hx, hv0]
    ring
  have hzero : ∀ᶠ t : ℝ in 𝓝 0, F (x.1 + t • v) = 0 := by
    have hcont : Continuous fun t : ℝ => x.1 + t • v := by fun_prop
    have hU' : ∀ᶠ t : ℝ in 𝓝 0, x.1 + t • v ∈ U := by
      refine hcont.continuousAt.eventually_mem (hU.mem_nhds ?_)
      simpa using hpU
    filter_upwards [hU'] with t ht
    have hnn : 0 ≤ (x.1 + t • v) 0 := (hline t).ge
    have hmem : x.1 + t • v ∈
        (extChartAt (𝓡∂ n) x).symm ⁻¹' {y : EuclideanHalfSpace n | y.1 0 = 0} ∩
          (extChartAt (𝓡∂ n) x).target ∩ U := by
      refine ⟨⟨?_, ?_⟩, ht⟩
      · show ((extChartAt (𝓡∂ n) x).symm (x.1 + t • v)).1 0 = 0
        rw [extChartAt_halfSpace_symm_apply x hnn]
        exact hline t
      · rw [extChartAt_halfSpace_target]
        exact hnn
    rw [hUeq] at hmem
    exact hmem.1.1
  -- so its derivative along `v` is zero
  have hd1 : HasDerivAt (fun t : ℝ => F (x.1 + t • v)) (fderiv ℝ F x.1 v) 0 := by
    have hl : HasDerivAt (fun t : ℝ => x.1 + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x.1
    have hFd : HasFDerivAt F (fderiv ℝ F x.1) (x.1 + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      exact (hF.differentiable (by simp) x.1).hasFDerivAt
    exact hFd.comp_hasDerivAt 0 hl
  have hd2 : HasDerivAt (fun t : ℝ => F (x.1 + t • v)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : Fin (c + 1) → ℝ)).congr_of_eventuallyEq hzero
  have h0 : fderiv ℝ F x.1 v = 0 := hd1.unique hd2
  rw [h0] at hvw
  have := congrFun hvw 0
  simp at this

end HigherTangle
