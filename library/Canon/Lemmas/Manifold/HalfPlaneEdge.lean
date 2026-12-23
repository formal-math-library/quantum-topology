import Canon.Geometry.Manifold.Orientation
import Canon.Lemmas.Manifold.HalfSpaceCurve

/-!
# The end point of the half-line and the edge of the half-plane

Model manifolds with boundary in dimensions one and two, with constant volume forms on them and
on their boundaries: the half-line `H¹ = [0, ∞)` with end point `0`, and the half-plane
`H² = {x₁ ≥ 0}` with its edge `t ↦ (0, t)`. They serve as worked examples of orientations of a
manifold and of its boundary.
-/

open scoped Manifold ContDiff

namespace Manifold.HalfPlaneEdge

/-- On a model space, viewed as a manifold over itself, the coordinate change between the charts
at two points is the identity on tangent vectors. -/
theorem tangentCoordChange_model {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (x₀ x : H) (v : E) :
    tangentCoordChange I x₀ x x v = v := by
  have h : tangentCoordChange I x₀ x x = tangentCoordChange I x x x := rfl
  rw [h, tangentCoordChange_self (by rw [extChartAt_source]; trivial)]

/-- The `1`-form `dx` on `ℝ¹`: `v ↦ v₁`. -/
noncomputable def lineForm : EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→ₗ[ℝ] ℝ :=
  AlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1) (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 1))

/-- The value of `lineForm` on a vector `v 0` of the line is its coordinate `v 0 0`. -/
theorem lineForm_apply (v : Fin 1 → EuclideanSpace ℝ (Fin 1)) : lineForm v = v 0 0 := rfl

/-- The constant volume form `s · dx` on the half-line `H¹ = [0, ∞)`, for `s ≠ 0`. -/
noncomputable def halfLineForm (s : ℝ) (hs : s ≠ 0) :
    VolumeForm (𝓡∂ 1) (EuclideanHalfSpace 1) 1 where
  toFun _ := s • lineForm
  finrank_eq := finrank_euclideanSpace_fin
  ne_zero _ h := by
    have h1 := DFunLike.congr_fun h fun _ => EuclideanSpace.single 0 1
    change s * lineForm _ = 0 at h1
    rw [lineForm_apply] at h1
    exact hs (by simpa using h1)
  contMDiffOn_coord x₀ v := by
    refine (contMDiffOn_const (c := s * v 0 0)).congr fun x _ => ?_
    simp only [tangentCoordChange_model]
    rfl

/-- At every point, the volume form `halfLineForm s hs` takes a vector `v 0` to `s * v 0 0`. -/
theorem halfLineForm_apply (s : ℝ) (hs : s ≠ 0) (x : EuclideanHalfSpace 1)
    (v : Fin 1 → EuclideanSpace ℝ (Fin 1)) : (halfLineForm s hs).toFun x v = s * v 0 0 := rfl

/-- The constant `0`-form with value `c` on the point `ℝ⁰`, a volume form when `c ≠ 0`. -/
noncomputable def pointForm (c : ℝ) (hc : c ≠ 0) :
    VolumeForm (𝓡 0) (EuclideanSpace ℝ (Fin 0)) (1 - 1) :=
  haveI : IsEmpty (Fin (1 - 1)) := ⟨fun i => i.elim0⟩
  { toFun := fun _ => AlternatingMap.constOfIsEmpty ℝ _ (Fin (1 - 1)) c
    finrank_eq := finrank_euclideanSpace_fin
    ne_zero := fun _ h => hc (by simpa using DFunLike.congr_fun h fun i => i.elim0)
    contMDiffOn_coord := fun _ _ => contMDiffOn_const }

/-- The volume form `pointForm c hc` has the constant value `c`. -/
theorem pointForm_apply (c : ℝ) (hc : c ≠ 0) (y : EuclideanSpace ℝ (Fin 0))
    (w : Fin (1 - 1) → EuclideanSpace ℝ (Fin 0)) : (pointForm c hc).toFun y w = c := rfl

/-- The boundary of the half-line `H¹` is its end point `0`. -/
theorem boundary_halfLine : (𝓡∂ 1).boundary (EuclideanHalfSpace 1) = {0} := by
  ext y
  rw [mem_boundary_euclideanHalfSpace_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    refine Subtype.ext (PiLp.ext fun i => ?_)
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact h
  · rintro rfl
    rfl

/-- The linear map `t ↦ (0, t)` from the line to the plane. -/
noncomputable def edgeLinear : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (0 : Fin 1)).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

/-- The first coordinate of `edgeLinear t` is `0`. -/
theorem edgeLinear_apply_zero (t : EuclideanSpace ℝ (Fin 1)) : edgeLinear t 0 = 0 := by
  simp [edgeLinear]

/-- The second coordinate of `edgeLinear t` is the coordinate of `t`. -/
theorem edgeLinear_apply_one (t : EuclideanSpace ℝ (Fin 1)) : edgeLinear t 1 = t 0 := by
  simp [edgeLinear]

/-- The linear map `edgeLinear` is injective. -/
theorem injective_edgeLinear : Function.Injective edgeLinear := fun t t' h => by
  refine PiLp.ext fun i => ?_
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rw [← edgeLinear_apply_one, h, edgeLinear_apply_one]

/-- The edge of the half-plane `H² = {x₁ ≥ 0}`, parametrised by the line: `t ↦ (0, t)`. -/
noncomputable def edge (t : EuclideanSpace ℝ (Fin 1)) : EuclideanHalfSpace 2 :=
  ⟨edgeLinear t, (edgeLinear_apply_zero t).ge⟩

/-- The point `edge t` of the half-plane is the vector `edgeLinear t`. -/
theorem edge_val (t : EuclideanSpace ℝ (Fin 1)) : (edge t).val = edgeLinear t := rfl

/-- The map `edge` is smooth. -/
theorem contMDiff_edge : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ edge := by
  rw [← contMDiffOn_univ]
  exact contMDiffOn_of_model_comp edgeLinear.contDiff.contMDiff.contMDiffOn

/-- The map `edge` is a topological embedding. -/
theorem isEmbedding_edge : Topology.IsEmbedding edge := by
  have hc : Continuous edge := contMDiff_edge.continuous
  have hl : Function.LeftInverse
      (fun x : EuclideanHalfSpace 2 => ((EuclideanSpace.proj (1 : Fin 2)).smulRight
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) x.val) edge := fun t => by
    refine PiLp.ext fun i => ?_
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp [edge_val, edgeLinear_apply_one]
  exact hl.isEmbedding ((ContinuousLinearMap.continuous _).comp continuous_subtype_val) hc

/-- At every point, `edge` has the manifold derivative `edgeLinear`. -/
theorem hasMFDerivAt_edge (t : EuclideanSpace ℝ (Fin 1)) :
    HasMFDerivAt (𝓡 1) (𝓡∂ 2) edge t edgeLinear :=
  ⟨contMDiff_edge.continuous.continuousAt, edgeLinear.hasFDerivAt.hasFDerivWithinAt⟩

/-- The manifold derivative of `edge` at every point is `edgeLinear`. -/
theorem mfderiv_edge (t : EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓡 1) (𝓡∂ 2) edge t = edgeLinear := (hasMFDerivAt_edge t).mfderiv

/-- The range of `edge` is the boundary of the half-plane `EuclideanHalfSpace 2`. -/
theorem range_edge : Set.range edge = (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  ext x
  rw [mem_boundary_euclideanHalfSpace_iff]
  constructor
  · rintro ⟨t, rfl⟩
    exact edgeLinear_apply_zero t
  · intro h
    refine ⟨EuclideanSpace.single 0 (x.val 1), Subtype.ext (PiLp.ext fun i => ?_)⟩
    fin_cases i
    · exact (edgeLinear_apply_zero _).trans h.symm
    · exact (edgeLinear_apply_one _).trans (by simp)

/-- The `2`-form `dx₁ ∧ dx₂` on the plane: the determinant in the standard basis. -/
noncomputable def planeForm : EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→ₗ[ℝ] ℝ :=
  (PiLp.basisFun 2 ℝ (Fin 2)).det

/-- The value of `planeForm` on the vectors `v 0`, `v 1` is the determinant `v 0 0 * v 1 1 - v 1 0 *
v 0 1`. -/
theorem planeForm_apply (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    planeForm v = v 0 0 * v 1 1 - v 1 0 * v 0 1 := by
  simp [planeForm, Module.Basis.det_apply, Matrix.det_fin_two, Module.Basis.toMatrix_apply]

/-- The constant volume form `s · dx₁ ∧ dx₂` on the half-plane `H² = {x₁ ≥ 0}`, for `s ≠ 0`. -/
noncomputable def halfPlaneForm (s : ℝ) (hs : s ≠ 0) :
    VolumeForm (𝓡∂ 2) (EuclideanHalfSpace 2) 2 where
  toFun _ := s • planeForm
  finrank_eq := finrank_euclideanSpace_fin
  ne_zero _ := smul_ne_zero hs (PiLp.basisFun 2 ℝ (Fin 2)).det_ne_zero
  contMDiffOn_coord x₀ v := by
    refine (contMDiffOn_const (c := s * planeForm v)).congr fun x _ => ?_
    simp only [tangentCoordChange_model]
    rfl

/-- At every point, the volume form `halfPlaneForm s hs` takes the vectors `v 0`, `v 1` to `s` times
their determinant. -/
theorem halfPlaneForm_apply (s : ℝ) (hs : s ≠ 0) (x : EuclideanHalfSpace 2)
    (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    (halfPlaneForm s hs).toFun x v = s * (v 0 0 * v 1 1 - v 1 0 * v 0 1) :=
  congrArg (s * ·) (planeForm_apply v)

/-- The constant volume form `c · dt` on the line `ℝ¹`, for `c ≠ 0`. -/
noncomputable def edgeForm (c : ℝ) (hc : c ≠ 0) :
    VolumeForm (𝓡 1) (EuclideanSpace ℝ (Fin 1)) (2 - 1) where
  toFun _ := c • lineForm
  finrank_eq := finrank_euclideanSpace_fin
  ne_zero _ h := by
    have h1 := DFunLike.congr_fun h fun _ => EuclideanSpace.single 0 1
    change c * lineForm _ = 0 at h1
    rw [lineForm_apply] at h1
    exact hc (by simpa using h1)
  contMDiffOn_coord x₀ v := by
    refine (contMDiffOn_const (c := c * v 0 0)).congr fun x _ => ?_
    simp only [tangentCoordChange_model]
    rfl

/-- At every point, the volume form `edgeForm c hc` takes a vector `w 0` to `c * w 0 0`. -/
theorem edgeForm_apply (c : ℝ) (hc : c ≠ 0) (t : EuclideanSpace ℝ (Fin 1))
    (w : Fin (2 - 1) → EuclideanSpace ℝ (Fin 1)) : (edgeForm c hc).toFun t w = c * w 0 0 := rfl

end Manifold.HalfPlaneEdge
