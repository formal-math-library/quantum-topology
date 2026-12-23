import Canon.Lemmas.Tangle.Higher.Framing
import Canon.Lemmas.Tangle.Higher.GaussExamples

/-!
# Framed circles in space and cylinders over framed subsets

Material for the tests of `HigherTangle.Framing` that concern the dimension of the ambient space.

* The unit circle of the horizontal plane of `ℝ³` is framed in codimension two: its Gauss map,
  which sends a point to the plane orthogonal to the tangent line there, is not constant, and it
  is homotopic to the constant map at the horizontal plane, by turning the tangent vector into
  the vertical unit vector.  Inside the plane the same circle has no framing (see
  `HigherTangle.not_exists_homotopy_lineProj_sq`).
* The cylinder over the circle, a surface of `ℝ³`, is framed in codimension one, by turning the
  radial vector into the vertical unit vector.
* The cylinder over any framed subset, along a linear isometric embedding, is framed in the same
  codimension.

## Main definitions

* `HigherTangle.spanProj u`, `HigherTangle.normalProj u`: the orthogonal projections onto the line
  through a non-zero vector `u` and onto the hyperplane orthogonal to it, by their formulas,
  continuous in `u`.
* `HigherTangle.spaceCircle`, `HigherTangle.spaceCircleFraming`: the unit circle of the
  horizontal plane of `ℝ³` and its framing with base plane the horizontal plane.
* `HigherTangle.circleCylinder`, `HigherTangle.circleCylinderFraming`: the cylinder over the
  circle and its framing with base line the vertical axis.
* `HigherTangle.planeInSpace`: the complex plane as the horizontal plane of `ℝ³`; the cylinder
  over its unit circle is `HigherTangle.circleCylinder`.
* `HigherTangle.Framing.cylinder φ F`: the framing of the cylinder over a framed subset.
-/

open scoped ContDiff Topology

namespace HigherTangle

open HigherBord Module

section NormalProj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The operator `w ↦ (⟨u, w⟩ / ‖u‖²) u`: for `u ≠ 0` the orthogonal projection onto the line
through `u`. -/
noncomputable def spanProj (u : E) : E →L[ℝ] E :=
  (‖u‖ ^ 2)⁻¹ • (innerSL ℝ u).smulRight u

/-- `spanProj u` is the orthogonal projection onto the line through `u`. -/
theorem spanProj_eq (u : E) : spanProj u = (ℝ ∙ u).starProjection := by
  ext w
  rw [Submodule.starProjection_singleton]
  simp [spanProj, div_eq_inv_mul, smul_smul]

/-- `spanProj` is continuous along a continuous family of non-zero vectors. -/
theorem continuous_spanProj {X : Type*} [TopologicalSpace X] {f : X → E} (hf : Continuous f)
    (h0 : ∀ x, f x ≠ 0) : Continuous fun x => spanProj (f x) := by
  have h1 : Continuous fun x => (‖f x‖ ^ 2)⁻¹ :=
    (hf.norm.pow 2).inv₀ fun x => pow_ne_zero 2 (norm_ne_zero_iff.2 (h0 x))
  have h2 : Continuous fun x => (innerSL ℝ (f x)).smulRight (f x) :=
    ((ContinuousLinearMap.smulRightL ℝ E E).continuous.comp
      ((innerSL ℝ).continuous.comp hf)).clm_apply hf
  exact h1.smul h2

/-- The operator `w ↦ w - (⟨u, w⟩ / ‖u‖²) u`: for `u ≠ 0` the orthogonal projection onto the
hyperplane orthogonal to `u`. -/
noncomputable def normalProj (u : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - spanProj u

/-- `normalProj u` is the orthogonal projection onto the orthogonal complement of the line
through `u`. -/
theorem normalProj_eq (u : E) : normalProj u = (ℝ ∙ u)ᗮ.starProjection := by
  ext w
  rw [Submodule.starProjection_orthogonal_val, normalProj, spanProj_eq]
  rfl

/-- `normalProj` is continuous along a continuous family of non-zero vectors. -/
theorem continuous_normalProj {X : Type*} [TopologicalSpace X] {f : X → E} (hf : Continuous f)
    (h0 : ∀ x, f x ≠ 0) : Continuous fun x => normalProj (f x) :=
  continuous_const.sub (continuous_spanProj hf h0)

end NormalProj

section SpaceCircle

/-- The unit circle of the horizontal plane of `ℝ³`. -/
def spaceCircle : Set (EuclideanSpace ℝ (Fin 3)) := {v | v 0 ^ 2 + v 1 ^ 2 = 1 ∧ v 2 = 0}

/-- The two equations `x² + y² - 1 = 0` and `z = 0` of the circle. -/
noncomputable def spaceCircleEq (v : EuclideanSpace ℝ (Fin 3)) : Fin 2 → ℝ :=
  ![v 0 ^ 2 + v 1 ^ 2 - 1, v 2]

/-- The derivative of the equations of the circle at `v`: `w ↦ (2 (v₀ w₀ + v₁ w₁), w₂)`. -/
noncomputable def spaceCircleDeriv (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] Fin 2 → ℝ :=
  ContinuousLinearMap.pi
    ![(2 * v 0) • EuclideanSpace.proj (0 : Fin 3) + (2 * v 1) • EuclideanSpace.proj (1 : Fin 3),
      EuclideanSpace.proj (2 : Fin 3)]

/-- The equations of the circle have the derivative `spaceCircleDeriv v` at `v`. -/
theorem hasFDerivAt_spaceCircleEq (v : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt spaceCircleEq (spaceCircleDeriv v) v := by
  rw [hasFDerivAt_pi']
  intro i
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => (x 0 : ℝ))
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) v :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => (x 1 : ℝ))
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) v :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => (x 2 : ℝ))
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) v :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  fin_cases i
  · have := ((h0.pow 2).add (h1.pow 2)).sub_const 1
    refine this.congr_fderiv ?_
    ext w
    simp [spaceCircleDeriv]
  · refine h2.congr_fderiv ?_
    ext w
    simp [spaceCircleDeriv]

/-- The derivative of the equations of the circle at `v` is `spaceCircleDeriv v`. -/
theorem fderiv_spaceCircleEq (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ spaceCircleEq v = spaceCircleDeriv v :=
  (hasFDerivAt_spaceCircleEq v).fderiv

/-- The derivative of the equations of the circle at `v`, in coordinates. -/
theorem spaceCircleDeriv_apply (v w : EuclideanSpace ℝ (Fin 3)) :
    spaceCircleDeriv v w = ![2 * v 0 * w 0 + 2 * v 1 * w 1, w 2] := by
  ext i
  fin_cases i <;> simp [spaceCircleDeriv]

/-- The equations of the circle are smooth. -/
theorem contDiff_spaceCircleEq : ContDiff ℝ ∞ spaceCircleEq := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact (((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.pow 2).add
      ((EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.pow 2)).sub
        contDiff_const
  · exact (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff

/-- The circle is cut out by its two equations, at each of its points. -/
theorem isLocalEquation_spaceCircle {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ spaceCircle) :
    IsLocalEquation spaceCircle v spaceCircleEq := by
  refine ⟨contDiff_spaceCircleEq, fun y => ⟨!₂[y 0 / 2 * v 0, y 0 / 2 * v 1, y 1], ?_⟩,
    Set.univ, isOpen_univ, Set.mem_univ v, ?_⟩
  · rw [fderiv_spaceCircleEq, spaceCircleDeriv_apply]
    ext i
    fin_cases i
    · simp
      linear_combination (y 0) * hv.1
    · simp
  · ext w
    simp only [Set.inter_univ, Set.mem_preimage, Set.mem_singleton_iff, spaceCircle,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      ext i
      fin_cases i <;> simp [spaceCircleEq, h1, h2]
    · intro h
      have h1 := congrFun h 0
      have h2 := congrFun h 1
      simp [spaceCircleEq] at h1 h2
      exact ⟨by linarith, h2⟩

/-- The tangent vector `(-y, x, 0)` of the circle at `(x, y, 0)`. -/
def spaceCircleTangent (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-v 1, v 0, 0]

/-- The tangent space of the circle at `(x, y, 0)` is the line through `(-y, x, 0)`. -/
theorem tangentSpace_spaceCircle {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ spaceCircle) :
    tangentSpace spaceCircle v = ℝ ∙ spaceCircleTangent v := by
  rw [tangentSpace_eq_ker (isLocalEquation_spaceCircle hv) hv]
  ext w
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  change fderiv ℝ spaceCircleEq v w = 0 ↔ _
  rw [fderiv_spaceCircleEq, spaceCircleDeriv_apply]
  constructor
  · intro h
    have h1 := congrFun h 0
    have h2 := congrFun h 1
    simp at h1 h2
    refine ⟨-v 1 * w 0 + v 0 * w 1, ?_⟩
    ext i
    fin_cases i
    · simp [spaceCircleTangent]
      linear_combination (w 0) * hv.1 - (v 0 / 2) * h1
    · simp [spaceCircleTangent]
      linear_combination (w 1) * hv.1 - (v 1 / 2) * h1
    · simp [spaceCircleTangent, h2]
  · rintro ⟨c, rfl⟩
    ext i
    fin_cases i
    · simp [spaceCircleTangent]
      ring
    · simp [spaceCircleTangent]

/-- The vector `((1 - t) (-y), (1 - t) x, t)`: it turns the tangent vector of the circle at
`(x, y, 0)` into the vertical unit vector. -/
def spaceCircleTurn (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 - t) * -v 1, (1 - t) * v 0, t]

/-- At time `0` the turning vector is the tangent vector. -/
theorem spaceCircleTurn_zero (v : EuclideanSpace ℝ (Fin 3)) :
    spaceCircleTurn v 0 = spaceCircleTangent v := by
  ext i
  fin_cases i <;> simp [spaceCircleTurn, spaceCircleTangent]

/-- At time `1` the turning vector is the vertical unit vector. -/
theorem spaceCircleTurn_one (v : EuclideanSpace ℝ (Fin 3)) :
    spaceCircleTurn v 1 = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [spaceCircleTurn]

/-- The turning vector at a point of the circle never vanishes. -/
theorem spaceCircleTurn_ne_zero {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ spaceCircle) (t : ℝ) :
    spaceCircleTurn v t ≠ 0 := by
  intro h
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) h
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 1) h
  have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 2) h
  simp [spaceCircleTurn] at h0 h1 h2
  subst h2
  simp at h0 h1
  have := hv.1
  rw [h0, h1] at this
  norm_num at this

/-- The turning vector is continuous in the point of the circle and the time together. -/
theorem continuous_spaceCircleTurn :
    Continuous fun p : spaceCircle × unitInterval => spaceCircleTurn (p.1 : _) (p.2 : ℝ) := by
  have hv : ∀ i : Fin 3, Continuous fun p : spaceCircle × unitInterval =>
      ((p.1 : EuclideanSpace ℝ (Fin 3)) i : ℝ) := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
      (continuous_subtype_val.comp continuous_fst)
  have ht : Continuous fun p : spaceCircle × unitInterval => ((p.2 : unitInterval) : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (continuous_const.sub ht).mul (hv 1).neg
  · exact (continuous_const.sub ht).mul (hv 0)
  · exact ht

/-- The plane orthogonal to the third basis vector of `ℝ³` is the horizontal plane: the vectors
whose third coordinate vanishes. -/
theorem mem_orthogonal_span_single_two (w : EuclideanSpace ℝ (Fin 3)) :
    w ∈ (ℝ ∙ EuclideanSpace.single (2 : Fin 3) (1 : ℝ))ᗮ ↔ w 2 = 0 := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [EuclideanSpace.inner_single_left]

open scoped EuclideanSpace in
/-- The round circle in the horizontal plane of `ℝ³` has a framing with base plane the horizontal
plane: the plane at the point `v` and the time `t` is the plane orthogonal to the vector
`spaceCircleTurn v t`, which turns the tangent vector at `v` into the vertical unit vector. -/
noncomputable def spaceCircleFraming :
    Framing (StableFraming.self _) 2 spaceCircle (ℝ ∙ EuclideanSpace.single (2 : Fin 3) (1 : ℝ))ᗮ :=
  Framing.ofEuclidean
    (isSubmanifold := fun v hv => ⟨spaceCircleEq, isLocalEquation_spaceCircle hv⟩)
    (toFun := fun v t => ⟨normalProj (spaceCircleTurn (v : _) (t : ℝ)), by
      rw [normalProj_eq]
      exact isStarProjection_starProjection, by
      rw [normalProj_eq, Submodule.range_starProjection]
      exact Submodule.finrank_orthogonal_span_singleton (spaceCircleTurn_ne_zero v.2 _)⟩)
    (continuous_toFun := Continuous.subtype_mk
      (continuous_normalProj continuous_spaceCircleTurn fun p => spaceCircleTurn_ne_zero p.1.2 _) _)
    (map_zero := fun v => by
      change (normalProj _).range = _
      rw [normalProj_eq, Submodule.range_starProjection, tangentSpace_spaceCircle v.2]
      simp [spaceCircleTurn_zero])
    (map_one := fun v => by
      change (normalProj _).range = _
      rw [normalProj_eq, Submodule.range_starProjection]
      simp [spaceCircleTurn_one])

end SpaceCircle

section CircleCylinder

/-- The cylinder over the unit circle of the horizontal plane of `ℝ³`. -/
def circleCylinder : Set (EuclideanSpace ℝ (Fin 3)) := {v | v 0 ^ 2 + v 1 ^ 2 = 1}

/-- The equation `x² + y² - 1 = 0` of the cylinder. -/
noncomputable def circleCylinderEq (v : EuclideanSpace ℝ (Fin 3)) : Fin 1 → ℝ :=
  fun _ => v 0 ^ 2 + v 1 ^ 2 - 1

/-- The derivative of the equation of the cylinder at `v`: `w ↦ 2 (v₀ w₀ + v₁ w₁)`. -/
noncomputable def circleCylinderDeriv (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] Fin 1 → ℝ :=
  ContinuousLinearMap.pi fun _ =>
    (2 * v 0) • EuclideanSpace.proj (0 : Fin 3) + (2 * v 1) • EuclideanSpace.proj (1 : Fin 3)

/-- The derivative of the equation of the cylinder at `v` is `circleCylinderDeriv v`. -/
theorem fderiv_circleCylinderEq (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ circleCylinderEq v = circleCylinderDeriv v := by
  refine HasFDerivAt.fderiv ?_
  rw [hasFDerivAt_pi']
  intro i
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => (x 0 : ℝ))
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) v :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => (x 1 : ℝ))
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) v :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have := ((h0.pow 2).add (h1.pow 2)).sub_const 1
  refine this.congr_fderiv ?_
  ext w
  simp [circleCylinderDeriv]

/-- The derivative of the equation of the cylinder at `v`, in coordinates. -/
theorem circleCylinderDeriv_apply (v w : EuclideanSpace ℝ (Fin 3)) :
    circleCylinderDeriv v w = fun _ => 2 * v 0 * w 0 + 2 * v 1 * w 1 := by
  ext i
  simp [circleCylinderDeriv]

/-- The cylinder is cut out by its equation, at each of its points. -/
theorem isLocalEquation_circleCylinder {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ circleCylinder) :
    IsLocalEquation circleCylinder v circleCylinderEq := by
  refine ⟨?_, fun y => ⟨!₂[y 0 / 2 * v 0, y 0 / 2 * v 1, 0], ?_⟩,
    Set.univ, isOpen_univ, Set.mem_univ v, ?_⟩
  · rw [contDiff_pi]
    intro i
    exact (((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.pow
      2).add ((EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.pow
        2)).sub contDiff_const
  · rw [fderiv_circleCylinderEq, circleCylinderDeriv_apply]
    ext i
    rw [Subsingleton.elim i 0]
    have hv' : v 0 ^ 2 + v 1 ^ 2 = 1 := hv
    simp
    linear_combination (y 0) * hv'
  · ext w
    simp only [Set.inter_univ, Set.mem_preimage, Set.mem_singleton_iff, circleCylinder,
      Set.mem_ofPred_eq]
    constructor
    · intro h
      ext i
      simp [circleCylinderEq, h]
    · intro h
      have h1 := congrFun h 0
      simp [circleCylinderEq] at h1
      linarith

/-- The radial vector `(x, y, 0)` of the cylinder at `(x, y, z)`. -/
def circleCylinderRadial (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[v 0, v 1, 0]

/-- The tangent space of the cylinder at a point is the plane orthogonal to the radial vector. -/
theorem tangentSpace_circleCylinder {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ circleCylinder) :
    tangentSpace circleCylinder v = (ℝ ∙ circleCylinderRadial v)ᗮ := by
  rw [tangentSpace_eq_ker (isLocalEquation_circleCylinder hv) hv]
  ext w
  rw [LinearMap.mem_ker, Submodule.mem_orthogonal_singleton_iff_inner_right]
  change fderiv ℝ circleCylinderEq v w = 0 ↔ _
  rw [fderiv_circleCylinderEq, circleCylinderDeriv_apply]
  constructor
  · intro h
    have h1 := congrFun h 0
    simp only [PiLp.inner_apply, Fin.sum_univ_three, circleCylinderRadial] at h1 ⊢
    simp at h1 ⊢
    linarith
  · intro h
    ext i
    simp only [PiLp.inner_apply, Fin.sum_univ_three, circleCylinderRadial] at h ⊢
    simp at h ⊢
    linarith

/-- The vector `((1 - t) x, (1 - t) y, t)`: it turns the radial vector of the cylinder at
`(x, y, z)` into the vertical unit vector. -/
def circleCylinderTurn (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 - t) * v 0, (1 - t) * v 1, t]

/-- At time `0` the turning vector is the radial vector. -/
theorem circleCylinderTurn_zero (v : EuclideanSpace ℝ (Fin 3)) :
    circleCylinderTurn v 0 = circleCylinderRadial v := by
  ext i
  fin_cases i <;> simp [circleCylinderTurn, circleCylinderRadial]

/-- At time `1` the turning vector is the vertical unit vector. -/
theorem circleCylinderTurn_one (v : EuclideanSpace ℝ (Fin 3)) :
    circleCylinderTurn v 1 = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [circleCylinderTurn]

/-- The turning vector at a point of the cylinder never vanishes. -/
theorem circleCylinderTurn_ne_zero {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ circleCylinder)
    (t : ℝ) : circleCylinderTurn v t ≠ 0 := by
  intro h
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) h
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 1) h
  have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 2) h
  simp [circleCylinderTurn] at h0 h1 h2
  subst h2
  simp at h0 h1
  have : v 0 ^ 2 + v 1 ^ 2 = 1 := hv
  rw [h0, h1] at this
  norm_num at this

/-- The turning vector is continuous in the point of the cylinder and the time together. -/
theorem continuous_circleCylinderTurn :
    Continuous fun p : circleCylinder × unitInterval =>
      circleCylinderTurn (p.1 : _) (p.2 : ℝ) := by
  have hv : ∀ i : Fin 3, Continuous fun p : circleCylinder × unitInterval =>
      ((p.1 : EuclideanSpace ℝ (Fin 3)) i : ℝ) := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
      (continuous_subtype_val.comp continuous_fst)
  have ht : Continuous fun p : circleCylinder × unitInterval => ((p.2 : unitInterval) : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (continuous_const.sub ht).mul (hv 0)
  · exact (continuous_const.sub ht).mul (hv 1)
  · exact ht

/-- The cylinder over the unit circle has a framing of codimension one with base line the
vertical axis: the line at the point `v` and the time `t` is the line through the vector
`circleCylinderTurn v t`, which turns the radial vector at `v` into the vertical unit vector. -/
noncomputable def circleCylinderFraming :
    Framing (StableFraming.self _) 1 circleCylinder
      (ℝ ∙ EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) :=
  Framing.ofEuclidean
    (isSubmanifold := fun v hv => ⟨circleCylinderEq, isLocalEquation_circleCylinder hv⟩)
    (toFun := fun v t => ⟨spanProj (circleCylinderTurn (v : _) (t : ℝ)), by
      rw [spanProj_eq]
      exact isStarProjection_starProjection, by
      rw [spanProj_eq, Submodule.range_starProjection]
      exact finrank_span_singleton (circleCylinderTurn_ne_zero v.2 _)⟩)
    (continuous_toFun := Continuous.subtype_mk
      (continuous_spanProj continuous_circleCylinderTurn
        fun p => circleCylinderTurn_ne_zero p.1.2 _) _)
    (map_zero := fun v => by
      change (spanProj _).range = _
      rw [spanProj_eq, Submodule.range_starProjection, tangentSpace_circleCylinder v.2,
        Submodule.orthogonal_orthogonal]
      simp [circleCylinderTurn_zero])
    (map_one := fun v => by
      change (spanProj _).range = _
      rw [spanProj_eq, Submodule.range_starProjection]
      simp [circleCylinderTurn_one])

end CircleCylinder

section PlaneInSpace

open ContinuousLinearMap

/-- The complex plane as the horizontal plane of `ℝ³`: the linear isometric embedding
`x + i y ↦ (x, y, 0)`. -/
noncomputable def planeInSpace : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun z := !₂[z.re, z.im, 0]
  map_add' a b := by
    ext i
    fin_cases i <;> simp
  map_smul' r z := by
    ext i
    fin_cases i <;> simp
  norm_map' z := by
    rw [EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq]
    simp [Fin.sum_univ_three]

/-- The adjoint of `planeInSpace` is the projection `(x, y, z) ↦ x + i y`. -/
theorem adjoint_planeInSpace (w : EuclideanSpace ℝ (Fin 3)) :
    adjoint planeInSpace.toContinuousLinearMap w = ⟨w 0, w 1⟩ := by
  refine ext_inner_left ℝ fun z => ?_
  rw [adjoint_inner_right]
  change inner ℝ (!₂[z.re, z.im, 0] : EuclideanSpace ℝ (Fin 3)) w = _
  simp only [PiLp.inner_apply, Fin.sum_univ_three]
  simp

/-- The cylinder over the unit circle of the complex plane, along `planeInSpace`, is the
cylinder `x² + y² = 1` of `ℝ³`. -/
theorem preimage_adjoint_planeInSpace_sphere :
    adjoint planeInSpace.toContinuousLinearMap ⁻¹' Metric.sphere (0 : ℂ) 1 = circleCylinder := by
  ext w
  rw [Set.mem_preimage, mem_sphere_zero_iff_norm, adjoint_planeInSpace,
    Complex.norm_eq_sqrt_sq_add_sq]
  change _ ↔ w 0 ^ 2 + w 1 ^ 2 = 1
  rw [Real.sqrt_eq_one]

end PlaneInSpace

section Cylinder

open ContinuousLinearMap

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']

/-- For a linear isometric embedding `φ` with adjoint `φ*`, the orthogonal complement of the
preimage of a subspace `T` under `φ*` is the image under `φ` of the orthogonal complement of
`T`. -/
theorem orthogonal_comap_adjoint (φ : E →ₗᵢ[ℝ] E') (T : Submodule ℝ E) :
    (T.comap (adjoint φ.toContinuousLinearMap : E' →ₗ[ℝ] E))ᗮ = Tᗮ.map φ.toLinearMap := by
  ext w
  constructor
  · intro hw
    have hw' : ∀ v : E', adjoint φ.toContinuousLinearMap v ∈ T → inner ℝ v w = 0 := fun v hv =>
      (Submodule.mem_orthogonal _ _).1 hw v hv
    have hker : adjoint φ.toContinuousLinearMap
        (w - φ (adjoint φ.toContinuousLinearMap w)) = 0 := by
      rw [map_sub, StarProjection.adjoint_linearIsometry_apply, sub_self]
    have h1 : inner ℝ (w - φ (adjoint φ.toContinuousLinearMap w)) w = 0 :=
      hw' _ (by rw [hker]; exact T.zero_mem)
    have h2 : inner ℝ (w - φ (adjoint φ.toContinuousLinearMap w))
        (φ (adjoint φ.toContinuousLinearMap w)) = 0 := by
      have := adjoint_inner_left φ.toContinuousLinearMap (adjoint φ.toContinuousLinearMap w)
        (w - φ (adjoint φ.toContinuousLinearMap w))
      rw [hker, inner_zero_left] at this
      exact this.symm
    have h3 : w - φ (adjoint φ.toContinuousLinearMap w) = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ), inner_sub_right, h1, h2, sub_zero]
    refine ⟨adjoint φ.toContinuousLinearMap w, ?_, (sub_eq_zero.1 h3).symm⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal]
    intro t ht
    have := hw' (φ t) (by rw [StarProjection.adjoint_linearIsometry_apply]; exact ht)
    rw [adjoint_inner_right]
    exact this
  · rintro ⟨u, hu, rfl⟩
    rw [Submodule.mem_orthogonal]
    intro v hv
    have : inner ℝ (adjoint φ.toContinuousLinearMap v) u = 0 :=
      (Submodule.mem_orthogonal _ _).1 hu _ hv
    rw [adjoint_inner_left] at this
    exact this

/-- The cylinder over a framed subset. Let `φ` be a linear isometric embedding of `E` into `E'`
and `φ*` its adjoint, the orthogonal projection of `E'` onto `E`. A framing of `M ⊆ E` with base
plane `P₀` gives a framing, of the same codimension, of the cylinder `φ*⁻¹(M)` of all points of
`E'` that project into `M`, with base plane `φ(P₀)`: the plane at a point is the image under `φ`
of the plane at its projection. -/
noncomputable def Framing.cylinder (φ : E →ₗᵢ[ℝ] E') {c : ℕ} {M : Set E} {P₀ : Submodule ℝ E}
    (F : Framing (StableFraming.self _) c M P₀) :
    Framing (StableFraming.self _) c (adjoint φ.toContinuousLinearMap ⁻¹' M)
      (P₀.map φ.toLinearMap) :=
  Framing.ofEuclidean
    (isSubmanifold := fun x hx => by
      obtain ⟨G, hG⟩ := F.exists_isLocalEquation _ hx
      refine ⟨G ∘ adjoint φ.toContinuousLinearMap, hG.comp_linear _ fun y => ?_⟩
      obtain ⟨e, he⟩ := hG.2.1 y
      exact ⟨φ e, by rw [StarProjection.adjoint_linearIsometry_apply]; exact he⟩)
    (toFun := fun x t =>
      ⟨φ.toContinuousLinearMap ∘L (F.toFun ⟨_, x.2⟩ t).1 ∘L adjoint φ.toContinuousLinearMap,
        StarProjection.isStarProjection_map φ (F.toFun ⟨_, x.2⟩ t).2.1, by
          rw [StarProjection.finrank_range_map]
          exact (F.toFun ⟨_, x.2⟩ t).2.2⟩)
    (continuous_toFun := by
      have h1 : Continuous fun p : ↥(adjoint φ.toContinuousLinearMap ⁻¹' M) × unitInterval =>
          ((⟨adjoint φ.toContinuousLinearMap (p.1 : E'), p.1.2⟩ : M), p.2) :=
        (Continuous.subtype_mk ((adjoint φ.toContinuousLinearMap).continuous.comp
          (continuous_subtype_val.comp continuous_fst)) _).prodMk continuous_snd
      exact Continuous.subtype_mk ((StarProjection.continuous_map φ).comp
        (continuous_subtype_val.comp (F.continuous_toFun.comp h1))) _)
    (map_zero := fun x => by
      obtain ⟨G, hG⟩ := F.exists_isLocalEquation _ x.2
      have ht := tangentSpace_preimage_linear (N := M) (adjoint φ.toContinuousLinearMap) x.2 hG
        fun y => by
        obtain ⟨e, he⟩ := hG.2.1 y
        exact ⟨φ e, by rw [StarProjection.adjoint_linearIsometry_apply]; exact he⟩
      change (φ.toContinuousLinearMap ∘L (F.toFun ⟨_, x.2⟩ 0).1 ∘L
        adjoint φ.toContinuousLinearMap).range = _
      rw [StarProjection.range_map, ht, orthogonal_comap_adjoint]
      exact congrArg (Submodule.map φ.toLinearMap) (F.map_zero_eq ⟨_, x.2⟩))
    (map_one := fun x => by
      change (φ.toContinuousLinearMap ∘L (F.toFun ⟨_, x.2⟩ 1).1 ∘L
        adjoint φ.toContinuousLinearMap).range = _
      rw [StarProjection.range_map]
      exact congrArg (Submodule.map φ.toLinearMap) (F.map_one ⟨_, x.2⟩))

end Cylinder

end HigherTangle
