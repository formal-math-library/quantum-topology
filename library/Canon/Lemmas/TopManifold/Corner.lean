/-
Corners: the boundary of a product of two manifolds with boundary.
-/
import Canon.Lemmas.TopManifold.Boundary

/-!
# The boundary of a product of two manifolds with boundary

The product of a manifold with boundary and a 1-manifold with boundary, such as `D² × [0, 1]`, has
corners along the product of the two boundaries.  Topologically a corner is no different from any
other boundary point: folding the closed quadrant onto the closed half-plane by
`(a, b) ↦ (2ab, a² - b²)` (the squaring map of `ℂ`, up to the names of the coordinates) turns a
product of two charts into the closed half-spaces into a chart into the closed half-space.

## Main results

* `TopManifold.cornerHomeomorph k`: the homeomorphism
  `{p ∈ ℝᵏ | 0 ≤ p 0} × {t ∈ ℝ | 0 ≤ t} ≃ₜ {p ∈ ℝᵏ | 0 ≤ p 0} × ℝ` that straightens the corner.
* `TopManifold.exists_chart_prod_of_halfSpace_charts`: the resulting chart of a product.
* `TopManifold.mem_boundary_prod_iff_of_halfSpace_charts`: a point `(y, x)` is a boundary point
  of `Y × X` exactly when `y` is a boundary point of `Y` or `x` is a boundary point of `X`.
* `TopManifold.boundary_closedBall_prod_unitInterval`,
  `TopManifold.boundary_circle_prod_unitInterval`,
  `TopManifold.boundary_annulus_prod_unitInterval`: values for the cylinder, the annulus and
  the thickened annulus.
-/

open Set Topology

namespace TopManifold

/-! ### Folding the quadrant onto the half-plane -/

/-- First coordinate of the inverse of the folding map `(a, b) ↦ (2ab, a² - b²)` of the closed
quadrant onto the closed half-plane. -/
noncomputable def cornerFst (v u : ℝ) : ℝ := √((√(u ^ 2 + v ^ 2) + u) / 2)

/-- Second coordinate of the inverse of the folding map `(a, b) ↦ (2ab, a² - b²)` of the closed
quadrant onto the closed half-plane. -/
noncomputable def cornerSnd (v u : ℝ) : ℝ := √((√(u ^ 2 + v ^ 2) - u) / 2)

/-- The first coordinate of the unfolded point is nonnegative. -/
theorem cornerFst_nonneg (v u : ℝ) : 0 ≤ cornerFst v u := Real.sqrt_nonneg _

/-- The second coordinate of the unfolded point is nonnegative. -/
theorem cornerSnd_nonneg (v u : ℝ) : 0 ≤ cornerSnd v u := Real.sqrt_nonneg _

/-- The norm of the folded point `(2ab, a² - b²)` is `a² + b²`. -/
theorem sqrt_fold {a b : ℝ} : √((a ^ 2 - b ^ 2) ^ 2 + (2 * a * b) ^ 2) = a ^ 2 + b ^ 2 := by
  have h : (a ^ 2 - b ^ 2) ^ 2 + (2 * a * b) ^ 2 = (a ^ 2 + b ^ 2) ^ 2 := by ring
  rw [h, Real.sqrt_sq (by positivity)]

/-- Unfolding the folded point gives back the first coordinate. -/
theorem cornerFst_fold {a b : ℝ} (ha : 0 ≤ a) : cornerFst (2 * a * b) (a ^ 2 - b ^ 2) = a := by
  have h : (a ^ 2 + b ^ 2 + (a ^ 2 - b ^ 2)) / 2 = a ^ 2 := by ring
  rw [cornerFst, sqrt_fold, h, Real.sqrt_sq ha]

/-- Unfolding the folded point gives back the second coordinate. -/
theorem cornerSnd_fold {a b : ℝ} (hb : 0 ≤ b) : cornerSnd (2 * a * b) (a ^ 2 - b ^ 2) = b := by
  have h : (a ^ 2 + b ^ 2 - (a ^ 2 - b ^ 2)) / 2 = b ^ 2 := by ring
  rw [cornerSnd, sqrt_fold, h, Real.sqrt_sq hb]

/-- A coordinate is at most the norm. -/
theorem abs_le_sqrt_sq_add_sq (v u : ℝ) : |u| ≤ √(u ^ 2 + v ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg v])

/-- Folding the unfolded point gives back the second coordinate `u = a² - b²`. -/
theorem cornerFst_sq_sub_cornerSnd_sq (v u : ℝ) : cornerFst v u ^ 2 - cornerSnd v u ^ 2 = u := by
  have h := abs_le_sqrt_sq_add_sq v u
  have h1 : 0 ≤ (√(u ^ 2 + v ^ 2) + u) / 2 := by linarith [neg_abs_le u]
  have h2 : 0 ≤ (√(u ^ 2 + v ^ 2) - u) / 2 := by linarith [le_abs_self u]
  rw [cornerFst, cornerSnd, Real.sq_sqrt h1, Real.sq_sqrt h2]
  ring

/-- Folding the unfolded point gives back the first coordinate `v = 2ab`, when `0 ≤ v`. -/
theorem two_mul_cornerFst_mul_cornerSnd {v : ℝ} (hv : 0 ≤ v) (u : ℝ) :
    2 * cornerFst v u * cornerSnd v u = v := by
  have h := abs_le_sqrt_sq_add_sq v u
  have h1 : 0 ≤ (√(u ^ 2 + v ^ 2) + u) / 2 := by linarith [neg_abs_le u]
  have hr : √(u ^ 2 + v ^ 2) ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
  have h3 : (√(u ^ 2 + v ^ 2) + u) / 2 * ((√(u ^ 2 + v ^ 2) - u) / 2) = (v / 2) ^ 2 := by
    nlinarith [hr]
  rw [cornerFst, cornerSnd, mul_assoc, ← Real.sqrt_mul h1, h3, Real.sqrt_sq (by positivity)]
  ring

/-- The first coordinate of the unfolded point depends continuously on the point. -/
theorem continuous_cornerFst : Continuous fun p : ℝ × ℝ => cornerFst p.1 p.2 := by
  unfold cornerFst
  fun_prop

/-- The second coordinate of the unfolded point depends continuously on the point. -/
theorem continuous_cornerSnd : Continuous fun p : ℝ × ℝ => cornerSnd p.1 p.2 := by
  unfold cornerSnd
  fun_prop

/-! ### Replacing the coordinate of index `0` -/

/-- The vector `p` with its coordinate of index `0` replaced by `c`. -/
noncomputable def setZeroth {k : ℕ} [NeZero k] (p : EuclideanSpace ℝ (Fin k)) (c : ℝ) :
    EuclideanSpace ℝ (Fin k) :=
  p + (c - p 0) • EuclideanSpace.single 0 1

/-- The coordinate of index `0` of `setZeroth p c` is `c`. -/
theorem setZeroth_apply_zero {k : ℕ} [NeZero k] (p : EuclideanSpace ℝ (Fin k)) (c : ℝ) :
    setZeroth p c 0 = c := by
  simp [setZeroth]

/-- Replacing the coordinate of index `0` twice is replacing it by the second value. -/
theorem setZeroth_setZeroth {k : ℕ} [NeZero k] (p : EuclideanSpace ℝ (Fin k)) (c d : ℝ) :
    setZeroth (setZeroth p c) d = setZeroth p d := by
  rw [setZeroth, setZeroth_apply_zero, setZeroth, setZeroth, add_assoc, ← add_smul]
  congr 2
  ring

/-- Replacing the coordinate of index `0` by itself changes nothing. -/
theorem setZeroth_self {k : ℕ} [NeZero k] (p : EuclideanSpace ℝ (Fin k)) :
    setZeroth p (p 0) = p := by
  simp [setZeroth]

/-- `setZeroth p c` depends continuously on `p` and `c`. -/
theorem continuous_setZeroth {k : ℕ} [NeZero k] :
    Continuous fun q : EuclideanSpace ℝ (Fin k) × ℝ => setZeroth q.1 q.2 := by
  unfold setZeroth
  fun_prop

/-- A vector of `ℝ¹` is determined by its coordinate. -/
theorem smul_single_apply_zero (x : EuclideanSpace ℝ (Fin 1)) :
    x 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = x := by
  ext i
  rw [Subsingleton.elim i 0]
  simp

/-- The coordinate of the multiple `c • e₀` of the unit vector of `ℝ¹` is `c`. -/
theorem smul_single_zero_apply (c : ℝ) :
    (c • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = c := by
  simp

/-! ### The corner homeomorphism -/

/-- The homeomorphism `{p ∈ ℝᵏ | 0 ≤ p 0} × {t ∈ ℝ | 0 ≤ t} ≃ₜ {p ∈ ℝᵏ | 0 ≤ p 0} × ℝ` that
straightens the corner: with `a = p 0` and `b = t`, the pair `(a, b)` of the closed quadrant is
sent to the pair `(2ab, a² - b²)` of the closed half-plane, the other coordinates of `p` being
kept. -/
noncomputable def cornerHomeomorph (k : ℕ) [NeZero k] :
    EuclideanHalfSpace k × EuclideanHalfSpace 1 ≃ₜ
      EuclideanHalfSpace k × EuclideanSpace ℝ (Fin 1) where
  toFun p := (⟨setZeroth p.1.1 (2 * p.1.1 0 * p.2.1 0), by
      rw [setZeroth_apply_zero]
      exact mul_nonneg (mul_nonneg zero_le_two p.1.2) p.2.2⟩,
    (p.1.1 0 ^ 2 - p.2.1 0 ^ 2) • EuclideanSpace.single 0 1)
  invFun q := (⟨setZeroth q.1.1 (cornerFst (q.1.1 0) (q.2 0)), by
      rw [setZeroth_apply_zero]
      exact cornerFst_nonneg _ _⟩,
    ⟨cornerSnd (q.1.1 0) (q.2 0) • EuclideanSpace.single 0 1, by
      rw [smul_single_zero_apply]
      exact cornerSnd_nonneg _ _⟩)
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change setZeroth (setZeroth p.1.1 (2 * p.1.1 0 * p.2.1 0)) (cornerFst
        (setZeroth p.1.1 (2 * p.1.1 0 * p.2.1 0) 0)
        (((p.1.1 0 ^ 2 - p.2.1 0 ^ 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0)) = p.1.1
      rw [setZeroth_setZeroth, setZeroth_apply_zero, smul_single_zero_apply,
        cornerFst_fold p.1.2, setZeroth_self]
    · change cornerSnd (setZeroth p.1.1 (2 * p.1.1 0 * p.2.1 0) 0)
        (((p.1.1 0 ^ 2 - p.2.1 0 ^ 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) •
          EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = p.2.1
      rw [setZeroth_apply_zero, smul_single_zero_apply, cornerSnd_fold p.2.2,
        smul_single_apply_zero]
  right_inv q := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · change setZeroth (setZeroth q.1.1 (cornerFst (q.1.1 0) (q.2 0)))
        (2 * setZeroth q.1.1 (cornerFst (q.1.1 0) (q.2 0)) 0 *
          (cornerSnd (q.1.1 0) (q.2 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) = q.1.1
      rw [setZeroth_setZeroth, setZeroth_apply_zero, smul_single_zero_apply,
        two_mul_cornerFst_mul_cornerSnd q.1.2, setZeroth_self]
    · change (setZeroth q.1.1 (cornerFst (q.1.1 0) (q.2 0)) 0 ^ 2 -
        (cornerSnd (q.1.1 0) (q.2 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 ^ 2) •
          EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = q.2
      rw [setZeroth_apply_zero, smul_single_zero_apply, cornerFst_sq_sub_cornerSnd_sq,
        smul_single_apply_zero]
  continuous_toFun := by
    have h1 : Continuous fun p : EuclideanHalfSpace k × EuclideanHalfSpace 1 =>
        setZeroth p.1.1 (2 * p.1.1 0 * p.2.1 0) :=
      continuous_setZeroth.comp (by fun_prop : Continuous fun
        p : EuclideanHalfSpace k × EuclideanHalfSpace 1 => (p.1.1, 2 * p.1.1 0 * p.2.1 0))
    have h2 : Continuous fun p : EuclideanHalfSpace k × EuclideanHalfSpace 1 =>
        (p.1.1 0 ^ 2 - p.2.1 0 ^ 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      fun_prop
    exact (h1.subtype_mk _).prodMk h2
  continuous_invFun := by
    have h1 : Continuous fun q : EuclideanHalfSpace k × EuclideanSpace ℝ (Fin 1) =>
        cornerFst (q.1.1 0) (q.2 0) :=
      continuous_cornerFst.comp (by fun_prop : Continuous fun
        q : EuclideanHalfSpace k × EuclideanSpace ℝ (Fin 1) => (q.1.1 0, q.2 0))
    have h2 : Continuous fun q : EuclideanHalfSpace k × EuclideanSpace ℝ (Fin 1) =>
        cornerSnd (q.1.1 0) (q.2 0) :=
      continuous_cornerSnd.comp (by fun_prop : Continuous fun
        q : EuclideanHalfSpace k × EuclideanSpace ℝ (Fin 1) => (q.1.1 0, q.2 0))
    have h3 : Continuous fun q : EuclideanHalfSpace k × EuclideanSpace ℝ (Fin 1) =>
        setZeroth q.1.1 (cornerFst (q.1.1 0) (q.2 0)) :=
      continuous_setZeroth.comp ((continuous_subtype_val.comp continuous_fst).prodMk h1)
    have h4 : Continuous fun q : EuclideanHalfSpace k × EuclideanSpace ℝ (Fin 1) =>
        cornerSnd (q.1.1 0) (q.2 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
      h2.smul continuous_const
    exact (h3.subtype_mk _).prodMk (h4.subtype_mk _)

/-- The coordinate of index `0` of the first component of the straightened corner is the product
`2ab` of the two coordinates that cut out the corner. -/
theorem cornerHomeomorph_apply_zero {k : ℕ} [NeZero k] (p : EuclideanHalfSpace k)
    (t : EuclideanHalfSpace 1) :
    (cornerHomeomorph k (p, t)).1.1 0 = 2 * p.1 0 * t.1 0 :=
  setZeroth_apply_zero _ _

/-! ### Products of two manifolds with boundary -/

variable {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]

/-- A product of a point with a chart into the closed half-space of `ℝᵏ` and a point with a chart
into the closed half-line has a chart into the closed half-space of `ℝᵏ⁺¹`, which sends the point
to the bounding hyperplane exactly when one of the two charts does so. -/
theorem exists_chart_prod_of_halfSpace_charts {k : ℕ} [NeZero k] {y : Y} {x : X}
    (ψ : OpenPartialHomeomorph Y (EuclideanHalfSpace k)) (hy : y ∈ ψ.source)
    (φ : OpenPartialHomeomorph X (EuclideanHalfSpace 1)) (hx : x ∈ φ.source) :
    ∃ Θ : OpenPartialHomeomorph (Y × X) (EuclideanHalfSpace (k + 1)), (y, x) ∈ Θ.source ∧
      ((Θ (y, x)).1 0 = 0 ↔ (ψ y).1 0 = 0 ∨ (φ x).1 0 = 0) := by
  refine ⟨(ψ.prod φ).trans
    ((cornerHomeomorph k).trans (halfSpaceAppend k 1)).toOpenPartialHomeomorph,
    by simp [hy, hx], ?_⟩
  change (halfSpaceAppend k 1 (cornerHomeomorph k (ψ y, φ x))).1 0 = 0 ↔ _
  rw [halfSpaceAppend_val, euclideanAppend_apply_zero, cornerHomeomorph_apply_zero]
  simp [mul_eq_zero]

/-- **Boundary of a product of two manifolds with boundary.**  If `Y` has a chart into the closed
half-space of `ℝᵏ` at `y` and `X` has a chart into the closed half-line at `x`, then `(y, x)` is a
boundary point of `Y × X` exactly when `y` is a boundary point of `Y` or `x` is a boundary point
of `X`.  In particular the points of the corner `∂Y × ∂X` are boundary points. -/
theorem mem_boundary_prod_iff_of_halfSpace_charts {k : ℕ} [NeZero k] {y : Y} {x : X}
    (hy : ∃ ψ : OpenPartialHomeomorph Y (EuclideanHalfSpace k), y ∈ ψ.source)
    (hx : ∃ φ : OpenPartialHomeomorph X (EuclideanHalfSpace 1), x ∈ φ.source) :
    (y, x) ∈ boundary (k + 1) (Y × X) ↔ y ∈ boundary k Y ∨ x ∈ boundary 1 X := by
  obtain ⟨ψ, hy⟩ := hy
  obtain ⟨φ, hx⟩ := hx
  obtain ⟨Θ, hΘ, h⟩ := exists_chart_prod_of_halfSpace_charts ψ hy φ hx
  rw [mem_boundary_iff_of_mem_source Θ hΘ, mem_boundary_iff_of_mem_source ψ hy,
    mem_boundary_iff_of_mem_source φ hx, h]

/-- A product of a point with a chart into `ℝᵐ` and a point with a chart into the closed
half-space of `ℝᵏ` has a chart into the closed half-space of `ℝᵏ⁺ᵐ`. -/
theorem exists_halfSpaceChart_prod' {k m : ℕ} [NeZero k] [NeZero (k + m)] {x : X} {y : Y}
    (hx : ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin m)), x ∈ φ.source)
    (hy : ∃ ψ : OpenPartialHomeomorph Y (EuclideanHalfSpace k), y ∈ ψ.source) :
    ∃ Θ : OpenPartialHomeomorph (X × Y) (EuclideanHalfSpace (k + m)), (x, y) ∈ Θ.source := by
  obtain ⟨φ, hx⟩ := hx
  obtain ⟨ψ, hy⟩ := hy
  exact ⟨((Homeomorph.prodComm X Y).toOpenPartialHomeomorph.trans (ψ.prod φ)).trans
    (halfSpaceAppend k m).toOpenPartialHomeomorph, by simp [hx, hy]⟩

/-! ### Values -/

/-- Every point of the unit interval has a chart into the closed half-line. -/
theorem exists_halfSpaceChart_unitInterval (t : unitInterval) :
    ∃ φ : OpenPartialHomeomorph unitInterval (EuclideanHalfSpace 1), t ∈ φ.source :=
  ⟨chartAt (EuclideanHalfSpace 1) t, mem_chart_source _ t⟩

/-- The boundary of the cylinder `D² × [0,1]` consists of its side and its two ends, the two
corner circles included. -/
theorem boundary_closedBall_prod_unitInterval :
    boundary 3 (Metric.closedBall (0 : ℂ) 1 × unitInterval) =
      {p | ‖(p.1 : ℂ)‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1} := by
  ext ⟨z, t⟩
  have h := mem_boundary_prod_iff_of_halfSpace_charts (k := 2) (y := z) (x := t)
    (Manifold3.exists_complexClosedBall_chart z) (exists_halfSpaceChart_unitInterval t)
  change (z, t) ∈ boundary 3 (Metric.closedBall (0 : ℂ) 1 × unitInterval) ↔ _ at h
  rw [h, boundary_complexClosedBall, boundary_unitInterval]
  rfl

/-- The boundary of the annulus `S¹ × [0,1]` consists of its two boundary circles. -/
theorem boundary_circle_prod_unitInterval :
    boundary 2 (Circle × unitInterval) = {p | p.2 = 0 ∨ p.2 = 1} := by
  ext ⟨u, s⟩
  have h := mem_boundary_prod_iff' (k := 1) (m := 1) (x := u) (y := s) (exists_chart_circle u)
    (exists_halfSpaceChart_unitInterval s)
  change (u, s) ∈ boundary 2 (Circle × unitInterval) ↔ _ at h
  rw [h, boundary_unitInterval]
  rfl

/-- The boundary of the thickened annulus `(S¹ × [0,1]) × [0,1]` consists of the two annuli over
the boundary circles of the annulus together with the two ends, the four corner circles
included. -/
theorem boundary_annulus_prod_unitInterval :
    boundary 3 ((Circle × unitInterval) × unitInterval) =
      {p | p.1.2 = 0 ∨ p.1.2 = 1 ∨ p.2 = 0 ∨ p.2 = 1} := by
  ext ⟨⟨u, s⟩, t⟩
  have h := mem_boundary_prod_iff_of_halfSpace_charts (k := 2) (y := (u, s)) (x := t)
    (exists_halfSpaceChart_prod' (k := 1) (m := 1) (exists_chart_circle u)
      (exists_halfSpaceChart_unitInterval s)) (exists_halfSpaceChart_unitInterval t)
  change ((u, s), t) ∈ boundary 3 ((Circle × unitInterval) × unitInterval) ↔ _ at h
  rw [h, boundary_circle_prod_unitInterval, boundary_unitInterval]
  exact or_assoc

end TopManifold
