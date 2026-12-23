/-
The circle `ℝ / ℤ` triangulated by the boundary of a triangle.
-/
import Canon.Lemmas.Triangulation.HollowTriangle
import Canon.Lemmas.Manifold.FlatTorusWithin

/-!
# The circle triangulated by the boundary of a triangle

The flat torus of dimension one, the circle `ℝ / ℤ` with its manifold structure, is the image of
the boundary of a triangle under the map which sends the edge from the vertex `0` to the vertex
`1` to the arc of angles from `0` to `1 / 3`, the edge from `1` to `2` to the arc from `1 / 3` to
`2 / 3` and the edge from `2` to `0` to the arc from `2 / 3` to `1`, linearly in the barycentric
coordinate.

## Main definitions

* `Manifold.FlatTorus.angle t`: the point of the circle with angle `t`, in turns.
* `AbstractSimplicialComplex.hollowTriangleHomeomorph`: the homeomorphism from the boundary of a
  triangle onto the circle.
* `AbstractSimplicialComplex.hollowTriangleEdgeAngle j`: the angle on the closed edge opposite to
  the vertex `j`, an affine function of the barycentric coordinates.

## Main results

* `AbstractSimplicialComplex.hollowTriangle_hasMFDerivWithinAt_apply`: the derivatives of the
  homeomorphism within a closed simplex, on the vectors tangent to the simplex.
* `AbstractSimplicialComplex.hollowTriangleHomeomorph_c1`: the homeomorphism is of class `C¹` on
  every closed simplex, with injective differential.
-/

open Set Topology
open scoped Manifold

namespace Manifold.FlatTorus

/-- The point of the circle `ℝ / ℤ` with angle `t`, in turns. -/
noncomputable def angle (t : ℝ) : FlatTorus 1 := proj (WithLp.toLp 2 fun _ => t)

/-- The point with angle `t` depends continuously on `t`. -/
theorem continuous_angle : Continuous angle :=
  continuous_proj.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_id))

/-- Two angles give the same point of the circle exactly when they differ by an integer. -/
theorem angle_eq_angle_iff {s t : ℝ} : angle s = angle t ↔ ∃ n : ℤ, t - s = n := by
  unfold angle
  rw [proj_eq_proj_iff]
  exact ⟨fun h => h 0, fun h _ => h⟩

/-- Adding full turns to an angle does not change the point of the circle. -/
theorem angle_add_intCast (t : ℝ) (n : ℤ) : angle (t + n) = angle t :=
  (angle_eq_angle_iff.2 ⟨n, by ring⟩).symm

/-- The point with angle `t` is the projection of `t` times the unit vector of the line. -/
theorem angle_eq_proj_smul (t : ℝ) :
    angle t = proj (t • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) := by
  unfold angle
  congr 1
  ext i
  fin_cases i
  simp

/-- The projection of a vector of the line is the point whose angle is its coordinate. -/
theorem angle_apply_zero (x : EuclideanSpace ℝ (Fin 1)) : angle (x 0) = proj x := by
  unfold angle
  congr 1
  ext i
  fin_cases i
  rfl

/-- Every point of the circle is the point whose angle is the coordinate of its lift. -/
theorem angle_eq_proj_lift (q : FlatTorus 1) : angle (lift q 0) = q := by
  rw [angle_apply_zero, proj_lift]

/-- Every point of the circle has an angle. -/
theorem angle_surjective : Function.Surjective angle := by
  intro q
  refine ⟨lift q 0, ?_⟩
  conv_rhs => rw [← proj_lift q]
  unfold angle
  congr 1
  ext i
  fin_cases i
  rfl

end Manifold.FlatTorus

namespace AbstractSimplicialComplex

open Manifold.FlatTorus

/-- The point of the boundary of a triangle with angle `θ`, for `0 < θ ≤ 1`. -/
noncomputable def hollowTrianglePoint (θ : ℝ) : Fin 3 → ℝ :=
  if θ ≤ 1 / 3 then ![1 - 3 * θ, 3 * θ, 0]
  else if θ ≤ 2 / 3 then ![0, 2 - 3 * θ, 3 * θ - 1] else ![3 * θ - 2, 0, 3 - 3 * θ]

/-- The barycentric coordinates of a point of the boundary of a triangle are non-negative. -/
theorem nonneg_of_mem_hollowTriangle {x : Fin 3 → ℝ} (hx : x ∈ hollowTriangle.stdRealization)
    (i : Fin 3) : 0 ≤ x i :=
  (hollowTriangle.realization_subset_stdSimplex hx).1 i

/-- A point with non-negative coordinates of sum one, one of which vanishes, lies on the boundary
of the triangle. -/
theorem mem_hollowTriangle_of_eq_zero {x : Fin 3 → ℝ} (h0 : ∀ i, 0 ≤ x i)
    (h1 : x 0 + x 1 + x 2 = 1) (j : Fin 3) (hj : x j = 0) : x ∈ hollowTriangle.stdRealization := by
  have hs : x ∈ stdSimplex ℝ (Fin 3) := ⟨h0, by rw [Fin.sum_univ_three]; exact h1⟩
  have key : ∀ a b : Fin 3, (∀ i, i ∉ ({a, b} : Finset (Fin 3)) → x i = 0) →
      x ∈ hollowTriangle.stdRealization := fun a b h =>
    mem_iUnion₂.2 ⟨{a, b}, pair_mem_hollowTriangle a b, hs, h⟩
  fin_cases j
  · refine key 1 2 fun i hi => ?_
    fin_cases i
    · exact hj
    · simp at hi
    · simp at hi
  · refine key 0 2 fun i hi => ?_
    fin_cases i
    · simp at hi
    · exact hj
    · simp at hi
  · refine key 0 1 fun i hi => ?_
    fin_cases i
    · simp at hi
    · simp at hi
    · exact hj

/-- The angle of a point of the boundary of a triangle lies in `(0, 1]`. -/
theorem hollowTriangleAngle_mem_Ioc {x : Fin 3 → ℝ} (hx : x ∈ hollowTriangle.stdRealization) :
    hollowTriangleAngle x ∈ Ioc (0 : ℝ) 1 := by
  have h0 := nonneg_of_mem_hollowTriangle hx 0
  have h1 := nonneg_of_mem_hollowTriangle hx 1
  have h2 := nonneg_of_mem_hollowTriangle hx 2
  have hsum := sum_eq_one_of_mem_hollowTriangle hx
  unfold hollowTriangleAngle
  split_ifs with h
  · constructor <;> [linarith; linarith]
  · have h1' : 0 < x 1 := lt_of_le_of_ne h1 (Ne.symm h)
    obtain ⟨j, hj⟩ := exists_eq_zero_of_mem_hollowTriangle hx
    fin_cases j
    · simp only [Fin.zero_eta] at hj
      constructor <;> [linarith; linarith]
    · exact absurd hj h
    · simp only [Fin.reduceFinMk] at hj
      constructor <;> [linarith; linarith]

/-- A point of the boundary of a triangle is the point with its angle. -/
theorem hollowTrianglePoint_angle {x : Fin 3 → ℝ} (hx : x ∈ hollowTriangle.stdRealization) :
    hollowTrianglePoint (hollowTriangleAngle x) = x := by
  have h0 := nonneg_of_mem_hollowTriangle hx 0
  have h1 := nonneg_of_mem_hollowTriangle hx 1
  have h2 := nonneg_of_mem_hollowTriangle hx 2
  have hsum := sum_eq_one_of_mem_hollowTriangle hx
  obtain ⟨j, hj⟩ := exists_eq_zero_of_mem_hollowTriangle hx
  unfold hollowTrianglePoint hollowTriangleAngle
  funext i
  by_cases h : x 1 = 0
  · rw [if_pos h]
    have ha : ¬ ((2 + x 0) / 3 ≤ 1 / 3) := by intro hh; linarith
    rw [if_neg ha]
    by_cases hb : (2 + x 0) / 3 ≤ 2 / 3
    · rw [if_pos hb]
      have hx0 : x 0 = 0 := by linarith
      fin_cases i <;> simp <;> linarith
    · rw [if_neg hb]
      fin_cases i <;> simp <;> linarith
  · rw [if_neg h]
    have h1' : 0 < x 1 := lt_of_le_of_ne h1 (Ne.symm h)
    by_cases ha : (x 1 + 2 * x 2) / 3 ≤ 1 / 3
    · rw [if_pos ha]
      have hx2 : x 2 = 0 := by
        fin_cases j
        · simp only [Fin.zero_eta] at hj; linarith
        · exact absurd hj h
        · exact hj
      fin_cases i <;> simp <;> linarith
    · rw [if_neg ha]
      have hx0 : x 0 = 0 := by
        fin_cases j
        · exact hj
        · exact absurd hj h
        · simp only [Fin.reduceFinMk] at hj
          exfalso
          apply ha
          rw [hj]
          linarith
      have hb : (x 1 + 2 * x 2) / 3 ≤ 2 / 3 := by linarith
      rw [if_pos hb]
      fin_cases i <;> simp <;> linarith

/-- The point with angle `θ` in `(0, 1]` lies on the boundary of the triangle. -/
theorem hollowTrianglePoint_mem {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) 1) :
    hollowTrianglePoint θ ∈ hollowTriangle.stdRealization := by
  unfold hollowTrianglePoint
  split_ifs with h1 h2
  · refine mem_hollowTriangle_of_eq_zero (fun i => ?_) (by simp) 2 (by simp)
    fin_cases i <;> simp <;> linarith [hθ.1]
  · refine mem_hollowTriangle_of_eq_zero (fun i => ?_) (by simp; ring) 0 (by simp)
    fin_cases i <;> simp <;> linarith [hθ.1]
  · refine mem_hollowTriangle_of_eq_zero (fun i => ?_) (by simp; ring) 1 (by simp)
    fin_cases i <;> simp <;> linarith [hθ.1, hθ.2]

/-- The point with angle `θ` in `(0, 1]` has the angle `θ`. -/
theorem hollowTriangleAngle_point {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) 1) :
    hollowTriangleAngle (hollowTrianglePoint θ) = θ := by
  unfold hollowTrianglePoint hollowTriangleAngle
  split_ifs with h1 h2 h3 h4 h5 <;> simp at * <;> linarith [hθ.1, hθ.2]

/-- The map from the boundary of a triangle to the circle `ℝ / ℤ` given by the angle. -/
noncomputable def hollowTriangleToTorus (x : hollowTriangle.stdRealization) :
    Manifold.FlatTorus 1 :=
  angle (hollowTriangleAngle x.1)

/-- The map from the boundary of a triangle to the circle is continuous. -/
theorem continuous_hollowTriangleToTorus : Continuous hollowTriangleToTorus :=
  continuous_pi fun _ => hollowTriangleToCircle.continuous

/-- The map from the boundary of a triangle to the circle is injective. -/
theorem hollowTriangleToTorus_injective : Function.Injective hollowTriangleToTorus := by
  intro x y h
  obtain ⟨n, hn⟩ := angle_eq_angle_iff.1 h
  have hx := hollowTriangleAngle_mem_Ioc x.2
  have hy := hollowTriangleAngle_mem_Ioc y.2
  have hn0 : n = 0 := by
    have h1 : (n : ℝ) < 1 := by rw [← hn]; linarith [hx.1, hy.2]
    have h2 : (-1 : ℝ) < n := by rw [← hn]; linarith [hx.2, hy.1]
    have h1' : n < 1 := by exact_mod_cast h1
    have h2' : -1 < n := by exact_mod_cast h2
    omega
  rw [hn0, Int.cast_zero, sub_eq_zero] at hn
  apply Subtype.ext
  rw [← hollowTrianglePoint_angle x.2, ← hollowTrianglePoint_angle y.2]
  exact congrArg hollowTrianglePoint hn.symm

/-- The map from the boundary of a triangle to the circle sends the point with angle `θ` to
the point of the circle with this angle. -/
theorem hollowTriangleToTorus_point {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) 1) :
    hollowTriangleToTorus ⟨hollowTrianglePoint θ, hollowTrianglePoint_mem hθ⟩ = angle θ := by
  unfold hollowTriangleToTorus
  rw [hollowTriangleAngle_point hθ]

/-- The map from the boundary of a triangle to the circle is surjective. -/
theorem hollowTriangleToTorus_surjective : Function.Surjective hollowTriangleToTorus := by
  intro q
  obtain ⟨t, rfl⟩ := angle_surjective q
  have hθ : t - ⌈t⌉ + 1 ∈ Ioc (0 : ℝ) 1 :=
    ⟨by linarith [Int.ceil_lt_add_one t], by linarith [Int.le_ceil t]⟩
  refine ⟨⟨hollowTrianglePoint (t - ⌈t⌉ + 1), hollowTrianglePoint_mem hθ⟩, ?_⟩
  rw [hollowTriangleToTorus_point hθ]
  have e : t - ⌈t⌉ + 1 = t + ((1 - ⌈t⌉ : ℤ) : ℝ) := by push_cast; ring
  rw [e, angle_add_intCast]

/-- The homeomorphism from the boundary of a triangle onto the circle `ℝ / ℤ`. -/
noncomputable def hollowTriangleHomeomorph :
    hollowTriangle.stdRealization ≃ₜ Manifold.FlatTorus 1 :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨hollowTriangleToTorus_injective, hollowTriangleToTorus_surjective⟩)
    continuous_hollowTriangleToTorus

/-- The value of the homeomorphism from the boundary of a triangle onto the circle. -/
theorem hollowTriangleHomeomorph_apply (x : hollowTriangle.stdRealization) :
    hollowTriangleHomeomorph x = angle (hollowTriangleAngle x.1) := rfl

/-- The angle on the closed edge opposite to the vertex `j`, as an affine function of the
barycentric coordinates: the edge runs from the vertex `j + 1`, of angle `(j + 1) / 3`, to the
vertex `j + 2`. -/
noncomputable def hollowTriangleEdgeAngle (j : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  (((j + 1 : Fin 3) : ℕ) + x (j + 2)) / 3

/-- On the closed edge opposite to the vertex `j` the angle is the affine function
`hollowTriangleEdgeAngle j`, up to a full turn. -/
theorem angle_hollowTriangleAngle {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3)) {j : Fin 3}
    (hj : x j = 0) : angle (hollowTriangleAngle x) = angle (hollowTriangleEdgeAngle j x) := by
  have hsum : x 0 + x 1 + x 2 = 1 := by
    have := hx.2
    rwa [Fin.sum_univ_three] at this
  have h0 := hx.1 0
  have h1 := hx.1 1
  have h2 := hx.1 2
  rw [angle_eq_angle_iff]
  unfold hollowTriangleAngle hollowTriangleEdgeAngle
  fin_cases j
  · simp only [Fin.zero_eta] at hj
    refine ⟨0, ?_⟩
    have e1 : ((0 : Fin 3) + 1 : Fin 3) = 1 := rfl
    have e2 : ((0 : Fin 3) + 2 : Fin 3) = 2 := rfl
    simp only [Fin.zero_eta, e1, e2]
    split_ifs with h
    · have : x 2 = 1 := by linarith
      rw [hj, this]
      norm_num
    · have : x 1 = 1 - x 2 := by linarith
      rw [this]
      norm_num
      ring
  · simp only [Fin.mk_one] at hj
    refine ⟨0, ?_⟩
    have e1 : ((1 : Fin 3) + 1 : Fin 3) = 2 := rfl
    have e2 : ((1 : Fin 3) + 2 : Fin 3) = 0 := rfl
    simp only [Fin.mk_one, e1, e2]
    rw [if_pos hj]
    norm_num
  · simp only [Fin.reduceFinMk] at hj
    have e1 : ((2 : Fin 3) + 1 : Fin 3) = 0 := rfl
    have e2 : ((2 : Fin 3) + 2 : Fin 3) = 1 := rfl
    simp only [Fin.reduceFinMk, e1, e2]
    split_ifs with h
    · refine ⟨-1, ?_⟩
      have : x 0 = 1 := by linarith
      rw [h, this]
      norm_num
    · refine ⟨0, ?_⟩
      rw [hj]
      norm_num

/-- Every simplex of the boundary of a triangle misses a vertex. -/
theorem exists_notMem_of_mem_hollowTriangle {s : Finset (Fin 3)} (hs : s ∈ hollowTriangle.faces) :
    ∃ j, j ∉ s := by
  by_contra h
  push Not at h
  exact hs.2 (Finset.eq_univ_of_forall h)

/-- On the closed simplex spanned by a set of vertices missing the vertex `j`, the homeomorphism
onto the circle is the affine function `hollowTriangleEdgeAngle j` followed by the projection of
the line. -/
theorem hollowTriangleHomeomorph_eq {s : Finset (Fin 3)} {j : Fin 3} (hj : j ∉ s)
    (y : hollowTriangle.stdRealization) (hy : (y : Fin 3 → ℝ) ∈ closedFace s) :
    hollowTriangleHomeomorph y = angle (hollowTriangleEdgeAngle j y) := by
  rw [hollowTriangleHomeomorph_apply]
  exact angle_hollowTriangleAngle hy.1 (hy.2 j hj)

/-- The affine function `hollowTriangleEdgeAngle j` has the derivative `v ↦ v (j + 2) / 3`. -/
theorem hasFDerivAt_hollowTriangleEdgeAngle (j : Fin 3) (y : Fin 3 → ℝ) :
    HasFDerivAt (hollowTriangleEdgeAngle j)
      ((3 : ℝ)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (j + 2)) y := by
  have h := ((hasFDerivAt_apply (𝕜 := ℝ) (j + 2) y).const_add
    ((((j + 1 : Fin 3) : ℕ) : ℝ))).const_mul (3 : ℝ)⁻¹
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  show hollowTriangleEdgeAngle j x = _
  unfold hollowTriangleEdgeAngle
  ring

/-- A derivative within a closed simplex of the boundary of a triangle, of a map which agrees on
this simplex with the homeomorphism onto the circle, takes a vector `v` tangent to the simplex to
`v (j + 2) / 3` times the unit vector, where `j` is a vertex missed by the simplex. -/
theorem hollowTriangle_hasMFDerivWithinAt_apply {s : Finset (Fin 3)} {j : Fin 3} (hj : j ∉ s)
    (hs : s ∈ hollowTriangle.faces) {g : (Fin 3 → ℝ) → Manifold.FlatTorus 1}
    (hg : ∀ y : hollowTriangle.stdRealization, (y : Fin 3 → ℝ) ∈ closedFace s →
      g y = hollowTriangleHomeomorph y)
    {y : Fin 3 → ℝ} (hy : y ∈ closedFace s)
    {L : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y →L[ℝ] TangentSpace (𝓡 1) (g y)}
    (hL : HasMFDerivWithinAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 1) g (closedFace s) y L)
    {v : Fin 3 → ℝ} (hv : ∀ i, i ∉ s → v i = 0) (hsum : ∑ i, v i = 0) :
    L v = (v (j + 2) / 3) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) := by
  have hgf : ∀ w ∈ closedFace s, g w = proj (hollowTriangleEdgeAngle j w •
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) := by
    intro w hw
    rw [← angle_eq_proj_smul]
    exact (hg ⟨w, closedFace_subset_realization _ hs hw⟩ hw).trans
      (hollowTriangleHomeomorph_eq hj ⟨w, closedFace_subset_realization _ hs hw⟩ hw)
  have hf := ((hasFDerivAt_hollowTriangleEdgeAngle j y).smul_const
    (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))).hasFDerivWithinAt (s := closedFace s)
  rw [hasMFDerivWithinAt_closedFace_apply hL hgf hf hy hv hsum, div_eq_inv_mul]
  rfl

/-- The affine function `hollowTriangleEdgeAngle j` followed by the projection of the line is a
smooth map to the circle. -/
theorem contMDiff_angle_hollowTriangleEdgeAngle (j : Fin 3) :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) (𝓡 1) 1
      (fun w : Fin 3 → ℝ => angle (hollowTriangleEdgeAngle j w)) := by
  have h : ContDiff ℝ 1 (fun w : Fin 3 → ℝ => hollowTriangleEdgeAngle j w •
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) := by
    unfold hollowTriangleEdgeAngle
    fun_prop
  have h2 := (contMDiff_proj (d := 1) 1).comp h.contMDiff
  have h3 : (fun w : Fin 3 → ℝ => angle (hollowTriangleEdgeAngle j w)) =
      proj ∘ fun w : Fin 3 → ℝ => hollowTriangleEdgeAngle j w •
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) :=
    funext fun w => angle_eq_proj_smul _
  rw [h3]
  exact h2

/-- A vector tangent to a simplex of the boundary of a triangle missing the vertex `j`, whose
coordinate at the vertex `j + 2` vanishes, is zero. -/
theorem eq_zero_of_apply_add_two_eq_zero {s : Finset (Fin 3)} {j : Fin 3} (hj : j ∉ s)
    {v : Fin 3 → ℝ} (hv : ∀ i, i ∉ s → v i = 0) (hsum : ∑ i, v i = 0) (h2 : v (j + 2) = 0) :
    v = 0 := by
  have h0 : v j = 0 := hv j hj
  rw [Fin.sum_univ_three] at hsum
  funext i
  fin_cases j
  · have e2 : ((0 : Fin 3) + 2 : Fin 3) = 2 := rfl
    simp only [Fin.zero_eta, e2] at h0 h2
    fin_cases i
    · exact h0
    · show v 1 = 0
      linarith
    · exact h2
  · have e2 : ((1 : Fin 3) + 2 : Fin 3) = 0 := rfl
    simp only [Fin.mk_one, e2] at h0 h2
    fin_cases i
    · exact h2
    · exact h0
    · show v 2 = 0
      linarith
  · have e2 : ((2 : Fin 3) + 2 : Fin 3) = 1 := rfl
    simp only [Fin.reduceFinMk, e2] at h0 h2
    fin_cases i
    · show v 0 = 0
      linarith
    · exact h2
    · exact h0

/-- The homeomorphism from the boundary of a triangle onto the circle is of class `C¹` on every
closed simplex, with injective differential there: on the closed simplex `s` it agrees with a
smooth map `g` defined on the whole space of barycentric coordinates, every derivative of which
within the closed simplex is injective on the vectors tangent to the simplex. -/
theorem hollowTriangleHomeomorph_c1 {s : Finset (Fin 3)} (hs : s ∈ hollowTriangle.faces) :
    ∃ g : (Fin 3 → ℝ) → Manifold.FlatTorus 1,
      (∀ y : hollowTriangle.stdRealization, (y : Fin 3 → ℝ) ∈ closedFace s →
        g y = hollowTriangleHomeomorph y) ∧
      ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) (𝓡 1) 1 g (closedFace s) ∧
      ∀ y ∈ closedFace s, ∀ L : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y →L[ℝ] TangentSpace (𝓡 1) (g y),
        HasMFDerivWithinAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 1) g (closedFace s) y L →
        ∀ v : Fin 3 → ℝ, (∀ i, i ∉ s → v i = 0) → ∑ i, v i = 0 → L v = 0 → v = 0 := by
  obtain ⟨j, hj⟩ := exists_notMem_of_mem_hollowTriangle hs
  have hg : ∀ y : hollowTriangle.stdRealization, (y : Fin 3 → ℝ) ∈ closedFace s →
      angle (hollowTriangleEdgeAngle j y) = hollowTriangleHomeomorph y :=
    fun y hy => (hollowTriangleHomeomorph_eq hj y hy).symm
  refine ⟨fun w => angle (hollowTriangleEdgeAngle j w), hg,
    (contMDiff_angle_hollowTriangleEdgeAngle j).contMDiffOn, ?_⟩
  intro y hy L hL v hv hsum hLv
  have h := hollowTriangle_hasMFDerivWithinAt_apply hj hs hg hy hL hv hsum
  rw [hLv] at h
  refine eq_zero_of_apply_add_two_eq_zero hj hv hsum ?_
  have h3 : v (j + 2) / 3 = 0 := by
    by_contra hne
    exact (smul_ne_zero hne (by simp : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) ≠ 0))
      h.symm
  linarith

end AbstractSimplicialComplex
