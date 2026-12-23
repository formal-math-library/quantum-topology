/-
Polygons on the boundary of the cube and the subsets of the round 3-sphere over them.
-/
import Canon.Lemmas.Knot.Polygonal
import Canon.Lemmas.PiecewiseLinear.CubeSphere
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Polygons on the boundary of the cube

Examples of subsets of the round `3`-sphere and their radial projections to the boundary of the
cube `[-1, 1]⁴`.

* `Knot.isPolygonal_cubeSquare`: the square with vertices `(±1, ±1, 0, 0)` is a polygonal knot.
* `Knot.image_cubeNormalize_greatCircle`: it is the projection of the great circle
  `x₂ = x₃ = 0`.
* `Knot.not_isPolygonal_image_cubeNormalize_latitude`: the projection of the round circle
  `x₀ = 4/5`, `x₃ = 0` is a round circle in a facet of the cube, which is not polygonal.
* `Knot.isSimpleClosedCurve_of_image_cubeNormalize`: a subset of the round sphere whose projection
  is a simple closed curve is a simple closed curve.
* `Knot.isPolygonal_facetSquare`, `Knot.cubeNormalize_mem_facetSquare_iff`: small squares in the
  facet `y₃ = 1` of the cube are polygonal knots, and the subsets of the round sphere over them
  in coordinates.
* `Knot.not_isPreconnected_greatCircle_union`: the union of the great circles `x₂ = x₃ = 0` and
  `x₀ = x₁ = 0`, the Hopf link, is not connected.
* `Knot.facetHexagon`, `Knot.isPolygonal_facetHexagon`: a closed hexagon in the facet `y₃ = 1` of
  the cube, drawn after a picture of the trefoil knot with six edges, is a polygonal knot.
-/

namespace Knot

open Metric Set

/-- The coordinates of the points of the closed polygonal path through `(1, 1, 0, 0)`,
`(-1, 1, 0, 0)`, `(-1, -1, 0, 0)`, `(1, -1, 0, 0)`. -/
theorem polygonPath_cubeSquare (i : Fin 4) (s : ℝ) :
    polygonPath ![![1, 1, 0, 0], ![-1, 1, 0, 0], ![-1, -1, 0, 0], ![1, -1, 0, 0]] (i, s) =
      ![![1 - 2 * s, 1, 0, 0], ![-1, 1 - 2 * s, 0, 0], ![-1 + 2 * s, -1, 0, 0],
        ![1, -1 + 2 * s, 0, 0]] i := by
  funext k
  fin_cases i <;> fin_cases k <;> simp [polygonPath, AffineMap.lineMap_apply] <;> ring

/-- The square with vertices `(±1, ±1, 0, 0)` in `ℝ⁴` is a polygonal knot. -/
theorem isPolygonal_cubeSquare :
    IsPolygonal {y : Fin 4 → ℝ | max |y 0| |y 1| = 1 ∧ y 2 = 0 ∧ y 3 = 0} := by
  refine ⟨3, ![![1, 1, 0, 0], ![-1, 1, 0, 0], ![-1, -1, 0, 0], ![1, -1, 0, 0]], ?_, ?_⟩
  · rintro ⟨i, s⟩ ⟨-, hs⟩ ⟨j, s'⟩ ⟨-, hs'⟩ h
    rw [polygonPath_cubeSquare, polygonPath_cubeSquare] at h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [mem_Ico] at hs hs'
    fin_cases i <;> fin_cases j <;> simp at h0 h1 <;>
      first
        | (exfalso; linarith)
        | (have hss : s = s' := by linarith
           subst hss; rfl)
  · ext y
    simp only [mem_image, mem_prod, mem_univ, true_and, mem_Ico, Prod.exists, mem_ofPred_eq]
    constructor
    · rintro ⟨i, s, hs, rfl⟩
      rw [polygonPath_cubeSquare]
      have h1 : |1 - 2 * s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h2 : |-1 + 2 * s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      fin_cases i <;> simp [h1, h2]
    · rintro ⟨hmax, h2, h3⟩
      have ha0 : |y 0| ≤ 1 := hmax ▸ le_max_left _ _
      have ha1 : |y 1| ≤ 1 := hmax ▸ le_max_right _ _
      have hb0 := abs_le.mp ha0
      have hb1 := abs_le.mp ha1
      have hor : |y 0| = 1 ∨ |y 1| = 1 := by
        rcases max_choice |y 0| |y 1| with h | h
        · exact Or.inl (h ▸ hmax)
        · exact Or.inr (h ▸ hmax)
      have key : ∀ (i : Fin 4) (s : ℝ), 0 ≤ s → s < 1 →
          (![![1 - 2 * s, 1, 0, 0], ![-1, 1 - 2 * s, 0, 0], ![-1 + 2 * s, -1, 0, 0],
            ![1, -1 + 2 * s, 0, 0]] i : Fin 4 → ℝ) = y →
          ∃ i s, (0 ≤ s ∧ s < 1) ∧ polygonPath
            ![![1, 1, 0, 0], ![-1, 1, 0, 0], ![-1, -1, 0, 0], ![1, -1, 0, 0]] (i, s) = y :=
        fun i s h0 h1 h => ⟨i, s, ⟨h0, h1⟩, by rw [polygonPath_cubeSquare, h]⟩
      by_cases c0 : y 1 = 1 ∧ -1 < y 0
      · refine key 0 ((1 - y 0) / 2) (by linarith) (by linarith) ?_
        funext k
        fin_cases k <;> simp [h2, h3, c0.1]
        ring
      by_cases c1 : y 0 = -1 ∧ -1 < y 1
      · refine key 1 ((1 - y 1) / 2) (by linarith) (by linarith) ?_
        funext k
        fin_cases k <;> simp [h2, h3, c1.1]
        ring
      by_cases c2 : y 1 = -1 ∧ y 0 < 1
      · refine key 2 ((y 0 + 1) / 2) (by linarith) (by linarith) ?_
        funext k
        fin_cases k <;> simp [h2, h3, c2.1]
        ring
      by_cases c3 : y 0 = 1 ∧ y 1 < 1
      · refine key 3 ((y 1 + 1) / 2) (by linarith) (by linarith) ?_
        funext k
        fin_cases k <;> simp [h2, h3, c3.1]
        ring
      exfalso
      rcases hor with h | h
      · rcases abs_eq (zero_le_one' ℝ) |>.mp h with h' | h'
        · by_cases e : y 1 = 1
          · exact c0 ⟨e, by linarith⟩
          · exact c3 ⟨h', lt_of_le_of_ne hb1.2 e⟩
        · by_cases e : y 1 = -1
          · exact c2 ⟨e, by linarith⟩
          · exact c1 ⟨h', lt_of_le_of_ne hb1.1 (Ne.symm e)⟩
      · rcases abs_eq (zero_le_one' ℝ) |>.mp h with h' | h'
        · by_cases e : y 0 = -1
          · exact c1 ⟨e, by linarith⟩
          · exact c0 ⟨h', lt_of_le_of_ne hb0.1 (Ne.symm e)⟩
        · by_cases e : y 0 = 1
          · exact c3 ⟨e, by linarith⟩
          · exact c2 ⟨h', lt_of_le_of_ne hb0.2 e⟩

/-- The square with vertices `(±1, ±1, 0, 0)` lies on the boundary of the cube. -/
theorem cubeSquare_subset_sphere :
    {y : Fin 4 → ℝ | max |y 0| |y 1| = 1 ∧ y 2 = 0 ∧ y 3 = 0} ⊆ sphere (0 : Fin 4 → ℝ) 1 := by
  rintro y ⟨h, h2, h3⟩
  rw [mem_sphere_zero_iff_norm, ← max_abs_eq_norm, h, h2, h3]
  simp

/-- The projection of a nonzero point lies on the square with vertices `(±1, ±1, 0, 0)` exactly
when the last two coordinates of the point vanish. -/
theorem cubeNormalize_mem_cubeSquare_iff {y : Fin 4 → ℝ} (hy : y ≠ 0) :
    cubeNormalize y ∈ {y : Fin 4 → ℝ | max |y 0| |y 1| = 1 ∧ y 2 = 0 ∧ y 3 = 0} ↔
      y 2 = 0 ∧ y 3 = 0 := by
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have h2 : cubeNormalize y 2 = 0 ↔ y 2 = 0 := by
    rw [cubeNormalize_eq]
    simp [hn]
  have h3 : cubeNormalize y 3 = 0 ↔ y 3 = 0 := by
    rw [cubeNormalize_eq]
    simp [hn]
  constructor
  · rintro ⟨-, e2, e3⟩
    exact ⟨h2.mp e2, h3.mp e3⟩
  · rintro ⟨e2, e3⟩
    refine ⟨?_, h2.mpr e2, h3.mpr e3⟩
    have h := max_abs_eq_norm (cubeNormalize y)
    rw [norm_cubeNormalize hy, h2.mpr e2, h3.mpr e3] at h
    simpa using h

/-- The projection to the cube of the great circle `x₂ = x₃ = 0` of the round sphere is the square
with vertices `(±1, ±1, 0, 0)`. -/
theorem image_cubeNormalize_greatCircle :
    (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp) ''
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0} =
      {y : Fin 4 → ℝ | max |y 0| |y 1| = 1 ∧ y 2 = 0 ∧ y 3 = 0} := by
  rw [← image_cubeNormalize_preimage cubeSquare_subset_sphere]
  congr 1
  ext x
  exact (cubeNormalize_mem_cubeSquare_iff (ofLp_ne_zero_of_mem_sphere x)).symm

/-- The projection to the cube of the round circle `x₀ = 4/5`, `x₃ = 0` of the round sphere is not
a polygonal knot: it is a round circle in the facet `y₀ = 1` of the cube. -/
theorem not_isPolygonal_image_cubeNormalize_latitude :
    ¬ IsPolygonal ((fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp) ''
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 0 = 4 / 5 ∧ x.1 3 = 0}) := by
  intro h
  have h2 := h.map (F := EuclideanSpace ℝ (Fin 4))
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toLinearMap.toAffineMap
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.injective
  refine h2.not_subset_sphere (V := EuclideanSpace ℝ (Fin 4)) (WithLp.toLp 2 ![1, 0, 0, 0])
    (3 / 4) ?_
  rintro _ ⟨_, ⟨x, ⟨hx0, hx3⟩, rfl⟩, rfl⟩
  have hx : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := by simp
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four] at hx
  simp only [Real.norm_eq_abs, sq_abs] at hx
  rw [hx0, hx3] at hx
  have h12 : x.1 1 ^ 2 + x.1 2 ^ 2 = 9 / 25 := by linarith
  have hmax : max (max |x.1 0| |x.1 1|) (max |x.1 2| |x.1 3|) = 4 / 5 := by
    have e1 : |x.1 1| ≤ 4 / 5 :=
      abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (x.1 2)]) (by norm_num))
    have e2 : |x.1 2| ≤ 4 / 5 :=
      abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (x.1 1)]) (by norm_num))
    have ha : |x.1 0| = 4 / 5 := by rw [hx0]; exact abs_of_pos (by norm_num)
    have hd : |x.1 3| = 0 := by rw [hx3]; exact abs_zero
    rw [ha, hd]
    exact le_antisymm (max_le (max_le le_rfl e1) (max_le e2 (by norm_num)))
      (le_max_of_le_left (le_max_left _ _))
  have hc : ∀ i, cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp i = x.1 i / (4 / 5) := by
    intro i
    show x.1 i / max (max |x.1 0| |x.1 1|) (max |x.1 2| |x.1 3|) = _
    rw [hmax]
  rw [mem_sphere_iff_norm, EuclideanSpace.norm_eq]
  rw [show (3 / 4 : ℝ) = Real.sqrt ((3 / 4) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  congr 1
  rw [Fin.sum_univ_four]
  simp only [LinearMap.coe_toAffineMap, LinearEquiv.coe_coe, WithLp.linearEquiv_symm_apply,
    PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  simp
  simp only [hc, hx0, hx3]
  linear_combination (25 / 16 : ℝ) * h12

/-- A subset of the round sphere whose projection to the cube is a simple closed curve is a simple
closed curve. -/
theorem isSimpleClosedCurve_of_image_cubeNormalize
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : Surface.IsSimpleClosedCurve ((fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp) '' K)) :
    Surface.IsSimpleClosedCurve K := by
  obtain ⟨γ, hγ, hrange⟩ := h
  have hmem : ∀ z, γ z ∈ sphere (0 : Fin 4 → ℝ) 1 := by
    intro z
    have hz : γ z ∈ range γ := mem_range_self z
    rw [hrange] at hz
    obtain ⟨x, -, hx⟩ := hz
    rw [← hx]
    simpa using norm_cubeNormalize_coe x
  have hback : ∀ z, cubeNormalize (roundNormalize (γ z) : EuclideanSpace ℝ (Fin 4)).ofLp = γ z :=
    fun z => cubeNormalize_roundNormalize_of_norm_eq_one (by simpa using hmem z)
  have hcont : Continuous fun z => roundNormalize (γ z) := by
    refine continuousOn_roundNormalize.comp_continuous hγ.continuous fun z h0 => ?_
    have := hmem z
    rw [h0] at this
    simp at this
  have hinj : Function.Injective fun z => roundNormalize (γ z) := by
    intro z z' hzz
    apply hγ.injective
    rw [← hback z, ← hback z']
    exact congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp) hzz
  refine ⟨fun z => roundNormalize (γ z), (hcont.isClosedEmbedding hinj).isEmbedding, ?_⟩
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    have hz : γ z ∈ range γ := mem_range_self z
    rw [hrange] at hz
    obtain ⟨x', hx', hx'z⟩ := hz
    have : roundNormalize (γ z) = x' := by
      rw [← hx'z]
      exact roundNormalize_cubeNormalize_coe x'
    show roundNormalize (γ z) ∈ K
    rw [this]
    exact hx'
  · intro hx
    have hz : cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp ∈ range γ := by
      rw [hrange]
      exact ⟨x, hx, rfl⟩
    obtain ⟨z, hz⟩ := hz
    refine ⟨z, ?_⟩
    show roundNormalize (γ z) = x
    rw [hz, roundNormalize_cubeNormalize_coe]

/-- The square of half side `1/4` around the point `(a, 0, 0, 1)` in the facet `y₃ = 1` of the
cube, in the plane `y₂ = 0`, is a polygonal knot. -/
theorem isPolygonal_facetSquare (a : ℝ) :
    IsPolygonal {y : Fin 4 → ℝ | y 3 = 1 ∧ y 2 = 0 ∧ max |y 0 - a| |y 1| = 1 / 4} := by
  let A : (Fin 4 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ) :=
    ⟨fun y => (1 / 4 : ℝ) • y + ![a, 0, 0, 1], (1 / 4 : ℝ) • LinearMap.id, fun p v => by
      simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_add]
      abel⟩
  have hA : ∀ y, A y = (1 / 4 : ℝ) • y + ![a, 0, 0, 1] := fun y => rfl
  have hinj : Function.Injective A := by
    intro y y' h
    rw [hA, hA] at h
    have h2 := add_right_cancel h
    exact smul_right_injective _ (by norm_num : (1 / 4 : ℝ) ≠ 0) h2
  have v0 : (![a, 0, 0, 1] : Fin 4 → ℝ) 0 = a := rfl
  have v1 : (![a, 0, 0, 1] : Fin 4 → ℝ) 1 = 0 := rfl
  have v2 : (![a, 0, 0, 1] : Fin 4 → ℝ) 2 = 0 := rfl
  have v3 : (![a, 0, 0, 1] : Fin 4 → ℝ) 3 = 1 := rfl
  have h := isPolygonal_cubeSquare.map A hinj
  convert h using 1
  ext z
  constructor
  · rintro ⟨h3, h2, hm⟩
    refine ⟨(4 : ℝ) • (z - ![a, 0, 0, 1]), ⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, v0, v1, sub_zero]
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4), hm]
      norm_num
    · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, v2, h2, sub_zero, mul_zero]
    · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, v3, h3, sub_self, mul_zero]
    · rw [hA, smul_smul, show (1 / 4 : ℝ) * 4 = 1 by norm_num, one_smul, sub_add_cancel]
  · rintro ⟨y, ⟨hm, h2, h3⟩, rfl⟩
    rw [hA]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v3, h3, mul_zero, zero_add]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v2, h2, mul_zero, zero_add]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v0, v1, add_zero, add_sub_cancel_right]
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
        ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 4), hm, mul_one]

/-- The square of half side `1/4` around the point `(a, 0, 0, 1)` lies on the boundary of the cube
when `|a| ≤ 1/2`. -/
theorem facetSquare_subset_sphere {a : ℝ} (ha : |a| ≤ 1 / 2) :
    {y : Fin 4 → ℝ | y 3 = 1 ∧ y 2 = 0 ∧ max |y 0 - a| |y 1| = 1 / 4} ⊆
      sphere (0 : Fin 4 → ℝ) 1 := by
  rintro y ⟨h3, h2, hm⟩
  rw [mem_sphere_zero_iff_norm, norm_eq_one_iff]
  have h0 : |y 0 - a| ≤ 1 / 4 := hm ▸ le_max_left _ _
  have h1 : |y 1| ≤ 1 / 4 := hm ▸ le_max_right _ _
  refine ⟨fun i => ?_, 3, by rw [h3, abs_one]⟩
  fin_cases i
  · have := abs_add_le (y 0 - a) a
    rw [sub_add_cancel] at this
    show |y 0| ≤ 1
    linarith
  · show |y 1| ≤ 1
    linarith
  · show |y 2| ≤ 1
    rw [h2, abs_zero]
    norm_num
  · show |y 3| ≤ 1
    rw [h3, abs_one]

/-- The projection of a nonzero point `y` lies on the square of half side `1/4` around the point
`(a, 0, 0, 1)`, where `|a| ≤ 1/2`, exactly when `y₂ = 0`, `y₃ > 0` and the larger of `|y₀ - a y₃|`
and `|y₁|` is `y₃ / 4`. -/
theorem cubeNormalize_mem_facetSquare_iff {y : Fin 4 → ℝ} (hy : y ≠ 0) {a : ℝ}
    (ha : |a| ≤ 1 / 2) :
    cubeNormalize y ∈ {z : Fin 4 → ℝ | z 3 = 1 ∧ z 2 = 0 ∧ max |z 0 - a| |z 1| = 1 / 4} ↔
      y 2 = 0 ∧ 0 < y 3 ∧ max |y 0 - a * y 3| |y 1| = y 3 / 4 := by
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  show (cubeNormalize y 3 = 1 ∧ cubeNormalize y 2 = 0 ∧
    max |cubeNormalize y 0 - a| |cubeNormalize y 1| = 1 / 4) ↔ _
  simp only [cubeNormalize_apply]
  have key : ∀ M : ℝ, 0 < M → (max |y 0 / M - a| |y 1 / M| = 1 / 4 ↔
      max |y 0 - a * M| |y 1| = M / 4) := by
    intro M hM
    have e0 : |y 0 / M - a| = |y 0 - a * M| / M := by
      rw [← abs_of_pos hM, ← abs_div, abs_of_pos hM]
      congr 1
      field_simp
    have e1 : |y 1 / M| = |y 1| / M := by
      rw [abs_div, abs_of_pos hM]
    rw [e0, e1, max_div_div_right hM.le, div_eq_iff hM.ne']
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨h3, h2, hm⟩
    have h3' : y 3 = ‖y‖ := by
      rw [div_eq_one_iff_eq hn.ne'] at h3
      exact h3
    have h2' : y 2 = 0 := by
      rcases div_eq_zero_iff.mp h2 with h | h
      · exact h
      · exact absurd h hn.ne'
    rw [← h3'] at hm
    rw [h3'] at hm ⊢
    exact ⟨h2', hn, (key _ hn).mp hm⟩
  · rintro ⟨h2, h3, hm⟩
    have h0 : |y 0 - a * y 3| ≤ y 3 / 4 := hm ▸ le_max_left _ _
    have h1 : |y 1| ≤ y 3 / 4 := hm ▸ le_max_right _ _
    have hnorm : ‖y‖ = y 3 := by
      rw [← max_abs_eq_norm, h2, abs_zero, abs_of_pos h3]
      have hb : |y 0| ≤ y 3 := by
        have := abs_add_le (y 0 - a * y 3) (a * y 3)
        rw [sub_add_cancel, abs_mul, abs_of_pos h3] at this
        nlinarith
      exact le_antisymm (max_le (max_le hb (by linarith)) (max_le h3.le le_rfl))
        (le_max_of_le_right (le_max_right _ _))
    rw [hnorm]
    exact ⟨div_self h3.ne', by rw [h2, zero_div], (key _ h3).mpr hm⟩

/-- The subset `x₂ = 0`, `x₃ > 0`, `max (|x₀|, |x₁|) = x₃ / 4` of the round sphere is the subset
over the square of half side `1/4` around the centre `(0, 0, 0, 1)` of a facet of the cube. -/
theorem sphereSquare_eq_preimage :
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        x.1 2 = 0 ∧ 0 < x.1 3 ∧ max |x.1 0| |x.1 1| = x.1 3 / 4} =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp ∈
          {z : Fin 4 → ℝ | z 3 = 1 ∧ z 2 = 0 ∧ max |z 0| |z 1| = 1 / 4}} := by
  ext x
  have h := cubeNormalize_mem_facetSquare_iff (ofLp_ne_zero_of_mem_sphere x) (a := 0)
    (by norm_num)
  simp only [sub_zero, zero_mul] at h
  exact h.symm

/-- The subset `x₂ = 0`, `x₃ > 0`, `max (|x₀ - x₃ / 8|, |x₁|) = x₃ / 4` of the round sphere is the
subset over the square of half side `1/4` around the point `(1/8, 0, 0, 1)` of a facet of the
cube. -/
theorem sphereSquareShift_eq_preimage :
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        x.1 2 = 0 ∧ 0 < x.1 3 ∧ max |x.1 0 - x.1 3 / 8| |x.1 1| = x.1 3 / 4} =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp ∈
          {z : Fin 4 → ℝ | z 3 = 1 ∧ z 2 = 0 ∧ max |z 0 - 1 / 8| |z 1| = 1 / 4}} := by
  ext x
  have h := cubeNormalize_mem_facetSquare_iff (ofLp_ne_zero_of_mem_sphere x) (a := 1 / 8)
    (by rw [abs_of_pos] <;> norm_num)
  rw [show (1 / 8 : ℝ) * (x : EuclideanSpace ℝ (Fin 4)).ofLp 3 =
    (x : EuclideanSpace ℝ (Fin 4)).ofLp 3 / 8 by ring] at h
  exact h.symm

/-- The two subsets of the round sphere over the square around `(0, 0, 0, 1)` and over its
translate around `(1/8, 0, 0, 1)` are different. -/
theorem sphereSquare_ne_sphereSquareShift :
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        x.1 2 = 0 ∧ 0 < x.1 3 ∧ max |x.1 0| |x.1 1| = x.1 3 / 4} ≠
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        x.1 2 = 0 ∧ 0 < x.1 3 ∧ max |x.1 0 - x.1 3 / 8| |x.1 1| = x.1 3 / 4} := by
  rw [sphereSquare_eq_preimage, sphereSquareShift_eq_preimage]
  intro h
  have v0 : (![1 / 4, 0, 0, 1] : Fin 4 → ℝ) 0 = 1 / 4 := rfl
  have v1 : (![1 / 4, 0, 0, 1] : Fin 4 → ℝ) 1 = 0 := rfl
  have v2 : (![1 / 4, 0, 0, 1] : Fin 4 → ℝ) 2 = 0 := rfl
  have v3 : (![1 / 4, 0, 0, 1] : Fin 4 → ℝ) 3 = 1 := rfl
  have hn : ‖(![1 / 4, 0, 0, 1] : Fin 4 → ℝ)‖ = 1 := by
    rw [norm_eq_one_iff]
    refine ⟨fun i => ?_, 3, by rw [v3, abs_one]⟩
    fin_cases i
    · show |(![1 / 4, 0, 0, 1] : Fin 4 → ℝ) 0| ≤ 1
      rw [v0, abs_of_pos] <;> norm_num
    · show |(![1 / 4, 0, 0, 1] : Fin 4 → ℝ) 1| ≤ 1
      rw [v1, abs_zero]
      norm_num
    · show |(![1 / 4, 0, 0, 1] : Fin 4 → ℝ) 2| ≤ 1
      rw [v2, abs_zero]
      norm_num
    · show |(![1 / 4, 0, 0, 1] : Fin 4 → ℝ) 3| ≤ 1
      rw [v3, abs_one]
  have hc := cubeNormalize_roundNormalize_of_norm_eq_one hn
  have hmem : roundNormalize ![1 / 4, 0, 0, 1] ∈
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp ∈
          {z : Fin 4 → ℝ | z 3 = 1 ∧ z 2 = 0 ∧ max |z 0| |z 1| = 1 / 4}} := by
    show cubeNormalize (roundNormalize ![1 / 4, 0, 0, 1] : EuclideanSpace ℝ (Fin 4)).ofLp ∈
      {z : Fin 4 → ℝ | z 3 = 1 ∧ z 2 = 0 ∧ max |z 0| |z 1| = 1 / 4}
    rw [hc]
    refine ⟨v3, v2, ?_⟩
    rw [v0, v1, abs_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    norm_num
  rw [h] at hmem
  have hmem' : cubeNormalize (roundNormalize ![1 / 4, 0, 0, 1] : EuclideanSpace ℝ (Fin 4)).ofLp ∈
      {z : Fin 4 → ℝ | z 3 = 1 ∧ z 2 = 0 ∧ max |z 0 - 1 / 8| |z 1| = 1 / 4} := hmem
  rw [hc] at hmem'
  obtain ⟨-, -, hm⟩ := hmem'
  rw [v0, v1, abs_zero] at hm
  norm_num [abs_of_pos] at hm

/-- The projection to the cube of the subset `x₂ = 0`, `x₃ > 0`, `max (|x₀|, |x₁|) = x₃ / 4` of
the round sphere is a polygonal knot. -/
theorem isPolygonal_image_cubeNormalize_sphereSquare :
    IsPolygonal ((fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp) ''
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          x.1 2 = 0 ∧ 0 < x.1 3 ∧ max |x.1 0| |x.1 1| = x.1 3 / 4}) := by
  have hs : {z : Fin 4 → ℝ | z 3 = 1 ∧ z 2 = 0 ∧ max |z 0| |z 1| = 1 / 4} ⊆
      sphere (0 : Fin 4 → ℝ) 1 := by
    simpa using facetSquare_subset_sphere (a := 0) (by norm_num)
  rw [sphereSquare_eq_preimage, image_cubeNormalize_preimage hs]
  simpa using isPolygonal_facetSquare 0

/-- The projection to the cube of the subset `x₂ = 0`, `x₃ > 0`,
`max (|x₀ - x₃ / 8|, |x₁|) = x₃ / 4` of the round sphere is a polygonal knot. -/
theorem isPolygonal_image_cubeNormalize_sphereSquareShift :
    IsPolygonal ((fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp) ''
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          x.1 2 = 0 ∧ 0 < x.1 3 ∧ max |x.1 0 - x.1 3 / 8| |x.1 1| = x.1 3 / 4}) := by
  rw [sphereSquareShift_eq_preimage, image_cubeNormalize_preimage
    (facetSquare_subset_sphere (a := 1 / 8) (by rw [abs_of_pos] <;> norm_num))]
  exact isPolygonal_facetSquare (1 / 8)

/-- The union of the great circles `x₂ = x₃ = 0` and `x₀ = x₁ = 0` of the 3-sphere is not
preconnected: the function `x₀² + x₁²` takes the values `1` and `0` on it, and no value
between. -/
theorem not_isPreconnected_greatCircle_union :
    ¬ IsPreconnected
      ({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0} ∪
        {x | x.1 0 = 0 ∧ x.1 1 = 0}) := by
  intro hpre
  have hf : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      x.1 0 ^ 2 + x.1 1 ^ 2 := by
    have h (i : Fin 4) : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 i :=
      (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    exact ((h 0).pow 2).add ((h 1).pow 2)
  have hsum (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2 = 1 := by
    have h := x.2
    rw [mem_sphere_zero_iff_norm] at h
    have h2 := EuclideanSpace.real_norm_sq_eq x.1
    rw [h] at h2
    simp [Fin.sum_univ_four] at h2
    linarith
  have hmem (a b c d : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
      (!₂[a, b, c, d] : EuclideanSpace ℝ (Fin 4)) ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have h2 : ‖(!₂[a, b, c, d] : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [Fin.sum_univ_four]
      linarith
    have h0 : 0 ≤ ‖(!₂[a, b, c, d] : EuclideanSpace ℝ (Fin 4))‖ := norm_nonneg _
    nlinarith
  have himg := hpre.image _ hf.continuousOn
  have h0 : (0 : ℝ) ∈ (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      x.1 0 ^ 2 + x.1 1 ^ 2) '' ({x | x.1 2 = 0 ∧ x.1 3 = 0} ∪ {x | x.1 0 = 0 ∧ x.1 1 = 0}) :=
    ⟨⟨!₂[0, 0, 1, 0], hmem 0 0 1 0 (by norm_num)⟩, Or.inr ⟨rfl, rfl⟩, by simp⟩
  have h1 : (1 : ℝ) ∈ (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      x.1 0 ^ 2 + x.1 1 ^ 2) '' ({x | x.1 2 = 0 ∧ x.1 3 = 0} ∪ {x | x.1 0 = 0 ∧ x.1 1 = 0}) :=
    ⟨⟨!₂[1, 0, 0, 0], hmem 1 0 0 0 (by norm_num)⟩, Or.inl ⟨rfl, rfl⟩, by simp⟩
  obtain ⟨x, hx, hfx⟩ :=
    himg.Icc_subset h0 h1 (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
  have hs := hsum x
  have hfx' : x.1 0 ^ 2 + x.1 1 ^ 2 = 1 / 2 := hfx
  rcases hx with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · have h2' : x.1 2 = 0 := h2
    have h3' : x.1 3 = 0 := h3
    rw [h2', h3'] at hs
    norm_num at hs
    linarith
  · have h2' : x.1 0 = 0 := h2
    have h3' : x.1 1 = 0 := h3
    rw [h2', h3'] at hfx'
    norm_num at hfx'

/-- The six vertices of a closed hexagon in the facet `y₃ = 1` of the cube `[-1, 1]⁴`: the points
`(-1/2, 1/2, 0, 1)`, `(0, 0, 1/2, 1)`, `(1/2, 0, -1/2, 1)`, `(0, 1/2, 0, 1)`, `(0, -1/2, 1/2, 1)`,
`(1/2, 0, 0, 1)`, in this order.  They are the vertices of a picture of the trefoil knot with six
straight edges, scaled by `1/2`; that the hexagon is knotted is not proved here. -/
noncomputable def facetHexagon : Fin 6 → Fin 4 → ℝ :=
  ![![-1 / 2, 1 / 2, 0, 1], ![0, 0, 1 / 2, 1], ![1 / 2, 0, -1 / 2, 1], ![0, 1 / 2, 0, 1],
    ![0, -1 / 2, 1 / 2, 1], ![1 / 2, 0, 0, 1]]

/-- The closed hexagon through the six points `Knot.facetHexagon` is a polygonal knot. -/
theorem isPolygonal_facetHexagon :
    IsPolygonal (⋃ i, segment ℝ (facetHexagon i) (facetHexagon (i + 1))) := by
  refine ⟨5, facetHexagon, closedPolygon_injOn_of_forall_ne facetHexagon _ (fun _ _ => rfl) ?_ ?_,
    image_polygonPath facetHexagon⟩
  · intro i h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    fin_cases i <;> simp [facetHexagon] at h0 h1 h2
  · intro i j hij s hs t ht h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    obtain ⟨hs0, hs1⟩ := hs
    obtain ⟨ht0, ht1⟩ := ht
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | (simp [facetHexagon, AffineMap.lineMap_apply] at h0 h1 h2; linarith)

/-- The closed hexagon through the six points `Knot.facetHexagon` lies on the boundary of the
cube. -/
theorem facetHexagon_subset_sphere :
    (⋃ i, segment ℝ (facetHexagon i) (facetHexagon (i + 1))) ⊆ sphere (0 : Fin 4 → ℝ) 1 := by
  have hconv : Convex ℝ {y : Fin 4 → ℝ | (∀ k, |y k| ≤ 1) ∧ y 3 = 1} := by
    have h1 : {y : Fin 4 → ℝ | (∀ k, |y k| ≤ 1) ∧ y 3 = 1} =
        closedBall (0 : Fin 4 → ℝ) 1 ∩ {y | y 3 = 1} := by
      ext y
      simp only [mem_ofPred_eq, mem_inter_iff, mem_closedBall_zero_iff]
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      simp only [Real.norm_eq_abs]
    rw [h1]
    exact (convex_closedBall 0 1).inter
      ((convex_singleton (1 : ℝ)).linear_preimage (LinearMap.proj 3 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ))
  have hv : ∀ i, facetHexagon i ∈ {y : Fin 4 → ℝ | (∀ k, |y k| ≤ 1) ∧ y 3 = 1} := by
    intro i
    refine ⟨fun k => ?_, ?_⟩
    · fin_cases i <;> fin_cases k <;> simp [facetHexagon, abs_le] <;> norm_num
    · fin_cases i <;> simp [facetHexagon]
  intro y hy
  obtain ⟨i, hi⟩ := mem_iUnion.mp hy
  obtain ⟨hle, h3⟩ := hconv.segment_subset (hv i) (hv (i + 1)) hi
  rw [mem_sphere_zero_iff_norm, norm_eq_one_iff]
  exact ⟨hle, 3, by rw [h3]; simp⟩

end Knot
