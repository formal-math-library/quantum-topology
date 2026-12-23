/-
The complement of a great circle in the unit sphere of `ℂ²` is an open solid torus.
-/
import Canon.Lemmas.Manifold3.ComplexSphere
import Canon.Lemmas.Manifold3.LensSpace.SolidTorus
import Canon.Lemmas.Manifold3.RevolutionTorus

/-!
# The complement of the circle `z = 0` in the unit sphere of `ℂ²`

The points `(z, w)` of the unit sphere of `ℂ²` with `z ≠ 0` form an open solid torus: the map
`(z, w) ↦ (w, z / ‖z‖)` is a homeomorphism onto the product of the open unit disc and the circle,
with inverse `(w, u) ↦ (√(1 - ‖w‖²) u, w)`. The circle `w = 0` corresponds to `{0} × S¹`.

## Main definitions and results

* `Manifold3.ComplexSphere.complCircleHomeomorph`: the homeomorphism.
* `Manifold3.ComplexSphere.coe_complCircleHomeomorph_fst`: its disc coordinate is `w`.
* `Manifold3.ComplexSphere.discPoint`: the embedded disc `z ↦ (z, √(1 - ‖z‖²))`, bounded by the
  circle `w = 0` and meeting the circle `z = 0` in one point.
-/

open Metric Set

namespace Manifold3.ComplexSphere

/-- The second coordinate of a point `(z, w)` of the unit sphere of `ℂ²` with `z ≠ 0` has norm
less than `1`. -/
theorem norm_coord_one_lt_one {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hx : (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0) : ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ < 1 := by
  have h := norm_sq_add x
  have h0 : 0 < ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ := norm_pos_iff.mpr hx
  nlinarith [norm_nonneg ((x : EuclideanSpace ℂ (Fin 2)) 1)]

/-- The first coordinate of a point `(z, w)` of the unit sphere of `ℂ²` has norm
`√(1 - ‖w‖²)`. -/
theorem norm_coord_zero_eq_sqrt (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ = √(1 - ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ^ 2) := by
  have h : 1 - ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ^ 2 = ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2 := by
    linarith [norm_sq_add x]
  rw [h, Real.sqrt_sq (norm_nonneg _)]

/-- The map `(z, w) ↦ (w, z / ‖z‖)` from the complement of the circle `z = 0` in the unit sphere
of `ℂ²` to the product of the open unit disc and the circle. -/
noncomputable def complCircleToModel
    (x : {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 // (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0}) :
    ball (0 : ℂ) 1 × Circle :=
  (⟨(x.1 : EuclideanSpace ℂ (Fin 2)) 1, mem_ball_zero_iff.mpr (norm_coord_one_lt_one x.2)⟩,
    RevolutionTorus.direction ((x.1 : EuclideanSpace ℂ (Fin 2)) 0) x.2)

/-- For `w` in the open unit disc, `1 - ‖w‖²` is positive. -/
theorem one_sub_norm_sq_pos (w : ball (0 : ℂ) 1) : 0 < 1 - ‖(w : ℂ)‖ ^ 2 := by
  have h : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.mp w.2
  nlinarith [norm_nonneg (w : ℂ)]

/-- The complex number `√(1 - ‖w‖²) u`, for `u` on the circle, has norm `√(1 - ‖w‖²)`. -/
theorem norm_sqrt_mul_coe (p : ball (0 : ℂ) 1 × Circle) :
    ‖((√(1 - ‖(p.1 : ℂ)‖ ^ 2) : ℝ) : ℂ) * (p.2 : ℂ)‖ = √(1 - ‖(p.1 : ℂ)‖ ^ 2) := by
  rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]

/-- The map `(w, u) ↦ (√(1 - ‖w‖²) u, w)` from the product of the open unit disc and the circle
to the complement of the circle `z = 0` in the unit sphere of `ℂ²`. -/
noncomputable def complCircleOfModel (p : ball (0 : ℂ) 1 × Circle) :
    {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 // (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0} :=
  ⟨mk (((√(1 - ‖(p.1 : ℂ)‖ ^ 2) : ℝ) : ℂ) * (p.2 : ℂ)) (p.1 : ℂ) (by
      rw [norm_sqrt_mul_coe, Real.sq_sqrt (one_sub_norm_sq_pos p.1).le, sub_add_cancel]), by
    rw [mk_zero]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (one_sub_norm_sq_pos p.1)).ne')
      (Circle.coe_ne_zero p.2)⟩

/-- The map `complCircleOfModel` is a left inverse of `complCircleToModel`. -/
theorem complCircleOfModel_toModel
    (x : {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 // (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0}) :
    complCircleOfModel (complCircleToModel x) = x := by
  refine Subtype.ext (ext ?_ rfl)
  have hx : ((‖(x.1 : EuclideanSpace ℂ (Fin 2)) 0‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr x.2)
  show ((√(1 - ‖(x.1 : EuclideanSpace ℂ (Fin 2)) 1‖ ^ 2) : ℝ) : ℂ) *
    ((x.1 : EuclideanSpace ℂ (Fin 2)) 0 / ((‖(x.1 : EuclideanSpace ℂ (Fin 2)) 0‖ : ℝ) : ℂ)) =
      (x.1 : EuclideanSpace ℂ (Fin 2)) 0
  rw [← norm_coord_zero_eq_sqrt x.1]
  field_simp

/-- The map `complCircleOfModel` is a right inverse of `complCircleToModel`. -/
theorem complCircleToModel_ofModel (p : ball (0 : ℂ) 1 × Circle) :
    complCircleToModel (complCircleOfModel p) = p := by
  refine Prod.ext (Subtype.ext rfl) (Circle.ext ?_)
  have hpos := Real.sqrt_pos.mpr (one_sub_norm_sq_pos p.1)
  have h : ((√(1 - ‖(p.1 : ℂ)‖ ^ 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  show ((√(1 - ‖(p.1 : ℂ)‖ ^ 2) : ℝ) : ℂ) * (p.2 : ℂ) /
    ((‖((√(1 - ‖(p.1 : ℂ)‖ ^ 2) : ℝ) : ℂ) * (p.2 : ℂ)‖ : ℝ) : ℂ) = (p.2 : ℂ)
  rw [norm_sqrt_mul_coe]
  field_simp

/-- The map `(z, w) ↦ (w, z / ‖z‖)` is continuous. -/
theorem continuous_complCircleToModel : Continuous complCircleToModel := by
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
  · exact (continuous_coord 1).comp continuous_subtype_val
  · refine Continuous.div ((continuous_coord 0).comp continuous_subtype_val)
      (Complex.continuous_ofReal.comp ((continuous_coord 0).comp continuous_subtype_val).norm) ?_
    intro x
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr x.2)

/-- The map `(w, u) ↦ (√(1 - ‖w‖²) u, w)` is continuous. -/
theorem continuous_complCircleOfModel : Continuous complCircleOfModel := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  have h1 : Continuous fun p : ball (0 : ℂ) 1 × Circle => (p.1 : ℂ) :=
    continuous_subtype_val.comp continuous_fst
  have h2 : Continuous fun p : ball (0 : ℂ) 1 × Circle => (p.2 : ℂ) :=
    continuous_subtype_val.comp continuous_snd
  have h3 : Continuous fun p : ball (0 : ℂ) 1 × Circle =>
      ((√(1 - ‖(p.1 : ℂ)‖ ^ 2) : ℝ) : ℂ) * (p.2 : ℂ) :=
    (Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp (continuous_const.sub (h1.norm.pow 2)))).mul h2
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact h3
  · exact h1

/-- The complement of the circle `z = 0` in the unit sphere of `ℂ²` is an open solid torus: it is
homeomorphic to the product of the open unit disc and the circle, by `(z, w) ↦ (w, z / ‖z‖)`. -/
noncomputable def complCircleHomeomorph :
    {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 // (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0} ≃ₜ
      ball (0 : ℂ) 1 × Circle where
  toFun := complCircleToModel
  invFun := complCircleOfModel
  left_inv := complCircleOfModel_toModel
  right_inv := complCircleToModel_ofModel
  continuous_toFun := continuous_complCircleToModel
  continuous_invFun := continuous_complCircleOfModel

/-- The disc coordinate of the image of `(z, w)` under the homeomorphism is `w`. -/
theorem coe_complCircleHomeomorph_fst
    (x : {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 // (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0}) :
    ((complCircleHomeomorph x).1 : ℂ) = (x.1 : EuclideanSpace ℂ (Fin 2)) 1 :=
  rfl

/-- The circle coordinate of the image of `(z, w)` under the homeomorphism is `z / ‖z‖`. -/
theorem coe_complCircleHomeomorph_snd
    (x : {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 // (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0}) :
    ((complCircleHomeomorph x).2 : ℂ) =
      (x.1 : EuclideanSpace ℂ (Fin 2)) 0 / (‖(x.1 : EuclideanSpace ℂ (Fin 2)) 0‖ : ℂ) :=
  rfl

/-- The point `(z, √(1 - ‖z‖²))` of the unit sphere of `ℂ²`, for `z` in the closed unit disc. -/
noncomputable def discPoint (z : closedBall (0 : ℂ) 1) :
    sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  mk (z : ℂ) ((√(1 - ‖(z : ℂ)‖ ^ 2) : ℝ) : ℂ) (by
    have h : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2
    have h' : 0 ≤ 1 - ‖(z : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (z : ℂ)]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h']
    ring)

/-- The first coordinate of `(z, √(1 - ‖z‖²))` is `z`. -/
theorem discPoint_zero (z : closedBall (0 : ℂ) 1) :
    (discPoint z : EuclideanSpace ℂ (Fin 2)) 0 = z :=
  rfl

/-- The second coordinate of `(z, √(1 - ‖z‖²))` is `√(1 - ‖z‖²)`. -/
theorem discPoint_one (z : closedBall (0 : ℂ) 1) :
    (discPoint z : EuclideanSpace ℂ (Fin 2)) 1 = ((√(1 - ‖(z : ℂ)‖ ^ 2) : ℝ) : ℂ) :=
  rfl

/-- The map `z ↦ (z, √(1 - ‖z‖²))` is continuous. -/
theorem continuous_discPoint : Continuous discPoint := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous fun z : closedBall (0 : ℂ) 1 => (z : ℂ) := continuous_subtype_val
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact h1
  · exact Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp (continuous_const.sub (h1.norm.pow 2)))

/-- The map `z ↦ (z, √(1 - ‖z‖²))` embeds the closed unit disc in the unit sphere of `ℂ²`. -/
theorem isEmbedding_discPoint : Topology.IsEmbedding discPoint := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  refine (continuous_discPoint.isClosedEmbedding fun z z' h => Subtype.ext ?_).isEmbedding
  have h0 := congrArg (fun x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
    (x : EuclideanSpace ℂ (Fin 2)) 0) h
  exact h0

/-- The image of the unit circle under `z ↦ (z, √(1 - ‖z‖²))` is the circle `w = 0`. -/
theorem image_discPoint_sphere :
    discPoint '' {z | ‖(z : ℂ)‖ = 1} =
      {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | (x : EuclideanSpace ℂ (Fin 2)) 1 = 0} := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' : ‖(z : ℂ)‖ = 1 := hz
    show (discPoint z : EuclideanSpace ℂ (Fin 2)) 1 = 0
    rw [discPoint_one, hz']
    norm_num
  · intro hx
    have hx' : (x : EuclideanSpace ℂ (Fin 2)) 1 = 0 := hx
    have h := norm_sq_add x
    rw [hx', norm_zero] at h
    have h1 : ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ = 1 := by
      nlinarith [norm_nonneg ((x : EuclideanSpace ℂ (Fin 2)) 0)]
    refine ⟨⟨(x : EuclideanSpace ℂ (Fin 2)) 0, mem_closedBall_zero_iff.mpr h1.le⟩, h1, ?_⟩
    refine ext rfl ?_
    rw [discPoint_one, hx']
    show ((√(1 - ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2) : ℝ) : ℂ) = 0
    rw [h1]
    norm_num

/-- The disc `z ↦ (z, √(1 - ‖z‖²))` meets the circle `z = 0` in exactly one point. -/
theorem existsUnique_mem_range_discPoint :
    ∃! x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      x ∈ range discPoint ∧ (x : EuclideanSpace ℂ (Fin 2)) 0 = 0 := by
  refine ⟨discPoint ⟨0, by simp⟩, ⟨mem_range_self _, rfl⟩, ?_⟩
  rintro _ ⟨⟨z, rfl⟩, hz⟩
  have hz' : (z : ℂ) = 0 := hz
  exact congrArg discPoint (Subtype.ext hz')

end Manifold3.ComplexSphere
