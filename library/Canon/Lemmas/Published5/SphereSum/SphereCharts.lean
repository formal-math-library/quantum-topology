/-
Two charts of the 3-sphere in which the unknot is an axis.
-/
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.SphereInversion
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.RibbonGraph.InManifoldFigure
import Canon.Lemmas.RibbonGraph.RoundSphere

/-!
# Two charts of the 3-sphere in which the unknot is an axis

The two stereographic charts `x ↦ (2x₀, ±(‖x‖² - 1), 2x₁, 2x₂) / (‖x‖² + 1)` of the 3-sphere are two
balls of the sphere, one of which preserves and the other reverses the orientation.  Their
transition map is the inversion in the unit sphere, and the unknot `RibbonGraphB.roundGraph` is the
first axis of space in both of them, framed by the second axis.

* `Published5.UnknotBalls.chart ε`: the two charts.
* `Published5.UnknotBalls.mem_strands_iff`: the ribbon of the unknot, in coordinates.
-/

open Set Metric Module
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace Published5.UnknotBalls

open Knot Manifold

/-- The sign `1` or `-1`. -/
def sign (ε : Bool) : ℝ := if ε then 1 else -1

/-- The square of a sign is `1`. -/
theorem sign_mul_self (ε : Bool) : sign ε * sign ε = 1 := by cases ε <;> simp [sign]

/-- The linear map `(x₀, x₁, x₂, x₃) ↦ (x₀, ± x₃, x₁, x₂)` of `ℝ⁴`. -/
def turnLinear (ε : Bool) : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun x := !₂[x 0, sign ε * x 3, x 1, x 2]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [mul_add]
  map_smul' r x := by
    ext i
    fin_cases i <;> simp [mul_left_comm]

/-- The map keeps the norms. -/
theorem norm_turnLinear (ε : Bool) (x : EuclideanSpace ℝ (Fin 4)) : ‖turnLinear ε x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  have h : (sign ε * x 3) ^ 2 = x 3 ^ 2 := by
    rw [mul_pow, sq (sign ε), sign_mul_self, one_mul]
  simp only [Fin.sum_univ_four, turnLinear, Real.norm_eq_abs, sq_abs]
  simp [h]
  ring

/-- The linear isometry `(x₀, x₁, x₂, x₃) ↦ (x₀, ± x₃, x₁, x₂)` of `ℝ⁴`. -/
def turn (ε : Bool) : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometry.toLinearIsometryEquiv ⟨turnLinear ε, norm_turnLinear ε⟩ rfl

/-- The isometry in coordinates. -/
theorem turn_apply (ε : Bool) (x : EuclideanSpace ℝ (Fin 4)) :
    turn ε x = !₂[x 0, sign ε * x 3, x 1, x 2] :=
  rfl

/-- The determinant of the isometry is the given sign. -/
theorem det_turn (ε : Bool) :
    LinearMap.det ((turn ε).toLinearEquiv :
      EuclideanSpace ℝ (Fin (3 + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (3 + 1))) = sign ε := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis ((turn ε).toLinearEquiv :
      EuclideanSpace ℝ (Fin (3 + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (3 + 1))) =
      !![1, 0, 0, 0; 0, 0, 0, sign ε; 0, 1, 0, 0; 0, 0, 1, 0] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [turn_apply]
  rw [h]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-- The two stereographic charts of the 3-sphere whose centres are `(0, -1, 0, 0)` and
`(0, 1, 0, 0)`. -/
def chart (ε : Bool) (x : EuclideanSpace ℝ (Fin 3)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  sphereEquiv (turn ε) (stereoInv x)

/-- The charts in coordinates. -/
theorem coe_chart (ε : Bool) (x : EuclideanSpace ℝ (Fin 3)) :
    (chart ε x : EuclideanSpace ℝ (Fin 4)) =
      !₂[2 * x 0 / (‖x‖ ^ 2 + 1), sign ε * ((‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1)),
        2 * x 1 / (‖x‖ ^ 2 + 1), 2 * x 2 / (‖x‖ ^ 2 + 1)] := by
  rw [chart, coe_sphereEquiv, turn_apply, stereoInv_apply]
  ext i
  fin_cases i <;> simp

/-- The transition map of the two charts is the inversion in the unit sphere. -/
theorem chart_eq_chart_not_inversion (ε : Bool) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    chart ε x = chart (!ε) (EuclideanGeometry.inversion 0 1 x) := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hpos : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
  have hi : EuclideanGeometry.inversion 0 1 x = (‖x‖⁻¹ ^ 2) • x := by
    simp [EuclideanGeometry.inversion, dist_zero_right]
  have hni : ‖EuclideanGeometry.inversion 0 1 x‖ = ‖x‖⁻¹ := by
    rw [hi, norm_smul, norm_pow, norm_inv, norm_norm]
    field_simp
  have hs : sign (!ε) = -sign ε := by cases ε <;> simp [sign]
  apply Subtype.ext
  rw [coe_chart, coe_chart, hni, hi, hs]
  ext i
  fin_cases i <;> simp <;> field_simp <;> ring

/-- The charts are injective. -/
theorem injective_chart (ε : Bool) : Function.Injective (chart ε) :=
  (sphereEquiv (turn ε)).injective.comp stereoInv_injective

/-- The charts are local diffeomorphisms. -/
theorem isLocalDiffeomorph_chart (ε : Bool) : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (chart ε) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let D : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    ⟨sphereEquiv (turn ε), (contMDiff_sphereEquiv (turn ε)).of_le le_top,
      (contMDiff_sphereEquiv (turn ε).symm).of_le le_top⟩
  exact fun x => (isLocalDiffeomorph_stereoInv x).comp _ _ (D.isLocalDiffeomorph _)

/-- One of the charts preserves the orientation and the other reverses it. -/
theorem preserves_chart (ε : Bool) :
    (Orientation.euclidean 3).Preserves (if ε then sphereOrientation 3 else -sphereOrientation 3)
      (chart ε) := by
  have hs : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 3) (sphereEquiv (turn ε)) x := fun x => by
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
    exact (contMDiff_sphereEquiv (n := 3) (turn ε) x).mdifferentiableAt (by simp)
  have h : (sphereOrientation 3).Preserves
      (if ε then sphereOrientation 3 else -sphereOrientation 3) (sphereEquiv (turn ε)) := by
    cases ε
    · exact (reverses_sphereEquiv_iff 3 (turn false)).2 (by rw [det_turn]; simp [sign])
    · exact (preserves_sphereEquiv_iff 3 (turn true)).2 (by rw [det_turn]; simp [sign])
  exact fun x => (h _).comp (preserves_stereoInv x) (hs _)
    (contMDiff_stereoInv.mdifferentiableAt (by simp))

/-- Each chart covers the sphere but for the centre of the other. -/
theorem range_chart (ε : Bool) : range (chart ε) = {chart (!ε) 0}ᶜ := by
  have h0 : chart (!ε) 0 = sphereEquiv (turn ε) spherePole := by
    apply Subtype.ext
    rw [coe_chart, coe_sphereEquiv, turn_apply]
    ext i
    fin_cases i <;> cases ε <;> simp [sign, spherePole]
  have h1 : range (chart ε) = sphereEquiv (turn ε) '' range stereoInv := range_comp _ _
  rw [h1, range_stereoInv_eq_compl_pole, image_compl_eq (sphereEquiv (turn ε)).bijective,
    image_singleton, h0]

/-- Outside the open unit ball of one chart lies the closed unit ball of the other. -/
theorem compl_image_ball (ε : Bool) :
    (chart ε '' ball 0 1)ᶜ = chart (!ε) '' closedBall 0 1 := by
  have hn : ∀ x : EuclideanSpace ℝ (Fin 3), ‖EuclideanGeometry.inversion 0 1 x‖ = 1 / ‖x‖ :=
    fun x => by
      simpa using EuclideanGeometry.dist_inversion_center (0 : EuclideanSpace ℝ (Fin 3)) x 1
  have hr : range (chart (!ε)) = {chart ε 0}ᶜ := by rw [range_chart, Bool.not_not]
  ext p
  constructor
  · intro hp
    have hp0 : p ∈ range (chart (!ε)) := by
      rw [hr]
      rintro rfl
      exact hp ⟨0, mem_ball_self one_pos, rfl⟩
    obtain ⟨x, rfl⟩ := hp0
    refine ⟨x, mem_closedBall_zero_iff.2 (not_lt.1 fun hx => hp ?_), rfl⟩
    have hx0 : 0 < ‖x‖ := one_pos.trans hx
    refine ⟨EuclideanGeometry.inversion 0 1 x, ?_, ?_⟩
    · rw [mem_ball_zero_iff, hn]
      exact (div_lt_one hx0).2 hx
    · rw [chart_eq_chart_not_inversion _ (norm_pos_iff.1 hx0), Bool.not_not]
  · rintro ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    rw [mem_closedBall_zero_iff] at hx
    rw [mem_ball_zero_iff] at hy
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact (range_chart ε).subset (mem_range_self y) hxy
    rw [chart_eq_chart_not_inversion _ hx0, Bool.not_not] at hxy
    rw [injective_chart ε hxy, hn, div_lt_one (norm_pos_iff.2 hx0)] at hy
    exact hy.not_ge hx

/-- The unit balls of the two charts are disjoint. -/
theorem disjoint_image_ball : Disjoint (chart false '' ball 0 1) (chart true '' ball 0 1) :=
  subset_compl_iff_disjoint_right.1
    ((image_mono ball_subset_closedBall).trans (compl_image_ball true).superset)

/-- A tangent vector of the 3-sphere, read in `ℝ⁴`. -/
def read {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (v : TangentSpace (𝓡 3) p) :
    EuclideanSpace ℝ (Fin 4) :=
  mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1 →
    EuclideanSpace ℝ (Fin (3 + 1))) p v

/-- A tangent vector is determined by its reading in `ℝ⁴`. -/
theorem read_injective (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Function.Injective (read (p := p)) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact injective_mvfderiv_subtypeVal_sphere (n := 3) p

/-- The velocity `(-p₁, p₀, 0, 0)` at the point `p` of the rotation of the first two
coordinates. -/
def velocity (p : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) := !₂[-p 1, p 0, 0, 0]

/-- The differential of a chart is read as the differential of the chart in coordinates. -/
theorem read_mfderiv_chart (ε : Bool) (x v : EuclideanSpace ℝ (Fin 3)) :
    read (mfderiv (𝓡 3) (𝓡 3) (chart ε) x v) =
      fderiv ℝ (fun y => (chart ε y : EuclideanSpace ℝ (Fin 4))) x v :=
  (fderiv_coe_sphere_comp_apply 3 ((isLocalDiffeomorph_chart ε x).mdifferentiableAt (by simp))
    v).symm

/-- The charts are differentiable in coordinates. -/
theorem differentiable_coe_chart (ε : Bool) :
    Differentiable ℝ fun y => (chart ε y : EuclideanSpace ℝ (Fin 4)) := by
  have h : (fun y => (chart ε y : EuclideanSpace ℝ (Fin 4))) = fun y => turn ε (stereoInv y) := rfl
  rw [h]
  exact (turn ε).toContinuousLinearEquiv.differentiable.comp
    (contDiff_coe_stereoInv.differentiable (by simp))

/-- The velocity of the first axis in the two charts. -/
theorem read_mfderiv_chart_single_zero (ε : Bool) (t : ℝ) :
    read (mfderiv (𝓡 3) (𝓡 3) (chart ε) (EuclideanSpace.single 0 t)
      (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) =
      (sign ε * (2 / (t ^ 2 + 1))) • velocity (chart ε (EuclideanSpace.single 0 t)) := by
  rw [read_mfderiv_chart]
  have hp : HasDerivAt (fun s : ℝ => (EuclideanSpace.single 0 s : EuclideanSpace ℝ (Fin 3)))
      (EuclideanSpace.single 0 (1 : ℝ)) t := by
    rw [hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    · simpa using hasDerivAt_id' t
    · simpa using hasDerivAt_const t (0 : ℝ)
    · simpa using hasDerivAt_const t (0 : ℝ)
  have h := (differentiable_coe_chart ε _).hasFDerivAt.comp_hasDerivAt t hp
  refine h.unique ?_
  have hpos : t ^ 2 + 1 ≠ 0 := by positivity
  have hσ := sign_mul_self ε
  have hq : HasDerivAt (fun s : ℝ => s ^ 2 + 1) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const 1
  have hr : HasDerivAt (fun s : ℝ => s ^ 2 - 1) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).sub_const 1
  rw [hasDerivAt_euclidean_iff]
  intro i
  simp only [Function.comp_apply, coe_chart]
  fin_cases i
  · refine (((hasDerivAt_id t).const_mul 2).fun_div hq hpos).congr_deriv ?_ |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by simp)
    simp [velocity]
    field_simp
    linear_combination (t ^ 2 - 1) * hσ
  · refine ((hr.fun_div hq hpos).const_mul (sign ε)).congr_deriv ?_
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp)
    simp [velocity]
    field_simp
    ring
  · simpa [velocity] using hasDerivAt_const t (0 : ℝ)
  · simpa [velocity] using hasDerivAt_const t (0 : ℝ)

/-- The image of the second axis at a point of the first axis, in the two charts. -/
theorem read_mfderiv_chart_single_one (ε : Bool) (t : ℝ) :
    read (mfderiv (𝓡 3) (𝓡 3) (chart ε) (EuclideanSpace.single 0 t)
      (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) =
      (2 / (t ^ 2 + 1)) • (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) := by
  rw [read_mfderiv_chart]
  have hp : HasDerivAt (fun s : ℝ => (EuclideanSpace.single 0 t + EuclideanSpace.single 1 s :
      EuclideanSpace ℝ (Fin 3))) (EuclideanSpace.single 1 (1 : ℝ)) 0 := by
    rw [hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    · simpa using hasDerivAt_const (0 : ℝ) t
    · simpa using hasDerivAt_id' (0 : ℝ)
    · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have h := (differentiable_coe_chart ε _).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hp
    (show EuclideanSpace.single 0 t = _ by simp)
  refine h.unique ?_
  have hn : ∀ s : ℝ, ‖(EuclideanSpace.single 0 t + EuclideanSpace.single 1 s :
      EuclideanSpace ℝ (Fin 3))‖ ^ 2 = t ^ 2 + s ^ 2 := fun s => by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]
  have hpos : t ^ 2 + 0 ^ 2 + 1 ≠ 0 := by positivity
  have hq : HasDerivAt (fun s : ℝ => t ^ 2 + s ^ 2 + 1) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_add (t ^ 2)).add_const 1
  have hr : HasDerivAt (fun s : ℝ => t ^ 2 + s ^ 2 - 1) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_add (t ^ 2)).sub_const 1
  rw [hasDerivAt_euclidean_iff]
  intro i
  simp only [Function.comp_apply, coe_chart, hn]
  fin_cases i
  · refine ((hasDerivAt_const (0 : ℝ) (2 * t)).fun_div hq hpos).congr_deriv ?_
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp)
    simp
  · refine ((hr.fun_div hq hpos).const_mul (sign ε)).congr_deriv ?_
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp)
    simp
  · refine (((hasDerivAt_id (0 : ℝ)).const_mul 2).fun_div hq hpos).congr_deriv ?_
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp)
    simp
    field_simp
  · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)

open RibbonGraphB CategoryTheory MonoidalCategory

/-- The image of the vertical framing vector of the round circle of the cube in the 3-sphere. -/
theorem fderiv_coe_roundChart_framing (s : ℝ) :
    fderiv ℝ (fun q => (roundChart q : EuclideanSpace ℝ (Fin 4))) (roundStrand s) (0, 0, 1) =
      (4 : ℝ) • EuclideanSpace.single 2 1 := by
  have hd : DifferentiableAt ℝ (fun q => (roundChart q : EuclideanSpace ℝ (Fin 4)))
      (roundStrand s) :=
    ((contDiff_coe_stereoInv.comp contDiff_roundScale).differentiable (by simp)) _
  have hp : HasDerivAt (fun h : ℝ => roundStrand s + h • ((0, 0, 1) : ℝ × ℝ × ℝ)) (0, 0, 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0, 0, 1) : ℝ × ℝ × ℝ)).const_add
      (roundStrand s)
  have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hp (by simp)
  refine h.unique ?_
  have hc : ∀ h : ℝ, roundScale (roundStrand s + h • ((0, 0, 1) : ℝ × ℝ × ℝ)) =
      !₂[Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 4 * h] := fun h => by
    rw [roundScale, Skein.ofCoords3_apply]
    ext i
    fin_cases i <;> simp [roundStrand]
  have hn : ∀ h : ℝ, ‖roundScale (roundStrand s + h • ((0, 0, 1) : ℝ × ℝ × ℝ))‖ ^ 2 =
      1 + 16 * h ^ 2 := fun h => by
    rw [hc, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, mul_pow]
    norm_num
  have hpos : 1 + 16 * (0 : ℝ) ^ 2 + 1 ≠ 0 := by norm_num
  have hq : HasDerivAt (fun s : ℝ => 1 + 16 * s ^ 2 + 1) 0 0 := by
    simpa using (((hasDerivAt_pow 2 (0 : ℝ)).const_mul 16).const_add 1).add_const 1
  have hr : HasDerivAt (fun s : ℝ => 1 + 16 * s ^ 2 - 1) 0 0 := by
    simpa using (((hasDerivAt_pow 2 (0 : ℝ)).const_mul 16).const_add 1).sub_const 1
  rw [hasDerivAt_euclidean_iff]
  intro i
  simp only [Function.comp_apply, roundChart, stereoInv_apply, hn]
  simp only [hc]
  fin_cases i
  · refine ((hasDerivAt_const (0 : ℝ) (2 * Real.cos (2 * Real.pi * s))).fun_div hq
      hpos).congr_deriv ?_ |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp)
    simp
  · refine ((hasDerivAt_const (0 : ℝ) (2 * Real.sin (2 * Real.pi * s))).fun_div hq
      hpos).congr_deriv ?_ |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp)
    simp
  · refine ((((hasDerivAt_id (0 : ℝ)).const_mul 4).const_mul 2).fun_div hq hpos).congr_deriv ?_
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp)
    simp
    norm_num
  · refine (hr.fun_div hq hpos).congr_deriv ?_
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp)
    simp

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The ribbon of the unknot in coordinates.**  Its points are those of the great circle
`x₂ = x₃ = 0`, its directions are the positive or the negative multiples of the velocity of the
rotation, and it is framed by the third coordinate vector of `ℝ⁴`. -/
theorem mem_strands_iff (X : C) (d : Bool) {z : Σ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C} :
    z ∈ (roundGraph X d).strands ↔
      ((z.1 : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (z.1 : EuclideanSpace ℝ (Fin 4)) 3 = 0) ∧
        (∃ a > (0 : ℝ), read z.2.1 = (outward d * a) • velocity z.1) ∧
        (∃ b > (0 : ℝ), ∃ c : ℝ,
          read z.2.2.1 = b • EuclideanSpace.single 2 1 + c • velocity z.1) ∧ z.2.2.2 = X := by
  have hread : ∀ (s : ℝ) (v : ℝ × ℝ × ℝ), read (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) roundChart
      (roundStrand s) v) =
      fderiv ℝ (fun q => (roundChart q : EuclideanSpace ℝ (Fin 4))) (roundStrand s) v :=
    fun s v => (RibbonGraphB.fderiv_coe_sphere_comp_apply
      (contMDiff_roundChart.mdifferentiableAt (by simp)) v).symm
  have hvel : ∀ s : ℝ, velocity (roundChart (roundStrand s)) =
      !₂[-Real.sin (2 * Real.pi * s), Real.cos (2 * Real.pi * s), 0, 0] := fun s => by
    rw [velocity, coe_roundChart_roundStrand]
    rfl
  have h1 : ∀ s a : ℝ, read (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) roundChart (roundStrand s)
      ((a * outward d) • deriv roundStrand s)) =
      (outward d * (a * (2 * Real.pi))) • velocity (roundChart (roundStrand s)) := fun s a => by
    rw [hread, map_smul, fderiv_coe_roundChart_deriv_roundStrand, smul_smul, hvel]
    congr 1
    ring
  have h2 : ∀ s b c : ℝ, read (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) roundChart (roundStrand s)
      (b • ((0, 0, 1) : ℝ × ℝ × ℝ) + c • deriv roundStrand s)) =
      (b * 4) • EuclideanSpace.single 2 1 +
        (c * (2 * Real.pi)) • velocity (roundChart (roundStrand s)) := fun s b c => by
    rw [hread, map_add, map_smul, map_smul, fderiv_coe_roundChart_deriv_roundStrand,
      fderiv_coe_roundChart_framing, smul_smul, smul_smul, hvel]
  have hpi := Real.pi_pos
  constructor
  · intro h
    obtain ⟨r, s, -, a, ha, b, hb, c, rfl⟩ := (roundDrawing X d).mem_strands_graph_iff.1 h
    refine ⟨?_, ⟨a * (2 * Real.pi), by positivity, h1 s a⟩, ⟨b * 4, by positivity,
      c * (2 * Real.pi), h2 s b c⟩, rfl⟩
    show (roundChart (roundStrand s) : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧
      (roundChart (roundStrand s) : EuclideanSpace ℝ (Fin 4)) 3 = 0
    rw [coe_roundChart_roundStrand]
    exact ⟨rfl, rfl⟩
  · obtain ⟨p, τ, n, Y⟩ := z
    rintro ⟨hp, ⟨a, ha, hτ⟩, ⟨b, hb, c, hn⟩, rfl⟩
    have hp' : p ∈ roundChart '' (roundStrand '' Icc (0 : ℝ) 1) := by
      rw [← range_roundStrand_eq_image, roundChart_image_range_roundStrand]
      exact hp
    obtain ⟨_, ⟨s, hs, rfl⟩, rfl⟩ := hp'
    refine (roundDrawing _ d).mem_strands_graph_iff.2 ⟨(0 : Fin 1), s, hs, a / (2 * Real.pi),
      by positivity, b / 4, by positivity, c / (2 * Real.pi), ?_⟩
    refine sigma_tangent_ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · refine read_injective (roundChart (roundStrand s)) (hτ.trans ?_)
      refine Eq.trans ?_ (h1 s (a / (2 * Real.pi))).symm
      congr 2
      field_simp
    · refine read_injective (roundChart (roundStrand s)) (hn.trans ?_)
      refine Eq.trans ?_ (h2 s (b / 4) (c / (2 * Real.pi))).symm
      congr 2 <;> field_simp

/-- The unknot has no coupons. -/
theorem coupons_roundGraph (X : C) (d : Bool) : (roundGraph X d).coupons = ∅ := by
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro w ⟨w₀, ⟨c, -⟩, -⟩
  exact c.elim0

end Published5.UnknotBalls
