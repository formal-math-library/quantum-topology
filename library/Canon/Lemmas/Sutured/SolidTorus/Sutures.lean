/-
The exterior of a great circle of the 3-sphere with two meridians of the circle as sutures.
-/
import Canon.Knot.Tube
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Knot.TubeFrame
import Canon.Lemmas.Surgery.UnknotFilling
import Canon.Lemmas.Sutured.SolidTorus

/-!
# The exterior of a great circle with two meridional sutures

The boundary torus `x₀² + x₁² = 1/2` of the solid torus `x₀² + x₁² ≤ 1/2` carries two sutures, the
circles `(x₀, x₁) = ± (1/√2, 0)`.  They are meridians of the great circle `x₂ = x₃ = 0`, whose
exterior the solid torus is, and so longitudes of the solid torus itself, parallel to its core
`x₀ = x₁ = 0`.  Between them `R₊` is the annulus `x₁ ≥ 1/2` and `R₋` the annulus `x₁ ≤ -1/2`.  The
sutures run in opposite directions.

## Main definitions

* `Sutured.SolidTorus.sutures`: the sutured structure on the solid torus.

## Main results

* `Sutured.SolidTorus.range_val_eq_exterior`: the solid torus is the exterior of the standard tube.
* `Sutured.SolidTorus.image_suture`: the sutures are meridians of that tube.
-/

open scoped Manifold ContDiff Topology
open Module Set Manifold Filter

noncomputable section

namespace Sutured.SolidTorus

attribute [local instance] finrank_real_complex_fact' Manifold.fact_finrank_euclideanSpace_succ

/-- The sign of `x₀` on the two sutures. -/
def side (i : Fin 2) : ℝ := if i = 0 then 1 else -1

theorem side_mul_side (i : Fin 2) : side i * side i = 1 := by
  unfold side; split_ifs <;> norm_num

theorem side_ne_zero (i : Fin 2) : side i ≠ 0 := fun h => by
  simpa [h] using side_mul_side i

/-- The point of space at the parameters `p` of the collar of the suture `i`. -/
def collarPoint (i : Fin 2) (p : Circle × ℝ) : Space :=
  (Real.sqrt 2)⁻¹ • !₂[side i * (Real.sqrt (1 + p.2 ^ 2))⁻¹, p.2 * (Real.sqrt (1 + p.2 ^ 2))⁻¹,
    (p.1 : ℂ).re, -(side i * (p.1 : ℂ).im)]

theorem strictMono_div_sqrt_one_add_sq : StrictMono fun t : ℝ => t / Real.sqrt (1 + t ^ 2) := by
  intro a b h
  simp only [← Real.sin_arctan]
  exact Real.strictMonoOn_sin
    (Ioo_subset_Icc_self ⟨Real.neg_pi_div_two_lt_arctan a, Real.arctan_lt_pi_div_two a⟩)
    (Ioo_subset_Icc_self ⟨Real.neg_pi_div_two_lt_arctan b, Real.arctan_lt_pi_div_two b⟩)
    (Real.arctan_strictMono h)

theorem hasDerivAt_inv_sqrt_one_add_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ => (Real.sqrt (1 + s ^ 2))⁻¹)
      (-(t * (Real.sqrt (1 + t ^ 2))⁻¹ ^ 3)) t := by
  have h : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_id t).pow 2).const_add 1
  refine ((h.sqrt (by positivity)).inv (by positivity)).congr_deriv ?_
  field_simp

theorem contMDiff_circle_coe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) :=
  contMDiff_coe_sphere

theorem re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  rw [← Complex.sq_norm_sub_sq_re, Circle.norm_coe]; ring

theorem inv_sqrt_two_eq : (1 : ℝ) / Real.sqrt (1 + 1 ^ 2) = (Real.sqrt 2)⁻¹ := by norm_num

theorem inv_sqrt_two_sq : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
  rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]

theorem inv_sqrt_one_add_sq (t : ℝ) : (Real.sqrt (1 + t ^ 2))⁻¹ ^ 2 * (1 + t ^ 2) = 1 := by
  rw [inv_pow, Real.sq_sqrt (by positivity)]
  field_simp

theorem radial_collarPoint (i : Fin 2) (p : Circle × ℝ) : radial (collarPoint i p) = 1 / 2 := by
  simp [radial, collarPoint]
  linear_combination ((Real.sqrt (1 + p.2 ^ 2))⁻¹ ^ 2 * (Real.sqrt 2)⁻¹ ^ 2) * side_mul_side i +
    (Real.sqrt 2)⁻¹ ^ 2 * inv_sqrt_one_add_sq p.2 + inv_sqrt_two_sq

theorem sq_add_sq_collarPoint (i : Fin 2) (p : Circle × ℝ) :
    collarPoint i p 2 ^ 2 + collarPoint i p 3 ^ 2 = 1 / 2 := by
  simp [collarPoint]
  linear_combination ((Real.sqrt 2)⁻¹ ^ 2 * (p.1 : ℂ).im ^ 2) * side_mul_side i +
    (Real.sqrt 2)⁻¹ ^ 2 * re_sq_add_im_sq p.1 + inv_sqrt_two_sq

theorem collarPoint_mem_sphere (i : Fin 2) (p : Circle × ℝ) :
    collarPoint i p ∈ Metric.sphere (0 : Space) 1 := by
  rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, one_pow,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  have h := radial_collarPoint i p
  unfold radial at h
  simp only [Real.norm_eq_abs, sq_abs]
  linarith [sq_add_sq_collarPoint i p]

/-- The collar of the suture `i`. -/
def collar (i : Fin 2) (p : Circle × ℝ) : SolidTorus :=
  mk ⟨collarPoint i p, collarPoint_mem_sphere i p⟩ (by
    show 0 ≤ 1 / 2 - radial (collarPoint i p)
    rw [radial_collarPoint, sub_self])

@[simp]
theorem ambient_collar (i : Fin 2) (p : Circle × ℝ) : (collar i p).ambient = collarPoint i p := rfl

theorem collar_mem_boundary (i : Fin 2) (p : Circle × ℝ) :
    collar i p ∈ (𝓡∂ 3).boundary SolidTorus :=
  (mem_boundary_iff _).2 (radial_collarPoint i p)

theorem collarPoint_one (i : Fin 2) (p : Circle × ℝ) :
    collarPoint i p 1 = (Real.sqrt 2)⁻¹ * (p.2 / Real.sqrt (1 + p.2 ^ 2)) := by
  simp [collarPoint, div_eq_mul_inv]

theorem contMDiff_collarPoint (i : Fin 2) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Space) ∞ (collarPoint i) := by
  have h1 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) ∞
      fun p : Circle × ℝ => ((p.1 : ℂ), p.2) :=
    (contMDiff_circle_coe.comp contMDiff_fst).prodMk_space contMDiff_snd
  have h2 : ContDiff ℝ ∞ fun q : ℂ × ℝ => (Real.sqrt 2)⁻¹ •
      (!₂[side i * (Real.sqrt (1 + q.2 ^ 2))⁻¹, q.2 * (Real.sqrt (1 + q.2 ^ 2))⁻¹,
        q.1.re, -(side i * q.1.im)] : Space) := by
    have hr : ContDiff ℝ ∞ fun q : ℂ × ℝ => (Real.sqrt (1 + q.2 ^ 2))⁻¹ :=
      ((contDiff_const.add (contDiff_snd.pow 2)).sqrt fun q => by positivity).inv
        fun q => by positivity
    rw [contDiff_euclidean]
    intro j
    simp only [PiLp.smul_apply, smul_eq_mul]
    refine contDiff_const.mul ?_
    fin_cases j
    · exact contDiff_const.mul hr
    · exact contDiff_snd.mul hr
    · exact Complex.reCLM.contDiff.comp contDiff_fst
    · exact (contDiff_const.mul (Complex.imCLM.contDiff.comp contDiff_fst)).neg
  exact (h2.comp_contMDiff h1).congr fun _ => rfl

theorem contMDiff_collar (i : Fin 2) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (collar i) :=
  contMDiff_mk ((contMDiff_collarPoint i).codRestrict_sphere (collarPoint_mem_sphere i))

theorem side_mul_collarPoint_zero_pos (i : Fin 2) (p : Circle × ℝ) :
    0 < side i * collarPoint i p 0 := by
  have e : side i * collarPoint i p 0 = (Real.sqrt 2)⁻¹ * (Real.sqrt (1 + p.2 ^ 2))⁻¹ := by
    simp [collarPoint]
    linear_combination ((Real.sqrt 2)⁻¹ * (Real.sqrt (1 + p.2 ^ 2))⁻¹) * side_mul_side i
  rw [e]
  positivity

theorem sq_two_add_sq_three_pos (p : SolidTorus) :
    0 < p.ambient 2 ^ 2 + p.ambient 3 ^ 2 := by
  have h1 : 0 ≤ 1 / 2 - radial p.ambient := p.2
  have h2 := sum_sq_ambient p
  unfold radial at h1
  linarith

/-- The direction of `(x₂, -σ x₃)`, the longitude of a point. -/
def direction (i : Fin 2) (p : SolidTorus) : Circle :=
  ⟨⟨p.ambient 2 / Real.sqrt (p.ambient 2 ^ 2 + p.ambient 3 ^ 2),
    -(side i * p.ambient 3) / Real.sqrt (p.ambient 2 ^ 2 + p.ambient 3 ^ 2)⟩, by
    have h := sq_two_add_sq_three_pos p
    simp only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk,
      mem_sphere_zero_iff_norm]
    rw [Complex.norm_eq_sqrt_sq_add_sq, div_pow, div_pow, ← add_div, neg_sq, mul_pow,
      sq (side i), side_mul_side, one_mul, Real.sq_sqrt h.le, div_self h.ne', Real.sqrt_one]⟩

theorem continuous_direction (i : Fin 2) : Continuous (direction i) := by
  refine Continuous.subtype_mk ?_ _
  have h : ∀ j : Fin 4, Continuous fun p : SolidTorus => p.ambient j := fun j =>
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.comp continuous_ambient
  have hd : ∀ p : SolidTorus, Real.sqrt (p.ambient 2 ^ 2 + p.ambient 3 ^ 2) ≠ 0 := fun p =>
    (Real.sqrt_pos.2 (sq_two_add_sq_three_pos p)).ne'
  have hs : Continuous fun p : SolidTorus => Real.sqrt (p.ambient 2 ^ 2 + p.ambient 3 ^ 2) :=
    ((h 2).pow 2 |>.add ((h 3).pow 2)).sqrt
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (((h 2).div hs hd).prodMk ((continuous_const.mul (h 3)).neg.div hs hd))

theorem direction_collar (i : Fin 2) (p : Circle × ℝ) : direction i (collar i p) = p.1 := by
  have h : Real.sqrt ((collar i p).ambient 2 ^ 2 + (collar i p).ambient 3 ^ 2) =
      (Real.sqrt 2)⁻¹ := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹)]
    rw [ambient_collar, sq_add_sq_collarPoint, inv_sqrt_two_sq]
  refine Circle.ext (Complex.ext ?_ ?_)
  · show (collar i p).ambient 2 / _ = _
    rw [h]
    simp [collarPoint]
    field_simp
  · show -(side i * (collar i p).ambient 3) / _ = _
    rw [h]
    simp [collarPoint]
    linear_combination ((Real.sqrt 2)⁻¹ * Real.sqrt 2 * (p.1 : ℂ).im) * side_mul_side i +
      (p.1 : ℂ).im * inv_mul_cancel₀ (show Real.sqrt 2 ≠ 0 by positivity)

theorem ratio_collar (i : Fin 2) (p : Circle × ℝ) :
    side i * (collar i p).ambient 1 / (collar i p).ambient 0 = p.2 := by
  have h := (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 1 + p.2 ^ 2)).ne'
  simp [collarPoint]
  have := side_ne_zero i
  field_simp

theorem isEmbedding_collar (i : Fin 2) : Topology.IsEmbedding (collar i) := by
  let W : Set SolidTorus := {x | 0 < side i * x.ambient 0}
  let g : W → Circle × ℝ := fun x =>
    (direction i x.1, side i * x.1.ambient 1 / x.1.ambient 0)
  have hg : Continuous g := by
    refine ((continuous_direction i).comp continuous_subtype_val).prodMk ?_
    have h : ∀ j : Fin 4, Continuous fun x : W => x.1.ambient j := fun j =>
      (EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.comp
        (continuous_ambient.comp continuous_subtype_val)
    exact (continuous_const.mul (h 1)).div (h 0) fun x hx => by
      have h' : 0 < side i * x.1.ambient 0 := x.2
      rw [hx, mul_zero] at h'
      exact lt_irrefl _ h'
  let f : Circle × ℝ → W := fun p => ⟨collar i p, side_mul_collarPoint_zero_pos i p⟩
  have hf : Function.LeftInverse g f := fun p =>
    Prod.ext (direction_collar i p) (ratio_collar i p)
  exact Topology.IsEmbedding.subtypeVal.comp
    (hf.isEmbedding hg ((contMDiff_collar i).continuous.subtype_mk _))

theorem exists_collar_eq {p : SolidTorus} (hp : p ∈ (𝓡∂ 3).boundary SolidTorus) {i : Fin 2}
    (hi : 0 < side i * p.ambient 0) :
    collar i (direction i p, side i * p.ambient 1 / p.ambient 0) = p := by
  have hr : p.ambient 0 ^ 2 + p.ambient 1 ^ 2 = 1 / 2 := (mem_boundary_iff p).1 hp
  have hr' : p.ambient 2 ^ 2 + p.ambient 3 ^ 2 = 1 / 2 := by linarith [sum_sq_ambient p]
  have hx : p.ambient 0 ≠ 0 := fun h => by simp [h] at hi
  have hσ := side_mul_side i
  have hs : Real.sqrt (1 + (side i * p.ambient 1 / p.ambient 0) ^ 2) =
      (Real.sqrt 2)⁻¹ / (side i * p.ambient 0) := by
    rw [← Real.sqrt_sq (div_nonneg (by positivity : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹) hi.le)]
    congr 1
    rw [div_pow, div_pow, mul_pow, mul_pow, sq (side i), hσ, one_mul, one_mul, inv_sqrt_two_sq]
    field_simp
    linarith
  have hq : Real.sqrt (p.ambient 2 ^ 2 + p.ambient 3 ^ 2) = (Real.sqrt 2)⁻¹ := by
    rw [hr', one_div, Real.sqrt_inv]
  have h2 : (Real.sqrt 2)⁻¹ ≠ 0 := by positivity
  refine ambient_injective ?_
  rw [ambient_collar]
  ext j
  fin_cases j <;> simp [collarPoint, direction, hs, hq] <;> field_simp <;>
    first
      | linear_combination p.ambient 0 * hσ
      | linear_combination p.ambient 1 * hσ
      | linear_combination p.ambient 3 * hσ
      | linear_combination -(p.ambient 3) * hσ
      | linear_combination hσ

theorem hasDerivAt_space {f : ℝ → Space} {w : Space} {s₀ : ℝ}
    (h : ∀ j, HasDerivAt (fun s => f s j) (w j) s₀) : HasDerivAt f w s₀ := by
  have h1 : HasDerivAt (fun s j => f s j) (fun j => w j) s₀ := hasDerivAt_pi.2 h
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm.hasFDerivAt.comp_hasDerivAt s₀ h1

/-- The determinant of the position and three vectors, by rows. -/
theorem det_cons (a : Space) (v : Fin 3 → Space) :
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (Fin.cons a v) =
      (Matrix.of fun j k : Fin 4 => (![a, v 0, v 1, v 2] j) k).det := by
  rw [Basis.det_apply, ← Matrix.det_transpose]
  congr 1
  ext j k
  fin_cases j <;> rfl

/-- An outward vector, the velocity along the collar and the velocity across it make a positive
frame. -/
theorem positive_collar (i : Fin 2) (z : Circle) (t : ℝ)
    (ν : TangentSpace (𝓡∂ 3) (collar i (z, t)))
    (hν : IsOutwardPointing (𝓡∂ 3) (collar i (z, t)) ν) :
    IsPositiveFrame orientation (collar i (z, t))
      ![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => collar i (z * Circle.exp s, t)) 0 (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => collar i (z, s)) t (1 : ℝ)] := by
  refine isPositiveFrame_of_det_pos _ ?_
  set X := (z : ℂ).re with hX
  set Y := (z : ℂ).im with hY
  set σ := side i
  set c := (Real.sqrt 2)⁻¹ with hc
  set r := (Real.sqrt (1 + t ^ 2))⁻¹ with hr
  have hXY : X ^ 2 + Y ^ 2 = 1 := re_sq_add_im_sq z
  have hσ : σ * σ = 1 := side_mul_side i
  have hr2 : r ^ 2 * (1 + t ^ 2) = 1 := inv_sqrt_one_add_sq t
  have hA : mvfderiv (𝓡∂ 3) ambient (collar i (z, t))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => collar i (z * Circle.exp s, t)) 0 (1 : ℝ)) =
      !₂[0, 0, -(c * Y), -(c * (σ * X))] := by
    refine mvfderiv_ambient_velocity (by simp) ?_ ?_
    · exact (((contMDiff_collar i).comp ((contMDiff_const.mul contMDiff_circleExp).prodMk
        contMDiff_const)) 0).mdifferentiableAt (by simp)
    · refine hasDerivAt_space fun j => ?_
      fin_cases j
      · simpa [collarPoint] using hasDerivAt_const (0 : ℝ) (c * (σ * r))
      · simpa [collarPoint] using hasDerivAt_const (0 : ℝ) (c * (t * r))
      · have := (((Real.hasDerivAt_cos 0).const_mul X).sub
          ((Real.hasDerivAt_sin 0).const_mul Y)).const_mul c
        simpa [collarPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im, Complex.mul_re, hX, hY, c] using this
      · have := ((((Real.hasDerivAt_sin 0).const_mul X).add
          ((Real.hasDerivAt_cos 0).const_mul Y)).const_mul σ).neg.const_mul c
        simpa [collarPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im, Complex.mul_im, hX, hY, c, σ] using this
  have hB : mvfderiv (𝓡∂ 3) ambient (collar i (z, t))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => collar i (z, s)) t (1 : ℝ)) =
      !₂[-(c * (σ * (t * r ^ 3))), c * r ^ 3, 0, 0] := by
    refine mvfderiv_ambient_velocity (c := fun s : ℝ => collar i (z, s)) (s₀ := t) rfl ?_ ?_
    · exact (((contMDiff_collar i).comp (contMDiff_const.prodMk contMDiff_id)) t).mdifferentiableAt
        (by simp)
    · refine hasDerivAt_space fun j => ?_
      have h := hasDerivAt_inv_sqrt_one_add_sq t
      fin_cases j
      · refine ((h.const_mul σ).const_mul c).congr_deriv ?_ |>.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s => ?_)
        · simp [← hr]
        · simp [collarPoint, c, σ]
      · refine (((hasDerivAt_id t).mul h).const_mul c).congr_deriv ?_ |>.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s => ?_)
        · show c * (1 * (Real.sqrt (1 + t ^ 2))⁻¹ + t * -(t * (Real.sqrt (1 + t ^ 2))⁻¹ ^ 3)) =
            c * r ^ 3
          rw [← hr]
          linear_combination (-(c * r)) * hr2
        · simp [collarPoint, c]
      · simpa [collarPoint] using hasDerivAt_const t (c * X)
      · simpa [collarPoint] using hasDerivAt_const t (-(c * (σ * Y)))
  set u := mvfderiv (𝓡∂ 3) ambient (collar i (z, t)) ν
  have hout := ambient_deriv_of_outward hν
  have htan := inner_ambient_deriv _ ν
  have e : (fun j => mvfderiv (𝓡∂ 3) ambient (collar i (z, t))
      (![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => collar i (z * Circle.exp s, t)) 0 (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => collar i (z, s)) t (1 : ℝ)] j)) =
      ![u, !₂[0, 0, -(c * Y), -(c * (σ * X))],
        !₂[-(c * (σ * (t * r ^ 3))), c * r ^ 3, 0, 0]] := by
    funext j
    fin_cases j
    exacts [rfl, hA, hB]
  rw [e, det_cons, Knot.Tube.det_rows]
  simp [collarPoint] at hout htan ⊢
  have hpos : 0 < r ^ 2 * c ^ 2 := by positivity
  have h3 := mul_pos hpos (add_pos hout hout)
  refine h3.trans_eq ?_
  linear_combination (r ^ 2 * c ^ 2) * htan -
    (c ^ 3 * r ^ 3 * t * u 1 - c ^ 3 * r ^ 2 * X * u 2) * hσ +
    (c ^ 3 * σ * r ^ 2 * (σ * X * u 2 - Y * u 3)) * hr2 -
    (c ^ 3 * σ * r ^ 3 * (u 0 + σ * t * u 1)) * hXY

/-- The point of the core of the great circle under the suture `i`. -/
def meridianAngle (i : Fin 2) : ℝ := if i = 0 then 0 else Real.pi

/-- The solid torus with two longitudes as sutures, which are meridians of the great circle
`x₂ = x₃ = 0` outside it (`image_suture`): the exterior of that knot with meridional sutures. -/
def sutures : SuturedManifold orientation where
  numAnnuli := 2
  collar i := ⟨collar i, contMDiff_collar i⟩
  collar_isEmbedding := isEmbedding_collar
  collar_subset := fun i => range_subset_iff.2 (collar_mem_boundary i)
  collar_disjoint := by
    intro i j hij
    refine disjoint_left.2 ?_
    rintro x ⟨p, rfl⟩ ⟨q, hq⟩
    have hp := side_mul_collarPoint_zero_pos i p
    have hq' := side_mul_collarPoint_zero_pos j q
    have h0 : collarPoint j q 0 = collarPoint i p 0 :=
      congrArg (fun x : SolidTorus => x.ambient 0) hq
    rw [h0] at hq'
    fin_cases i <;> fin_cases j <;> first | exact hij rfl | (simp [side] at hp hq'; linarith)
  tori := ∅
  rPlus := {p | radial p.ambient = 1 / 2 ∧ 1 / 2 ≤ p.ambient 1}
  rMinus := {p | radial p.ambient = 1 / 2 ∧ p.ambient 1 ≤ -(1 / 2)}
  isClosed_tori := isClosed_empty
  isClosed_rPlus :=
    (isClosed_eq (contDiff_radial.continuous.comp continuous_ambient) continuous_const).inter
      (isClosed_le continuous_const
        ((EuclideanSpace.proj (1 : Fin 4) : Space →L[ℝ] ℝ).continuous.comp continuous_ambient))
  isClosed_rMinus :=
    (isClosed_eq (contDiff_radial.continuous.comp continuous_ambient) continuous_const).inter
      (isClosed_le ((EuclideanSpace.proj (1 : Fin 4) : Space →L[ℝ] ℝ).continuous.comp
        continuous_ambient) continuous_const)
  disjoint_rPlus_rMinus := by
    rw [disjoint_left]
    rintro x ⟨-, h1⟩ ⟨-, h2⟩
    linarith
  disjoint_tori := empty_disjoint _
  disjoint_tori_collar _ := empty_disjoint _
  tori_torus _ h := h.elim
  boundary_eq := by
    ext x
    constructor
    · intro hx
      have hr := (mem_boundary_iff x).1 hx
      rcases le_or_gt (1 / 2) (x.ambient 1) with h | h
      · exact Or.inl (Or.inl (Or.inl ⟨hr, h⟩))
      rcases le_or_gt (x.ambient 1) (-(1 / 2)) with h' | h'
      · exact Or.inl (Or.inl (Or.inr ⟨hr, h'⟩))
      have h0 : x.ambient 1 ^ 2 < x.ambient 0 ^ 2 := by
        unfold radial at hr
        nlinarith
      have h00 : x.ambient 0 ≠ 0 := fun e => by
        rw [e] at h0
        nlinarith [sq_nonneg (x.ambient 1)]
      obtain ⟨i, hi⟩ : ∃ i, 0 < side i * x.ambient 0 := by
        rcases h00.lt_or_gt with e | e
        exacts [⟨1, by simp [side, e]⟩, ⟨0, by simp [side, e]⟩]
      refine Or.inr (mem_iUnion.2 ⟨i, _, ?_, exists_collar_eq hx hi⟩)
      show side i * x.ambient 1 / x.ambient 0 ∈ Ioo (-1 : ℝ) 1
      rw [mem_Ioo, ← abs_lt, ← sq_lt_one_iff_abs_lt_one, div_pow, mul_pow, sq (side i),
        side_mul_side, one_mul, div_lt_one (by positivity)]
      exact h0
    · rintro (((h | h) | h) | h)
      exacts [(mem_boundary_iff x).2 h.1, (mem_boundary_iff x).2 h.1, h.elim, by
        obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 h
        exact collar_mem_boundary i p]
  mem_rPlus_iff i p := by
    show radial (collarPoint i p) = 1 / 2 ∧ 1 / 2 ≤ collarPoint i p 1 ↔ _
    have e : (1 / 2 : ℝ) = (Real.sqrt 2)⁻¹ * (1 / Real.sqrt (1 + 1 ^ 2)) := by
      rw [inv_sqrt_two_eq, ← sq, inv_sqrt_two_sq]
    rw [and_iff_right (radial_collarPoint i p), collarPoint_one, e,
      mul_le_mul_iff_right₀ (by positivity)]
    exact strictMono_div_sqrt_one_add_sq.le_iff_le (a := (1 : ℝ)) (b := p.2)
  mem_rMinus_iff i p := by
    show radial (collarPoint i p) = 1 / 2 ∧ collarPoint i p 1 ≤ -(1 / 2) ↔ _
    have e : -(1 / 2 : ℝ) = (Real.sqrt 2)⁻¹ * (-1 / Real.sqrt (1 + (-1) ^ 2)) := by
      rw [neg_sq, neg_div, mul_neg, inv_sqrt_two_eq, ← sq, inv_sqrt_two_sq]
    rw [and_iff_right (radial_collarPoint i p), collarPoint_one, e,
      mul_le_mul_iff_right₀ (by positivity)]
    exact strictMono_div_sqrt_one_add_sq.le_iff_le (a := p.2) (b := (-1 : ℝ))
  positive := positive_collar

theorem numAnnuli_sutures : sutures.numAnnuli = 2 := rfl

theorem tori_sutures : sutures.tori = ∅ := rfl

/-- The solid torus is the exterior of the standard tube of the great circle. -/
theorem range_val_eq_exterior : range val = (Knot.SphereTube.tube 0).exterior := by
  rw [range_val, Knot.Tube.exterior, Surgery.Unknot.openTube_tube_zero]
  ext x
  show 0 ≤ 1 / 2 - radial x ↔ ¬ ((x : Space) 2 ^ 2 + (x : Space) 3 ^ 2 < 1 / 2)
  have hn : ‖(x : Space)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 x.2, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at hn
  simp only [Real.norm_eq_abs, sq_abs] at hn
  unfold radial
  constructor <;> intro h <;> linarith

/-- The suture `i` is the meridian of the standard tube over the point `0` or `π` of the core. -/
theorem image_suture (i : Fin 2) :
    val '' range (sutures.suture i) = Knot.SphereTube.tube 0 0 ''
      ({meridianAngle i} ×ˢ Metric.sphere (0 : ℂ) 1) := by
  have hval : ∀ (z w : ℂ), ‖w‖ = 1 → z = ⟨w.re, -(side i * w.im)⟩ →
      ∀ j, (Knot.SphereTube.tube 0 0 (meridianAngle i, z) : Space) j =
        ((Real.sqrt 2)⁻¹ • !₂[side i, 0, w.re, -(side i * w.im)] : Space) j := by
    rintro _ w hw rfl j
    have hn : ‖(⟨w.re, -(side i * w.im)⟩ : ℂ)‖ = 1 := by
      rw [← hw, Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq, neg_sq, mul_pow,
        sq (side i), side_mul_side, one_mul]
    show Knot.SphereTube.tubeFun 0 _ j = _
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> fin_cases j <;>
      simp [Knot.SphereTube.tubeFun_apply_zero, Knot.SphereTube.tubeFun_apply_one,
        Knot.SphereTube.tubeFun_apply_two, Knot.SphereTube.tubeFun_apply_three,
        Knot.SphereTube.rho, Knot.SphereTube.twist, meridianAngle, side] at hn ⊢ <;>
      simp [hn, one_add_one_eq_two]
  apply subset_antisymm
  · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    refine ⟨(meridianAngle i, ⟨(z : ℂ).re, -(side i * (z : ℂ).im)⟩),
      ⟨mem_singleton _, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, Complex.norm_eq_sqrt_sq_add_sq, neg_sq, mul_pow,
        sq (side i), side_mul_side, one_mul, re_sq_add_im_sq, Real.sqrt_one]
    · refine Subtype.ext (PiLp.ext fun j => ?_)
      rw [hval _ _ (Circle.norm_coe z) rfl]
      show _ = collarPoint i (z, 0) j
      simp [collarPoint]
  · rintro _ ⟨⟨t, w⟩, ⟨rfl, hw⟩, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hw
    have hw' : ‖(⟨w.re, -(side i * w.im)⟩ : ℂ)‖ = 1 := by
      rw [← hw, Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq, neg_sq, mul_pow,
        sq (side i), side_mul_side, one_mul]
    let z : Circle := ⟨⟨w.re, -(side i * w.im)⟩, mem_sphere_zero_iff_norm.2 hw'⟩
    refine ⟨sutures.suture i z, ⟨z, rfl⟩, Subtype.ext (PiLp.ext fun j => ?_)⟩
    have e : w = (⟨(z : ℂ).re, -(side i * (z : ℂ).im)⟩ : ℂ) :=
      Complex.ext rfl (by show w.im = -(side i * -(side i * w.im))
                          linear_combination (-w.im) * side_mul_side i)
    rw [hval _ _ (Circle.norm_coe z) e]
    show collarPoint i (z, 0) j = _
    simp [collarPoint]

end Sutured.SolidTorus
