/-
The levels of the Clifford torus in space, seen from a point on its core circle.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Order.Basic

/-!
# The band around a torus that separates the origin from infinity

Stereographic projection takes the tori `|z₁|² - |z₂|² = κ` of the 3-sphere to tori of revolution.
Moved so that the origin is on the core circle they give a function on space, `-1` at the origin
and tending to `1` at infinity, whose sign the inversion in the unit sphere changes, up to a linear
map.

## Main definitions

* `CliffordBand.level`: the function.
* `CliffordBand.flip`: the linear map.
* `CliffordBand.band`: the product structure off the two circles.

## Main results

* `CliffordBand.level_inversion`: the symmetry.
* `CliffordBand.image_band`: the middle band.
* `CliffordBand.level_lt_half_iff`: the inner solid torus is one of revolution.
-/

open Set

noncomputable section

namespace CliffordBand

/-- The common denominator of the coordinates on the 3-sphere. -/
def den (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (u 0 + 1) ^ 2 + u 1 ^ 2 + u 2 ^ 2 + 1

/-- The difference of the squares of the two complex coordinates on the 3-sphere, as a function on
space: `-1` at the origin and on its circle, and `1` on the axis of that circle. -/
def level (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ((den u - 2) ^ 2 + 4 * u 2 ^ 2 - 4 * ((u 0 + 1) ^ 2 + u 1 ^ 2)) / den u ^ 2

theorem den_pos (u : EuclideanSpace ℝ (Fin 3)) : 0 < den u := by
  rw [den]; positivity

theorem continuous_level : Continuous level := by
  unfold level den
  exact Continuous.div (by fun_prop) (by fun_prop) fun u => by positivity

/-- The origin is on the inner circle. -/
theorem level_zero : level 0 = -1 := by
  simp [level, den]; norm_num

/-- The linear map that, after the inversion, exchanges the two circles. -/
def flip : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun v := WithLp.toLp 2 ![2 * v 0, 2 * v 2, 2 * v 1]
  invFun v := WithLp.toLp 2 ![v 0 / 2, v 2 / 2, v 1 / 2]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem flip_zero : flip 0 = 0 := by
  ext i; fin_cases i <;> simp [flip]

/-- The inversion in the unit sphere changes the sign, up to the linear map. -/
theorem level_inversion {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    level (EuclideanGeometry.inversion 0 1 v) = -level (flip v) := by
  have hn : 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    have := pow_pos (norm_pos_iff.2 hv) 2
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at this
  have hi : ∀ i, EuclideanGeometry.inversion 0 1 v i = v i / (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
    intro i
    simp only [EuclideanGeometry.inversion_def, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero,
      dist_zero_right, PiLp.smul_apply, smul_eq_mul, one_div, inv_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, inv_mul_eq_div]
  have hd : den (EuclideanGeometry.inversion 0 1 v) =
      (1 + 2 * v 0 + 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) / (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
    simp only [den, hi]
    field_simp
    ring
  have hd' : den (flip v) = 2 * (1 + 2 * v 0 + 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) := by
    simp [den, flip]; ring
  have hpos : (1 + 2 * v 0 + 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) ≠ 0 := by
    have := den_pos (flip v)
    rw [hd'] at this
    linarith
  rw [level, level, hd, hd', hi 0, hi 1, hi 2, show flip v 0 = 2 * v 0 from rfl,
    show flip v 1 = 2 * v 2 from rfl, show flip v 2 = 2 * v 1 from rfl]
  field_simp
  ring

/-- The open set between the two circles. -/
def between : Set (EuclideanSpace ℝ (Fin 3)) :=
  level ⁻¹' Ioo (-1) 1

theorem isOpen_between : IsOpen between :=
  isOpen_Ioo.preimage continuous_level

theorem one_add_level (u : EuclideanSpace ℝ (Fin 3)) :
    1 + level u = 2 * ((den u - 2) ^ 2 + 4 * u 2 ^ 2) / den u ^ 2 := by
  have := den_pos u
  rw [level]
  field_simp
  simp only [den]; ring

theorem one_sub_level (u : EuclideanSpace ℝ (Fin 3)) :
    1 - level u = 8 * ((u 0 + 1) ^ 2 + u 1 ^ 2) / den u ^ 2 := by
  have := den_pos u
  rw [level]
  field_simp
  simp only [den]; ring

/-- The first complex coordinate, divided by its length. -/
def first (u : between) : Circle :=
  ⟨⟨(den u.1 - 2) / (den u.1 * √((1 + level u.1) / 2)),
    2 * u.1 2 / (den u.1 * √((1 + level u.1) / 2))⟩, by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk,
      mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      Complex.sq_norm, Complex.normSq_mk]
    have h : 0 < (1 + level u.1) / 2 := by linarith [u.2.1]
    have := den_pos u.1
    field_simp
    rw [Real.sq_sqrt h.le, one_add_level]
    field_simp
    ring⟩

/-- The second complex coordinate, divided by its length. -/
def second (u : between) : Circle :=
  ⟨⟨2 * (u.1 0 + 1) / (den u.1 * √((1 - level u.1) / 2)),
    2 * u.1 1 / (den u.1 * √((1 - level u.1) / 2))⟩, by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk,
      mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      Complex.sq_norm, Complex.normSq_mk]
    have h : 0 < (1 - level u.1) / 2 := by linarith [u.2.2]
    have := den_pos u.1
    field_simp
    rw [Real.sq_sqrt h.le, one_sub_level]
    field_simp
    ring⟩

/-- The point with the given angles and level. -/
def point (p : (Circle × Circle) × Ioo (-1 : ℝ) 1) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![√((1 - p.2.1) / 2) * (p.1.2 : ℂ).re / (1 - √((1 + p.2.1) / 2) * (p.1.1 : ℂ).re) - 1,
      √((1 - p.2.1) / 2) * (p.1.2 : ℂ).im / (1 - √((1 + p.2.1) / 2) * (p.1.1 : ℂ).re),
      √((1 + p.2.1) / 2) * (p.1.1 : ℂ).im / (1 - √((1 + p.2.1) / 2) * (p.1.1 : ℂ).re)]

theorem sqrt_mul_re_lt_one (a : Circle) {κ : ℝ} (hκ : κ ∈ Ioo (-1 : ℝ) 1) :
    √((1 + κ) / 2) * (a : ℂ).re < 1 := by
  have h1 : √((1 + κ) / 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]; linarith [hκ.2]
  have h2 : (a : ℂ).re ≤ 1 := (Complex.re_le_norm _).trans (Circle.norm_coe a).le
  nlinarith [Real.sqrt_nonneg ((1 + κ) / 2)]

theorem continuous_point : Continuous point := by
  have h : ∀ p : (Circle × Circle) × Ioo (-1 : ℝ) 1,
      1 - √((1 + p.2.1) / 2) * (p.1.1 : ℂ).re ≠ 0 := fun p =>
    (sub_pos.2 (sqrt_mul_re_lt_one p.1.1 p.2.2)).ne'
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk]
  · exact (Continuous.div (by fun_prop) (by fun_prop) h).sub continuous_const
  · exact Continuous.div (by fun_prop) (by fun_prop) h
  · exact Continuous.div (by fun_prop) (by fun_prop) h

theorem den_point (p : (Circle × Circle) × Ioo (-1 : ℝ) 1) :
    den (point p) = 2 / (1 - √((1 + p.2.1) / 2) * (p.1.1 : ℂ).re) := by
  have hD := sub_pos.2 (sqrt_mul_re_lt_one p.1.1 p.2.2)
  have hA := Real.sq_sqrt (show 0 ≤ (1 + p.2.1) / 2 by linarith [p.2.2.1])
  have hB := Real.sq_sqrt (show 0 ≤ (1 - p.2.1) / 2 by linarith [p.2.2.2])
  have ha := Circle.normSq_coe p.1.1
  have hb := Circle.normSq_coe p.1.2
  rw [Complex.normSq_apply] at ha hb
  simp only [den, point, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  set D := 1 - √((1 + p.2.1) / 2) * (p.1.1 : ℂ).re with hDdef
  field_simp
  linear_combination ((1 + p.2.1) / 2) * ha + ((1 - p.2.1) / 2) * hb
    + (p.1.1 : ℂ).im ^ 2 * hA + ((p.1.2 : ℂ).re ^ 2 + (p.1.2 : ℂ).im ^ 2) * hB
    + (p.1.1 : ℂ).re ^ 2 * hA + (D + 1 - √((1 + p.2.1) / 2) * (p.1.1 : ℂ).re) * hDdef

/-- The level of the point is the given one. -/
theorem level_point (p : (Circle × Circle) × Ioo (-1 : ℝ) 1) : level (point p) = p.2.1 := by
  have hD := sub_pos.2 (sqrt_mul_re_lt_one p.1.1 p.2.2)
  have hB := Real.sq_sqrt (show 0 ≤ (1 - p.2.1) / 2 by linarith [p.2.2.2])
  have hb := Circle.normSq_coe p.1.2
  rw [Complex.normSq_apply] at hb
  have h := one_sub_level (point p)
  rw [den_point] at h
  simp only [point, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have : 1 - level (point p) = 1 - p.2.1 := by
    rw [point]
    refine h.trans ?_
    field_simp
    linear_combination 8 * ((p.1.2 : ℂ).re ^ 2 + (p.1.2 : ℂ).im ^ 2) * hB
      + 4 * (1 - p.2.1) * hb
  linarith

theorem first_re (u : between) :
    (first u : ℂ).re = (den u.1 - 2) / (den u.1 * √((1 + level u.1) / 2)) :=
  rfl

theorem first_im (u : between) :
    (first u : ℂ).im = 2 * u.1 2 / (den u.1 * √((1 + level u.1) / 2)) :=
  rfl

theorem second_re (u : between) :
    (second u : ℂ).re = 2 * (u.1 0 + 1) / (den u.1 * √((1 - level u.1) / 2)) :=
  rfl

theorem second_im (u : between) :
    (second u : ℂ).im = 2 * u.1 1 / (den u.1 * √((1 - level u.1) / 2)) :=
  rfl

theorem point_zero (p : (Circle × Circle) × Ioo (-1 : ℝ) 1) : point p 0 =
    √((1 - p.2.1) / 2) * (p.1.2 : ℂ).re / (1 - √((1 + p.2.1) / 2) * (p.1.1 : ℂ).re) - 1 :=
  rfl

theorem point_one (p : (Circle × Circle) × Ioo (-1 : ℝ) 1) : point p 1 =
    √((1 - p.2.1) / 2) * (p.1.2 : ℂ).im / (1 - √((1 + p.2.1) / 2) * (p.1.1 : ℂ).re) :=
  rfl

theorem point_two (p : (Circle × Circle) × Ioo (-1 : ℝ) 1) : point p 2 =
    √((1 + p.2.1) / 2) * (p.1.1 : ℂ).im / (1 - √((1 + p.2.1) / 2) * (p.1.1 : ℂ).re) :=
  rfl

/-- The angles and the level are coordinates between the two circles. -/
def coordinates : (Circle × Circle) × Ioo (-1 : ℝ) 1 ≃ₜ between where
  toFun p := ⟨point p, by rw [between, mem_preimage, level_point]; exact p.2.2⟩
  invFun u := ((first u, second u), ⟨level u.1, u.2⟩)
  left_inv p := by
    have hD := sub_pos.2 (sqrt_mul_re_lt_one p.1.1 p.2.2)
    have hA' := Real.sqrt_pos.2 (show 0 < (1 + p.2.1) / 2 by linarith [p.2.2.1])
    have hB' := Real.sqrt_pos.2 (show 0 < (1 - p.2.1) / 2 by linarith [p.2.2.2])
    refine Prod.ext (Prod.ext (Circle.ext (Complex.ext ?_ ?_))
      (Circle.ext (Complex.ext ?_ ?_))) (Subtype.ext (level_point p))
    · rw [first_re]; simp only [level_point, den_point]; field_simp; ring
    · rw [first_im]; simp only [level_point, den_point, point_two]; field_simp
    · rw [second_re]; simp only [level_point, den_point, point_zero]; field_simp; ring
    · rw [second_im]; simp only [level_point, den_point, point_one]; field_simp
  right_inv u := by
    have hA' := Real.sqrt_pos.2 (show 0 < (1 + level u.1) / 2 by linarith [u.2.1])
    have hB' := Real.sqrt_pos.2 (show 0 < (1 - level u.1) / 2 by linarith [u.2.2])
    have := den_pos u.1
    have key : 1 - √((1 + level u.1) / 2) * (first u : ℂ).re = 2 / den u.1 := by
      rw [first_re]
      field_simp
      ring
    apply Subtype.ext
    ext i
    fin_cases i
    · refine (point_zero _).trans ?_
      dsimp only
      rw [key, second_re]; field_simp; simp
    · refine (point_one _).trans ?_
      dsimp only
      rw [key, second_im]; field_simp; rfl
    · refine (point_two _).trans ?_
      dsimp only
      rw [key, first_im]; field_simp; simp
  continuous_toFun := Continuous.subtype_mk continuous_point fun p => by
    rw [between, mem_preimage, level_point]; exact p.2.2
  continuous_invFun := by
    have hc : Continuous fun u : between => level u.1 :=
      continuous_level.comp continuous_subtype_val
    have hd : Continuous fun u : between => den u.1 := by unfold den; fun_prop
    have hA : ∀ u : between, den u.1 * √((1 + level u.1) / 2) ≠ 0 := fun u =>
      mul_ne_zero (den_pos u.1).ne' (Real.sqrt_pos.2 (by linarith [u.2.1])).ne'
    have hB : ∀ u : between, den u.1 * √((1 - level u.1) / 2) ≠ 0 := fun u =>
      mul_ne_zero (den_pos u.1).ne' (Real.sqrt_pos.2 (by linarith [u.2.2])).ne'
    refine (Continuous.prodMk ?_ ?_).prodMk (hc.subtype_mk _)
    · exact Continuous.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp
        (Continuous.prodMk (Continuous.div (by fun_prop) (by fun_prop) hA)
          (Continuous.div (by fun_prop) (by fun_prop) hA))) _
    · exact Continuous.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp
        (Continuous.prodMk (Continuous.div (by fun_prop) (by fun_prop) hB)
          (Continuous.div (by fun_prop) (by fun_prop) hB))) _

/-- The complement of the two circles is the product of a torus and a line. -/
def band : ((Circle × Circle) × ℝ) ≃ₜ between :=
  ((Homeomorph.refl (Circle × Circle)).prodCongr
    (orderIsoIooNegOneOne ℝ).toHomeomorph).trans coordinates

theorem level_band (p : (Circle × Circle) × ℝ) :
    level (band p).1 = (orderIsoIooNegOneOne ℝ p.2 : ℝ) := by
  simp [band, coordinates, level_point]

/-- The middle band consists of the levels of absolute value less than one half. -/
theorem image_band :
    (fun p => (band p).1) '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} = {u | |level u| < 1 / 2} := by
  have h1 : (orderIsoIooNegOneOne ℝ 1 : ℝ) = 1 / 2 := by
    simp only [orderIsoIooNegOneOne]
    show (1 : ℝ) / (1 + |(1 : ℝ)|) = 1 / 2; norm_num
  have h2 : (orderIsoIooNegOneOne ℝ (-1) : ℝ) = -(1 / 2) := by
    simp only [orderIsoIooNegOneOne]
    show (-1 : ℝ) / (1 + |(-1 : ℝ)|) = -(1 / 2); norm_num
  have key : ∀ t : ℝ, |(orderIsoIooNegOneOne ℝ t : ℝ)| < 1 / 2 ↔ t ∈ Ioo (-1 : ℝ) 1 := by
    intro t
    rw [abs_lt, ← h2, ← h1, Subtype.coe_lt_coe, Subtype.coe_lt_coe, OrderIso.lt_iff_lt,
      OrderIso.lt_iff_lt]
    exact Iff.rfl
  ext u
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_ofPred_eq, level_band]
    exact (key _).2 hp
  · intro hu
    have hb : u ∈ between := by
      rw [mem_ofPred_eq, abs_lt] at hu
      exact ⟨by linarith, by linarith⟩
    refine ⟨band.symm ⟨u, hb⟩, (key _).1 ?_, congrArg Subtype.val (band.apply_symm_apply _)⟩
    rw [← level_band, band.apply_symm_apply]
    exact hu

/-- The inner solid torus of level one half is a solid torus of revolution about the core circle. -/
theorem level_lt_half_iff (u : EuclideanSpace ℝ (Fin 3)) :
    level u < 1 / 2 ↔ (√((u 0 + 1) ^ 2 + u 1 ^ 2) - 2) ^ 2 + u 2 ^ 2 < 3 := by
  have hρ := Real.sq_sqrt (show 0 ≤ (u 0 + 1) ^ 2 + u 1 ^ 2 by positivity)
  have hρ0 := Real.sqrt_nonneg ((u 0 + 1) ^ 2 + u 1 ^ 2)
  have hd := den_pos u
  have h8 := one_sub_level u
  have hlt : level u < 1 / 2 ↔ den u ^ 2 < 16 * ((u 0 + 1) ^ 2 + u 1 ^ 2) := by
    rw [show level u < 1 / 2 ↔ 1 / 2 < 1 - level u by constructor <;> intro h <;> linarith, h8,
      lt_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  rw [hlt, ← hρ, show (16 : ℝ) * √((u 0 + 1) ^ 2 + u 1 ^ 2) ^ 2 =
      (4 * √((u 0 + 1) ^ 2 + u 1 ^ 2)) ^ 2 by ring, pow_lt_pow_iff_left₀ hd.le (by positivity)
      two_ne_zero, den]
  rw [Real.sqrt_sq hρ0]
  constructor <;> intro h <;> nlinarith

end CliffordBand

end
