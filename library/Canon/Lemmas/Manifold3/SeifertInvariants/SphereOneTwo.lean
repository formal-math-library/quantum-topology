/-
Seifert invariants of the fibration of type (1, 2) of the 3-sphere.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Sphere
import Canon.Lemmas.Manifold3.SeifertInvariants.SphereTube
import Canon.Surface.Basic

/-!
# The fibration of type (1, 2) of the 3-sphere

In the coordinates `u = x₀ + x₁ i`, `v = x₂ - x₃ i` of the unit sphere of `ℝ⁴` the fibres are the
orbits of `θ • (u, v) = (θ u, θ² v)`.  The circle `u = 0` is the one exceptional fibre, of
multiplicity 2, and the space of fibres is a 2-sphere.  For the standard orientation, which these
coordinates reverse, the normalised invariants are `(-1; o, 0; (2, 1))`, with rational Euler number
`1/2`.

## Main definitions

* `Manifold3.SphereOneTwo.fibration`: the fibration.
* `Manifold3.SphereOneTwo.singularMap`, `Manifold3.SphereOneTwo.regularMap`: parametrisations of
  fibred solid tori around the exceptional fibre and around any other fibre.
* `Manifold3.SphereOneTwo.slice`: a section outside two of them.
-/

open scoped Manifold Topology ContDiff ComplexConjugate
open Set Metric Module

noncomputable section

namespace Manifold3.SphereOneTwo

/-- The space `ℝ⁴`. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of `ℝ⁴`. -/
abbrev S3 : Set E4 := Metric.sphere 0 1

/-- The closed unit disc. -/
abbrev D2 : Set ℂ := Metric.closedBall 0 1

/-! ### Coordinates -/

/-- The first complex coordinate. -/
def u (x : S3) : ℂ := ⟨(x : E4) 0, (x : E4) 1⟩

/-- The conjugate of the second complex coordinate. -/
def v (x : S3) : ℂ := ⟨(x : E4) 2, -(x : E4) 3⟩

/-- The first coordinate is continuous. -/
theorem continuous_u : Continuous u := by
  have h : u = fun x : S3 => Complex.equivRealProdCLM.symm ((x : E4) 0, (x : E4) 1) := by
    funext x
    apply Complex.ext <;> simp [u, Complex.equivRealProdCLM_symm_apply_re,
      Complex.equivRealProdCLM_symm_apply_im]
  rw [h]; fun_prop

/-- The second coordinate is continuous. -/
theorem continuous_v : Continuous v := by
  have h : v = fun x : S3 => Complex.equivRealProdCLM.symm ((x : E4) 2, -(x : E4) 3) := by
    funext x
    apply Complex.ext <;> simp [v, Complex.equivRealProdCLM_symm_apply_re,
      Complex.equivRealProdCLM_symm_apply_im]
  rw [h]; fun_prop

/-- A point of the sphere is determined by its two coordinates. -/
theorem ext {x y : S3} (hu : u x = u y) (hv : v x = v y) : x = y := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · exact congrArg Complex.re hu
  · exact congrArg Complex.im hu
  · exact congrArg Complex.re hv
  · exact neg_injective (congrArg Complex.im hv)

/-- The squared moduli of the coordinates sum to `1`. -/
theorem norm_sq_add (x : S3) : ‖u x‖ ^ 2 + ‖v x‖ ^ 2 = 1 := by
  have h := norm_eq_of_mem_sphere x
  have h2 : ‖(x : E4)‖ ^ 2 = 1 := by rw [h]; norm_num
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four] at h2
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [u, v]
  linarith

/-- Where `u` vanishes `v` has modulus `1`. -/
theorem norm_v_ne_zero {x : S3} (h : u x = 0) : ‖v x‖ = 1 := by
  have := norm_sq_add x
  rw [h, norm_zero] at this
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by linarith)

/-- The point of the sphere on the ray through `(a, b)`. -/
def point (a b : ℂ) (h : 0 < Complex.normSq a + Complex.normSq b) : S3 :=
  ⟨(√(Complex.normSq a + Complex.normSq b))⁻¹ • !₂[a.re, a.im, b.re, -b.im], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt h.le, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [inv_mul_eq_iff_eq_mul₀ h.ne', Complex.normSq_apply, Complex.normSq_apply]
    ring⟩

/-- The factor `1 / ‖(a, b)‖`. -/
def factor (a b : ℂ) : ℝ := (√(Complex.normSq a + Complex.normSq b))⁻¹

/-- The normalising factor of a nonzero pair is positive. -/
theorem factor_pos {a b : ℂ} (h : 0 < Complex.normSq a + Complex.normSq b) : 0 < factor a b :=
  inv_pos.2 (Real.sqrt_pos.2 h)

/-- The normalising factor of a unit pair is `1`. -/
theorem factor_eq_one {a b : ℂ} (h : Complex.normSq a + Complex.normSq b = 1) : factor a b = 1 := by
  simp [factor, h]

/-- The first coordinate of the normalised pair. -/
@[simp]
theorem u_point (a b : ℂ) (h) : u (point a b h) = (factor a b : ℂ) * a := by
  apply Complex.ext <;> simp [u, point, factor]

/-- The second coordinate of the normalised pair. -/
@[simp]
theorem v_point (a b : ℂ) (h) : v (point a b h) = (factor a b : ℂ) * b := by
  apply Complex.ext <;> simp [v, point, factor]

/-- A point whose coordinates are a positive multiple of a pair is its normalisation. -/
theorem point_eq {a b : ℂ} (h) {c : ℝ} (hc : 0 < c) {x : S3} (hu : u x = (c : ℂ) * a)
    (hv : v x = (c : ℂ) * b) : x = point a b h := by
  have h1 := norm_sq_add x
  rw [hu, hv, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, mul_pow, mul_pow,
    Complex.sq_norm, Complex.sq_norm, ← mul_add] at h1
  have h2 : factor a b = c := by
    rw [factor, inv_eq_iff_eq_inv, Real.sqrt_eq_iff_eq_sq h.le (inv_nonneg.2 hc.le), inv_pow]
    exact eq_inv_of_mul_eq_one_right h1
  exact ext (by rw [u_point, h2, hu]) (by rw [v_point, h2, hv])

/-! ### The fibration -/

/-- The Seifert fibration of type `(1, 2)` of the 3-sphere. -/
def fibration : SeifertFibration S3 :=
  (exists_seifertFibration_sphere (a := 1) (b := -2) isCoprime_one_left one_ne_zero
    (by norm_num)).choose

/-- Two points share a fibre iff some `θ` of the circle carries `(u, v)` to `(θ u, θ² v)`. -/
theorem fibres_iff {x y : S3} :
    fibration.fibres x y ↔ ∃ θ : Circle, u y = θ * u x ∧ v y = (θ : ℂ) ^ 2 * v x := by
  have h := (exists_seifertFibration_sphere (a := 1) (b := -2) isCoprime_one_left one_ne_zero
    (by norm_num)).choose_spec x y
  refine Iff.trans h (exists_congr fun θ => and_congr (by simp [u]) ?_)
  have hv : ∀ x : S3, (⟨(x : E4) 2, (x : E4) 3⟩ : ℂ) = conj (v x) := fun x =>
    Complex.ext rfl (neg_neg _).symm
  rw [hv, hv, zpow_neg, Circle.coe_inv_eq_conj, ← map_mul, (RingHom.injective _).eq_iff]
  simp [zpow_ofNat]

/-! ### The exceptional fibre and its tube -/

/-- The pairs normalised by `singularMap` are nonzero. -/
theorem singular_pos (x : D2 × Circle) :
    0 < Complex.normSq (conj (x.1 : ℂ) / 2) + Complex.normSq (x.2 : ℂ) := by
  rw [Circle.normSq_coe]; positivity [Complex.normSq_nonneg (conj (x.1 : ℂ) / 2)]

/-- The parametrisation of the tube `2 |u| ≤ |v|` around the fibre `u = 0`. -/
def singularMap (x : D2 × Circle) : S3 := point (conj (x.1 : ℂ) / 2) (x.2 : ℂ) (singular_pos x)

/-- Normalising continuous families of nonzero pairs gives a continuous map. -/
theorem continuous_point {X : Type*} [TopologicalSpace X] {a b : X → ℂ} (ha : Continuous a)
    (hb : Continuous b) (h : ∀ x, 0 < Complex.normSq (a x) + Complex.normSq (b x)) :
    Continuous fun x => point (a x) (b x) (h x) := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous fun x => (√(Complex.normSq (a x) + Complex.normSq (b x)))⁻¹ :=
    (Real.continuous_sqrt.comp ((Complex.continuous_normSq.comp ha).add
      (Complex.continuous_normSq.comp hb))).inv₀ fun x => (Real.sqrt_pos.2 (h x)).ne'
  exact h1.smul ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop))

/-- The factor of `singularMap` depends only on the modulus of the disc coordinate. -/
theorem factor_singular_eq {z z' : ℂ} {w w' : Circle} (h : ‖z'‖ = ‖z‖) :
    factor (z' / 2) w' = factor (z / 2) w := by
  simp only [factor, Circle.normSq_coe, map_div₀, Complex.normSq_eq_norm_sq z',
    Complex.normSq_eq_norm_sq z, h]

/-- The parametrisation of the singular tube is injective. -/
theorem singularMap_injective : Function.Injective singularMap := by
  intro x y h
  have hu := congrArg u h
  have hv := congrArg v h
  simp only [singularMap, u_point, v_point] at hu hv
  have hc : factor (conj (x.1 : ℂ) / 2) x.2 = factor (conj (y.1 : ℂ) / 2) y.2 := by
    have := congrArg norm hv
    rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (factor_pos (singular_pos x)).le,
      Real.norm_of_nonneg (factor_pos (singular_pos y)).le] at this
    exact this
  rw [hc] at hu hv
  have hne : ((factor (conj (y.1 : ℂ) / 2) y.2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (factor_pos (singular_pos y)).ne'
  refine Prod.ext (Subtype.ext (RingHom.injective (starRingEnd ℂ) ?_))
    (Circle.ext (mul_left_cancel₀ hne hv))
  have := mul_left_cancel₀ hne hu
  linear_combination 2 * this

/-- The fibres through the singular tube are the images of the fibres of type `(-1, 2)`. -/
theorem fibres_singularMap {x : D2 × Circle} {y : S3} :
    fibration.fibres (singularMap x) y ↔
      ∃ x' : D2 × Circle, (fibredSolidTorus (-1) 2).r x x' ∧ singularMap x' = y := by
  rw [fibres_iff]
  constructor
  · rintro ⟨θ, hu, hv⟩
    refine ⟨(⟨((θ⁻¹ : Circle) : ℂ) * x.1, by
        rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
        exact mem_closedBall_zero_iff.1 x.1.2⟩,
      θ ^ (2 : ℤ) * x.2), ⟨θ, by rw [zpow_neg_one], rfl⟩, ?_⟩
    have hc : factor (conj (((θ⁻¹ : Circle) : ℂ) * x.1) / 2) ((θ ^ (2 : ℤ) * x.2 : Circle) : ℂ) =
        factor (conj (x.1 : ℂ) / 2) x.2 :=
      factor_singular_eq (by rw [Complex.norm_conj, Complex.norm_conj, norm_mul, Circle.norm_coe,
        one_mul])
    refine ext ?_ ?_
    · rw [hu, singularMap, singularMap, u_point, u_point, hc, map_mul, Circle.coe_inv_eq_conj,
        Complex.conj_conj]
      ring
    · rw [hv]; simp only [singularMap, v_point, hc]; simp [zpow_ofNat]; ring
  · rintro ⟨x', ⟨θ, h1, h2⟩, rfl⟩
    have hc : factor (conj (x'.1 : ℂ) / 2) x'.2 = factor (conj (x.1 : ℂ) / 2) x.2 :=
      factor_singular_eq (by rw [Complex.norm_conj, Complex.norm_conj, h1, norm_mul,
        Circle.norm_coe, one_mul])
    refine ⟨θ, ?_, ?_⟩
    · simp only [singularMap, u_point]
      rw [hc, h1, zpow_neg_one, Circle.coe_inv_eq_conj, map_mul, Complex.conj_conj]
      ring
    · simp only [singularMap, v_point]; rw [hc, h2]; simp [zpow_ofNat]; ring

/-- The modulus of the first coordinate on the singular tube. -/
theorem norm_u_singularMap (x : D2 × Circle) :
    ‖u (singularMap x)‖ = factor (conj (x.1 : ℂ) / 2) x.2 * (‖(x.1 : ℂ)‖ / 2) := by
  rw [singularMap, u_point, norm_mul, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (factor_pos (singular_pos x)).le, Complex.norm_two, Complex.norm_conj]

/-- The modulus of the second coordinate on the singular tube. -/
theorem norm_v_singularMap (x : D2 × Circle) :
    ‖v (singularMap x)‖ = factor (conj (x.1 : ℂ) / 2) x.2 := by
  rw [singularMap, v_point, norm_mul, Circle.norm_coe, Complex.norm_real,
    Real.norm_of_nonneg (factor_pos (singular_pos x)).le, mul_one]

/-- The singular tube is `2 |u| ≤ |v|`. -/
theorem range_singularMap : range singularMap = {x : S3 | 2 * ‖u x‖ ≤ ‖v x‖} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    have := mem_closedBall_zero_iff.1 y.1.2
    have hc := (factor_pos (singular_pos y)).le
    rw [mem_ofPred_eq, norm_u_singularMap, norm_v_singularMap]
    nlinarith
  · intro (hx : 2 * ‖u x‖ ≤ ‖v x‖)
    have hv : 0 < ‖v x‖ := by
      by_contra hc
      have h0 : ‖v x‖ = 0 := le_antisymm (not_lt.1 hc) (norm_nonneg _)
      have := norm_sq_add x
      nlinarith [norm_nonneg (u x)]
    have hn : (‖v x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv.ne'
    refine ⟨(⟨conj (2 * u x / (‖v x‖ : ℂ)), ?_⟩, ⟨v x / (‖v x‖ : ℂ), ?_⟩), ?_⟩
    · rw [mem_closedBall_zero_iff, Complex.norm_conj, norm_div, norm_mul, Complex.norm_two,
        Complex.norm_real, norm_norm, div_le_one hv]
      exact hx
    · simp [Submonoid.unitSphere, hv.ne']
    · refine (point_eq _ hv ?_ ?_).symm
      · show u x = (‖v x‖ : ℂ) * (conj (conj (2 * u x / (‖v x‖ : ℂ))) / 2)
        rw [Complex.conj_conj]
        field_simp
      · show v x = (‖v x‖ : ℂ) * (v x / (‖v x‖ : ℂ))
        rw [mul_div_cancel₀ _ hn]

/-- The singular tube is a neighbourhood of its core. -/
theorem range_singularMap_mem_nhdsSet :
    range singularMap ∈ 𝓝ˢ (singularMap '' {x | (x.1 : ℂ) = 0}) := by
  rw [range_singularMap, mem_nhdsSet_iff_exists]
  refine ⟨{x | 2 * ‖u x‖ < ‖v x‖}, isOpen_lt (continuous_const.mul continuous_u.norm)
    continuous_v.norm, ?_, fun x hx => le_of_lt (show 2 * ‖u x‖ < ‖v x‖ from hx)⟩
  rintro _ ⟨x, (hx : (x.1 : ℂ) = 0), rfl⟩
  rw [mem_ofPred_eq, norm_u_singularMap, norm_v_singularMap]
  have hc := factor_pos (singular_pos x)
  rw [hx] at hc ⊢
  simpa using hc

/-- The parametrisation of the singular tube is a closed embedding. -/
theorem isClosedEmbedding_singularMap : Topology.IsClosedEmbedding singularMap :=
  (continuous_point (by fun_prop) (by fun_prop) singular_pos).isClosedEmbedding
    singularMap_injective

/-- The fibration pulls back to the model of type `(-1, 2)` on the singular tube. -/
theorem comap_singularMap : Setoid.comap singularMap fibration.fibres = fibredSolidTorus (-1) 2 :=
  Setoid.ext fun _ y => fibres_singularMap.trans
    ⟨fun ⟨_, h, he⟩ => singularMap_injective he ▸ h, fun h => ⟨y, h, rfl⟩⟩

/-- The singular tube is a union of fibres. -/
theorem mem_range_singularMap_of_rel (x y : S3) (h : fibration.fibres x y)
    (hx : x ∈ range singularMap) : y ∈ range singularMap := by
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨x', -, hx'⟩ := fibres_singularMap.1 h
  exact ⟨x', hx'⟩

/-! ### Tubes around the other fibres -/

/-- The pairs normalised by `regularMap` are nonzero. -/
theorem regular_pos (c : ℂ) (r : ℝ) (x : D2 × Circle) :
    0 < Complex.normSq (x.2 : ℂ) + Complex.normSq ((c + r * conj (x.1 : ℂ)) * (x.2 : ℂ) ^ 2) := by
  rw [Circle.normSq_coe]
  positivity [Complex.normSq_nonneg ((c + r * conj (x.1 : ℂ)) * (x.2 : ℂ) ^ 2)]

/-- The parametrisation of the tube `|ζ - c| ≤ r`, where `ζ = v |u| / u²` tells the fibres with
`u ≠ 0` apart. -/
def regularMap (c : ℂ) (r : ℝ) (x : D2 × Circle) : S3 :=
  point (x.2 : ℂ) ((c + r * conj (x.1 : ℂ)) * (x.2 : ℂ) ^ 2) (regular_pos c r x)

/-- The factor of `regularMap` does not depend on the circle coordinate. -/
theorem factor_regular_eq {ζ : ℂ} {w w' : Circle} :
    factor (w' : ℂ) (ζ * (w' : ℂ) ^ 2) = factor (w : ℂ) (ζ * (w : ℂ) ^ 2) := by
  simp [factor, map_mul, map_pow]

/-- The parametrisation of a regular tube is injective. -/
theorem regularMap_injective (c : ℂ) {r : ℝ} (hr : 0 < r) :
    Function.Injective (regularMap c r) := by
  intro x y h
  have hu := congrArg u h
  have hv := congrArg v h
  simp only [regularMap, u_point, v_point] at hu hv
  have hc : factor (x.2 : ℂ) ((c + r * conj (x.1 : ℂ)) * (x.2 : ℂ) ^ 2) =
      factor (y.2 : ℂ) ((c + r * conj (y.1 : ℂ)) * (y.2 : ℂ) ^ 2) := by
    have := congrArg norm hu
    rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (factor_pos (regular_pos c r x)).le,
      Real.norm_of_nonneg (factor_pos (regular_pos c r y)).le] at this
    exact this
  rw [hc] at hu hv
  have hne : ((factor (y.2 : ℂ) ((c + r * conj (y.1 : ℂ)) * (y.2 : ℂ) ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (factor_pos (regular_pos c r y)).ne'
  have hw : x.2 = y.2 := Circle.ext (mul_left_cancel₀ hne hu)
  rw [hw] at hv
  have hζ := mul_right_cancel₀ (pow_ne_zero 2 (Circle.coe_ne_zero y.2)) (mul_left_cancel₀ hne hv)
  exact Prod.ext (Subtype.ext (RingHom.injective (starRingEnd ℂ) (mul_left_cancel₀
    (Complex.ofReal_ne_zero.2 hr.ne') (add_left_cancel hζ)))) hw

/-- The fibres through a regular tube are the images of the fibres of type `(0, 1)`. -/
theorem fibres_regularMap (c : ℂ) (r : ℝ) {x : D2 × Circle} {y : S3} :
    fibration.fibres (regularMap c r x) y ↔
      ∃ x' : D2 × Circle, (fibredSolidTorus 0 1).r x x' ∧ regularMap c r x' = y := by
  rw [fibres_iff]
  constructor
  · rintro ⟨θ, hu, hv⟩
    refine ⟨(x.1, θ * x.2), ⟨θ, by simp, by simp⟩, ?_⟩
    have hc : factor ((θ * x.2 : Circle) : ℂ)
        ((c + r * conj (x.1 : ℂ)) * ((θ * x.2 : Circle) : ℂ) ^ 2) =
          factor (x.2 : ℂ) ((c + r * conj (x.1 : ℂ)) * (x.2 : ℂ) ^ 2) := factor_regular_eq
    refine ext ?_ ?_
    · rw [hu]; simp only [regularMap, u_point, hc]; simp; ring
    · rw [hv]; simp only [regularMap, v_point, hc]; simp; ring
  · rintro ⟨x', ⟨θ, h1, h2⟩, rfl⟩
    simp only [zpow_zero, Circle.coe_one, one_mul, zpow_one] at h1 h2
    refine ⟨θ, ?_, ?_⟩
    · simp only [regularMap, u_point, h1]
      rw [factor_regular_eq (w := x.2) (w' := x'.2), h2]
      simp; ring
    · simp only [regularMap, v_point, h1]
      rw [factor_regular_eq (w := x.2) (w' := x'.2), h2]
      simp; ring

/-- The invariant `ζ = v |u| / u²` of the fibres with `u ≠ 0`. -/
def slope (x : S3) : ℂ := v x * (‖u x‖ : ℂ) / u x ^ 2

/-- The modulus of the first coordinate on a regular tube. -/
theorem norm_u_regularMap (c : ℂ) (r : ℝ) (x : D2 × Circle) :
    ‖u (regularMap c r x)‖ = factor (x.2 : ℂ) ((c + r * conj (x.1 : ℂ)) * (x.2 : ℂ) ^ 2) := by
  rw [regularMap, u_point, norm_mul, Circle.norm_coe, Complex.norm_real,
    Real.norm_of_nonneg (factor_pos (regular_pos c r x)).le, mul_one]

/-- On the tube around invariant `c` of radius `r` the invariant is `c + r conj z`. -/
theorem slope_regularMap (c : ℂ) (r : ℝ) (x : D2 × Circle) :
    slope (regularMap c r x) = c + r * conj (x.1 : ℂ) := by
  have hc : ((factor (x.2 : ℂ) ((c + r * conj (x.1 : ℂ)) * (x.2 : ℂ) ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (factor_pos (regular_pos c r x)).ne'
  rw [slope, norm_u_regularMap]
  simp only [regularMap, u_point, v_point]
  rw [div_eq_iff (pow_ne_zero 2 (mul_ne_zero hc (Circle.coe_ne_zero x.2)))]
  ring

/-- The regular tube consists of the points with `u ≠ 0` and invariant within `r` of `c`. -/
theorem range_regularMap (c : ℂ) {r : ℝ} (hr : 0 < r) :
    range (regularMap c r) = {x : S3 | u x ≠ 0 ∧ ‖slope x - c‖ ≤ r} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← norm_ne_zero_iff, norm_u_regularMap]
      exact (factor_pos (regular_pos c r y)).ne'
    · rw [slope_regularMap, add_sub_cancel_left, norm_mul, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 y.1.2)
  · rintro ⟨hx, hs⟩
    have hu : 0 < ‖u x‖ := norm_pos_iff.2 hx
    have hn : (‖u x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu.ne'
    refine ⟨(⟨conj ((slope x - c) / r), ?_⟩, ⟨u x / (‖u x‖ : ℂ), ?_⟩), ?_⟩
    · rw [mem_closedBall_zero_iff, Complex.norm_conj, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hr.le, div_le_one hr]
      exact hs
    · simp [Submonoid.unitSphere, hu.ne']
    · refine (point_eq _ hu ?_ ?_).symm
      · show u x = (‖u x‖ : ℂ) * (u x / (‖u x‖ : ℂ))
        rw [mul_div_cancel₀ _ hn]
      · show v x = (‖u x‖ : ℂ) *
          ((c + r * conj (conj ((slope x - c) / r))) * (u x / (‖u x‖ : ℂ)) ^ 2)
        rw [Complex.conj_conj, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne'), add_sub_cancel,
          slope]
        field_simp

/-- A regular tube is a neighbourhood of its core. -/
theorem range_regularMap_mem_nhdsSet (c : ℂ) {r : ℝ} (hr : 0 < r) :
    range (regularMap c r) ∈ 𝓝ˢ (regularMap c r '' {x | (x.1 : ℂ) = 0}) := by
  rw [range_regularMap c hr, mem_nhdsSet_iff_exists]
  have hcont : ContinuousOn (fun x => ‖slope x - c‖) {x : S3 | u x ≠ 0} :=
    (((continuous_v.mul (Complex.continuous_ofReal.comp continuous_u.norm)).continuousOn.div
      (continuous_u.pow 2).continuousOn fun x hx => pow_ne_zero 2 hx).sub continuousOn_const).norm
  refine ⟨{x | u x ≠ 0} ∩ (fun x => ‖slope x - c‖) ⁻¹' Iio r,
    hcont.isOpen_inter_preimage (isOpen_ne.preimage continuous_u) isOpen_Iio, ?_,
    fun x hx => ⟨hx.1, le_of_lt (show ‖slope x - c‖ < r from hx.2)⟩⟩
  rintro _ ⟨x, (hx : (x.1 : ℂ) = 0), rfl⟩
  refine ⟨?_, ?_⟩
  · rw [mem_ofPred_eq, ← norm_ne_zero_iff, norm_u_regularMap]
    exact (factor_pos (regular_pos c r x)).ne'
  · simp [mem_preimage, slope_regularMap, hx, hr]

/-- The parametrisation of a regular tube is a closed embedding. -/
theorem isClosedEmbedding_regularMap (c : ℂ) {r : ℝ} (hr : 0 < r) :
    Topology.IsClosedEmbedding (regularMap c r) :=
  (continuous_point (by fun_prop) (by fun_prop) (regular_pos c r)).isClosedEmbedding
    (regularMap_injective c hr)

/-- The fibration pulls back to the model of type `(0, 1)` on a regular tube. -/
theorem comap_regularMap (c : ℂ) {r : ℝ} (hr : 0 < r) :
    Setoid.comap (regularMap c r) fibration.fibres = fibredSolidTorus 0 1 :=
  Setoid.ext fun _ y => (fibres_regularMap c r).trans
    ⟨fun ⟨_, h, he⟩ => regularMap_injective c hr he ▸ h, fun h => ⟨y, h, rfl⟩⟩

/-- A regular tube is a union of fibres. -/
theorem mem_range_regularMap_of_rel (c : ℂ) (r : ℝ) (x y : S3) (h : fibration.fibres x y)
    (hx : x ∈ range (regularMap c r)) : y ∈ range (regularMap c r) := by
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨x', -, hx'⟩ := (fibres_regularMap c r).1 h
  exact ⟨x', hx'⟩

/-- A point with `u ≠ 0` lies on the core of the tube around its invariant. -/
theorem mem_core_regularMap {x : S3} (hx : u x ≠ 0) :
    x ∈ regularMap (slope x) 1 '' {y | (y.1 : ℂ) = 0} := by
  have hmem : x ∈ range (regularMap (slope x) 1) := by
    rw [range_regularMap _ one_pos]; exact ⟨hx, by simp⟩
  obtain ⟨y, hy⟩ := hmem
  refine ⟨y, ?_, hy⟩
  have h := slope_regularMap (slope x) 1 y
  rw [hy] at h
  simpa using h

/-- The interior of the singular tube is `2 |u| < |v|`. -/
theorem mem_open_singularMap {x : S3} :
    x ∈ singularMap '' {y | ‖(y.1 : ℂ)‖ < 1} ↔ 2 * ‖u x‖ < ‖v x‖ := by
  constructor
  · rintro ⟨y, (hy : ‖(y.1 : ℂ)‖ < 1), rfl⟩
    show 2 * ‖u (singularMap y)‖ < ‖v (singularMap y)‖
    rw [norm_u_singularMap, norm_v_singularMap]
    nlinarith [factor_pos (singular_pos y)]
  · intro h
    have hmem : x ∈ range singularMap := by rw [range_singularMap]; exact h.le
    obtain ⟨y, rfl⟩ := hmem
    refine ⟨y, ?_, rfl⟩
    rw [norm_u_singularMap, norm_v_singularMap] at h
    show ‖(y.1 : ℂ)‖ < 1
    nlinarith [factor_pos (singular_pos y)]

/-- The interior of a regular tube consists of the invariants at distance less than `r` from `c`. -/
theorem mem_open_regularMap {c : ℂ} {r : ℝ} (hr : 0 < r) {x : S3} :
    x ∈ regularMap c r '' {y | ‖(y.1 : ℂ)‖ < 1} ↔ u x ≠ 0 ∧ ‖slope x - c‖ < r := by
  constructor
  · rintro ⟨y, (hy : ‖(y.1 : ℂ)‖ < 1), rfl⟩
    show u (regularMap c r y) ≠ 0 ∧ ‖slope (regularMap c r y) - c‖ < r
    refine ⟨?_, ?_⟩
    · rw [← norm_ne_zero_iff, norm_u_regularMap]
      exact (factor_pos (regular_pos c r y)).ne'
    · rw [slope_regularMap, add_sub_cancel_left, norm_mul, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      nlinarith
  · rintro ⟨h1, h2⟩
    have hmem : x ∈ range (regularMap c r) := by rw [range_regularMap c hr]; exact ⟨h1, h2.le⟩
    obtain ⟨y, rfl⟩ := hmem
    refine ⟨y, ?_, rfl⟩
    rw [slope_regularMap, add_sub_cancel_left, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg hr.le] at h2
    show ‖(y.1 : ℂ)‖ < 1
    nlinarith

/-- The invariant has modulus `|v| / |u|`. -/
theorem norm_slope {x : S3} (hx : u x ≠ 0) : ‖slope x‖ = ‖v x‖ / ‖u x‖ := by
  rw [slope, norm_div, norm_mul, norm_pow, Complex.norm_real, norm_norm]
  field_simp [norm_ne_zero_iff.2 hx]

/-- The core of the singular tube is `u = 0`. -/
theorem mem_core_singularMap {x : S3} :
    x ∈ singularMap '' {y | (y.1 : ℂ) = 0} ↔ u x = 0 := by
  constructor
  · rintro ⟨y, (hy : (y.1 : ℂ) = 0), rfl⟩
    show u (singularMap y) = 0
    simp [singularMap, hy]
  · intro h
    have hmem : x ∈ range singularMap := by
      rw [range_singularMap, mem_ofPred_eq, h, norm_zero, mul_zero]
      exact norm_nonneg _
    obtain ⟨y, rfl⟩ := hmem
    refine ⟨y, ?_, rfl⟩
    rw [singularMap, u_point, mul_eq_zero, Complex.ofReal_eq_zero] at h
    show (y.1 : ℂ) = 0
    simpa [(factor_pos (singular_pos y)).ne'] using h

/-! ### Two disjoint tubes and a section outside them -/

/-- The tubes around `v = 0` and around `u = 0` are disjoint. -/
theorem disjoint_ranges : Disjoint (range (regularMap 0 (1 / 2))) (range singularMap) := by
  rw [range_regularMap 0 one_half_pos, range_singularMap]
  refine Set.disjoint_left.2 fun x hx (h2 : 2 * ‖u x‖ ≤ ‖v x‖) => ?_
  obtain ⟨hu, hs⟩ := hx
  rw [sub_zero, norm_slope hu, div_le_iff₀ (norm_pos_iff.2 hu)] at hs
  nlinarith [norm_pos_iff.2 hu]

/-- Outside both open tubes lies the annulus `|u| / 2 ≤ |v| ≤ 2 |u|`. -/
theorem mem_remainder_iff {x : S3} :
    x ∉ regularMap 0 (1 / 2) '' {y | ‖(y.1 : ℂ)‖ < 1} ∧
        x ∉ singularMap '' {y | ‖(y.1 : ℂ)‖ < 1} ↔ ‖v x‖ ≤ 2 * ‖u x‖ ∧ ‖u x‖ ≤ 2 * ‖v x‖ := by
  simp only [mem_open_singularMap, mem_open_regularMap one_half_pos, sub_zero, not_lt, not_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    rcases eq_or_ne (u x) 0 with h | h
    · simp [h]
    · have := h1 h
      rw [norm_slope h, le_div_iff₀ (norm_pos_iff.2 h)] at this
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => ?_, h1⟩
    rw [norm_slope h, le_div_iff₀ (norm_pos_iff.2 h)]
    linarith

/-- The section `u / |u| = v / |v|` over the annulus `|u| / 2 ≤ |v| ≤ 2 |u|`. -/
def slice : Set S3 :=
  {x | (‖v x‖ ≤ 2 * ‖u x‖ ∧ ‖u x‖ ≤ 2 * ‖v x‖) ∧ v x * (‖u x‖ : ℂ) = u x * (‖v x‖ : ℂ)}

/-- Neither coordinate vanishes on the annulus. -/
theorem ne_zero_of_mem_remainder {x : S3} (h : ‖v x‖ ≤ 2 * ‖u x‖ ∧ ‖u x‖ ≤ 2 * ‖v x‖) :
    u x ≠ 0 ∧ v x ≠ 0 := by
  have hs := norm_sq_add x
  constructor <;> intro h0 <;> rw [h0, norm_zero] at h hs <;>
    nlinarith [norm_nonneg (u x), norm_nonneg (v x)]

/-- The slice is closed and meets each fibre of the annulus once. -/
theorem slice_isSection : IsClosed slice ∧
    ∀ x : S3, ‖v x‖ ≤ 2 * ‖u x‖ ∧ ‖u x‖ ≤ 2 * ‖v x‖ →
      ∃! y, y ∈ slice ∧ fibration.fibres x y := by
  refine ⟨?_, fun x hx => ?_⟩
  · refine ((isClosed_le continuous_v.norm (continuous_const.mul continuous_u.norm)).inter
      (isClosed_le continuous_u.norm (continuous_const.mul continuous_v.norm))).inter
      (isClosed_eq (continuous_v.mul (Complex.continuous_ofReal.comp continuous_u.norm))
        (continuous_u.mul (Complex.continuous_ofReal.comp continuous_v.norm)))
  · have hx' := hx
    obtain ⟨hu, hv⟩ := ne_zero_of_mem_remainder hx'
    have hnu : (‖u x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu)
    have hnv : (‖v x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv)
    let θ : Circle := ⟨u x * (‖v x‖ : ℂ) / (v x * (‖u x‖ : ℂ)), by
      simp [Submonoid.unitSphere, hu, hv, mul_comm ‖v x‖]⟩
    have hθ : (θ : ℂ) * (v x * (‖u x‖ : ℂ)) = u x * (‖v x‖ : ℂ) :=
      div_mul_cancel₀ _ (mul_ne_zero hv hnu)
    have hn1 : ‖(θ : ℂ) * u x‖ = ‖u x‖ := by rw [norm_mul, Circle.norm_coe, one_mul]
    have hn2 : ‖(θ : ℂ) ^ 2 * v x‖ = ‖v x‖ := by
      rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul]
    have h1 : Complex.normSq ((θ : ℂ) * u x) + Complex.normSq ((θ : ℂ) ^ 2 * v x) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hn1, hn2, norm_sq_add]
    let y : S3 := point ((θ : ℂ) * u x) ((θ : ℂ) ^ 2 * v x) (h1 ▸ one_pos)
    have hyu : u y = (θ : ℂ) * u x := by simp [y, factor_eq_one h1]
    have hyv : v y = (θ : ℂ) ^ 2 * v x := by simp [y, factor_eq_one h1]
    refine ⟨y, ⟨⟨?_, ?_⟩, fibres_iff.2 ⟨θ, hyu, hyv⟩⟩, fun z hz => ?_⟩
    · rw [hyu, hyv, hn1, hn2]; exact hx'
    · rw [hyu, hyv, hn1, hn2]
      linear_combination (θ : ℂ) * hθ
    · obtain ⟨⟨-, hzs⟩, hf⟩ := hz
      obtain ⟨η, hzu, hzv⟩ := fibres_iff.1 hf
      rw [hzu, hzv, norm_mul, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul,
        one_mul] at hzs
      have hη : η = θ := Circle.ext (mul_right_cancel₀
        (mul_ne_zero (Circle.coe_ne_zero η) (mul_ne_zero hv hnu))
        (show (η : ℂ) * ((η : ℂ) * (v x * (‖u x‖ : ℂ))) = (θ : ℂ) * ((η : ℂ) * (v x * (‖u x‖ : ℂ)))
          by linear_combination hzs - (η : ℂ) * hθ))
      exact ext (by rw [hzu, hyu, hη]) (by rw [hzv, hyv, hη])

/-! ### Orientation -/

/-- The real-linear map `(a, b) ↦ (Re a, Im a, Re b, -Im b)`. -/
def pack : ℂ × ℂ →L[ℝ] E4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => !₂[q.1.re, q.1.im, q.2.re, -q.2.im]
      map_add' := fun p q => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c q => by ext i; fin_cases i <;> simp }

/-- The determinant of four packed pairs is that of their real and imaginary parts. -/
theorem det_pack (a b : Fin 4 → ℂ) :
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (fun i => pack (a i, b i)) =
      Matrix.det !![(a 0).re, (a 1).re, (a 2).re, (a 3).re;
        (a 0).im, (a 1).im, (a 2).im, (a 3).im;
        (b 0).re, (b 1).re, (b 2).re, (b 3).re;
        -(b 0).im, -(b 1).im, -(b 2).im, -(b 3).im] := by
  rw [Basis.det_apply]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Basis.toMatrix_apply, EuclideanSpace.basisFun_repr, pack]

/-- The point `z = y₀ + y₁ i` of the plane of the coordinates `y`. -/
def planePoint (y : Fin 3 → ℝ) : ℂ := (y 0 : ℂ) + (y 1 : ℂ) * Complex.I

/-- The map to the plane coordinate is smooth. -/
theorem contDiff_planePoint : ContDiff ℝ 1 planePoint :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 0)).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 1)).mul contDiff_const)

/-- The conjugate of the plane coordinate is smooth. -/
theorem contDiff_conj_planePoint : ContDiff ℝ 1 fun y => conj (planePoint y) :=
  Complex.conjCLE.contDiff.comp contDiff_planePoint

/-- The map `y ↦ exp (i y₂)` is smooth. -/
theorem contDiff_exp : ContDiff ℝ 1 fun y : Fin 3 → ℝ => Complex.exp (y 2 * Complex.I) :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 2)).mul contDiff_const).cexp

/-- The frame at the centre of a normalised family is the family of packed derivatives. -/
theorem frameAt_point {a b : (Fin 3 → ℝ) → ℂ}
    (h : ∀ y, 0 < Complex.normSq (a y) + Complex.normSq (b y))
    (hq : ∀ y, Complex.normSq (a y) + Complex.normSq (b y) = 1 + (y 0 ^ 2 + y 1 ^ 2) / 4)
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) {A B : Fin 3 → ℂ}
    (hA : ∀ i, HasDerivAt (fun t : ℝ => a (t • Pi.single i 1)) (A i) 0)
    (hB : ∀ i, HasDerivAt (fun t : ℝ => b (t • Pi.single i 1)) (B i) 0) :
    ContDiff ℝ 1 (fun y => (point (a y) (b y) (h y) : E4)) ∧
      SphereTube.frameAt (fun y => (point (a y) (b y) (h y) : E4)) =
        fun i => pack ((Fin.cons (a 0) A : Fin 4 → ℂ) i, (Fin.cons (b 0) B : Fin 4 → ℂ) i) := by
  set F : (Fin 3 → ℝ) → E4 := fun y => (point (a y) (b y) (h y) : E4) with hF
  have hFeq : ∀ y, F y = (√(1 + (y 0 ^ 2 + y 1 ^ 2) / 4))⁻¹ • pack (a y, b y) := fun y => by
    rw [← hq y]; rfl
  have hG : ContDiff ℝ 1 fun y => pack (a y, b y) := pack.contDiff.comp (ha.prodMk hb)
  have hφ : ContDiff ℝ 1 fun y : Fin 3 → ℝ => (√(1 + (y 0 ^ 2 + y 1 ^ 2) / 4))⁻¹ :=
    ((show ContDiff ℝ 1 fun y : Fin 3 → ℝ => 1 + (y 0 ^ 2 + y 1 ^ 2) / 4 by fun_prop).sqrt
      fun y => by positivity).inv fun y => by positivity
  have hFd : ContDiff ℝ 1 F := by
    rw [funext hFeq]; exact hφ.smul hG
  refine ⟨hFd, ?_⟩
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · show F 0 = _
    rw [hFeq]
    simp
  · show fderiv ℝ F 0 (Pi.single j 1) = pack (A j, B j)
    have h1 : HasDerivAt (fun t : ℝ => F (t • Pi.single j 1))
        (fderiv ℝ F 0 (Pi.single j 1)) 0 := by
      have hl : HasDerivAt (fun t : ℝ => t • (Pi.single j 1 : Fin 3 → ℝ)) (Pi.single j 1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1 : Fin 3 → ℝ)
      have hf : HasFDerivAt F (fderiv ℝ F 0) ((0 : ℝ) • (Pi.single j 1 : Fin 3 → ℝ)) := by
        rw [zero_smul]; exact (hFd.differentiable one_ne_zero 0).hasFDerivAt
      exact hf.comp_hasDerivAt 0 hl
    have hs : HasDerivAt (fun t : ℝ =>
        1 + ((t * (Pi.single j 1 : Fin 3 → ℝ) 0) ^ 2 + (t * (Pi.single j 1 : Fin 3 → ℝ) 1) ^ 2) / 4)
        0 0 := by
      simpa using (((((hasDerivAt_id (0 : ℝ)).mul_const ((Pi.single j 1 : Fin 3 → ℝ) 0)).pow 2).add
        (((hasDerivAt_id (0 : ℝ)).mul_const ((Pi.single j 1 : Fin 3 → ℝ) 1)).pow 2)).div_const
          4).const_add (1 : ℝ)
    have hi := (hs.sqrt (by norm_num)).inv (by norm_num)
    have h2 : HasDerivAt (fun t : ℝ => F (t • Pi.single j 1)) (pack (A j, B j)) 0 := by
      have h3 := hi.smul (pack.hasFDerivAt.comp_hasDerivAt 0 ((hA j).prodMk (hB j)))
      simp only [hFeq, Pi.smul_apply, smul_eq_mul]
      exact h3.congr_deriv (by simp)
    exact h1.unique h2

/-- The singular tube has a positive chart at its centre and no negative one. -/
theorem chart_singularMap :
    (∃ (e : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (SphereTube.centre singularMap)))
      (G : (Fin 3 → ℝ) → Fin 3 → ℝ),
      (e.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
          (Manifold.sphereOrientation 3).toFun (SphereTube.centre singularMap) ∧
        (∀ y h, G y = e.equivFun (extChartAt (𝓡 3) (SphereTube.centre singularMap)
          (singularMap (⟨(y 0 : ℂ) + (y 1 : ℂ) * Complex.I, h⟩, Circle.exp (y 2))))) ∧
        IsOrientationPreservingAt G 0) ∧
    ¬∃ (e : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (SphereTube.centre singularMap)))
      (G : (Fin 3 → ℝ) → Fin 3 → ℝ),
      (e.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
          (-Manifold.sphereOrientation 3).toFun (SphereTube.centre singularMap) ∧
        (∀ y h, G y = e.equivFun (extChartAt (𝓡 3) (SphereTube.centre singularMap)
          (singularMap (⟨(y 0 : ℂ) + (y 1 : ℂ) * Complex.I, h⟩, Circle.exp (y 2))))) ∧
        IsOrientationPreservingAt G 0 := by
  have h : ∀ y : Fin 3 → ℝ, 0 < Complex.normSq (conj (planePoint y) / 2) +
      Complex.normSq (Complex.exp (y 2 * Complex.I)) := fun y => by
    rw [← Circle.coe_exp, Circle.normSq_coe]
    positivity [Complex.normSq_nonneg (conj (planePoint y) / 2)]
  obtain ⟨hd, hf⟩ := frameAt_point (A := ![1 / 2, -Complex.I / 2, 0]) (B := ![0, 0, Complex.I]) h
    (fun y => by
      rw [← Circle.coe_exp, Circle.normSq_coe, Complex.normSq_apply]
      simp [planePoint]; ring)
    (contDiff_conj_planePoint.div_const 2) contDiff_exp
    (fun i => by
      fin_cases i
      · simpa [planePoint] using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.div_const (2 : ℂ))
      · simpa [planePoint] using
          (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (-Complex.I)).div_const (2 : ℂ))
      · simpa [planePoint] using hasDerivAt_const (0 : ℝ) (0 : ℂ))
    (fun i => by
      fin_cases i
      · simpa using hasDerivAt_const (0 : ℝ) (1 : ℂ)
      · simpa using hasDerivAt_const (0 : ℝ) (1 : ℂ)
      · simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp)
  have hF : ∀ y h', (singularMap (⟨(y 0 : ℂ) + (y 1 : ℂ) * Complex.I, h'⟩,
      Circle.exp (y 2)) : E4) =
        (point (conj (planePoint y) / 2) (Complex.exp (y 2 * Complex.I)) (h y) : E4) :=
    fun y h' => rfl
  have hdet : 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (SphereTube.frameAt
        fun y => (point (conj (planePoint y) / 2) (Complex.exp (y 2 * Complex.I)) (h y) : E4)) := by
    rw [hf, det_pack]
    simp [planePoint, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    norm_num
  exact ⟨SphereTube.exists_chart_sphereOrientation _ hd (fun y => Subtype.property _) hF hdet,
    SphereTube.not_exists_chart_neg_sphereOrientation _ hd (fun y => Subtype.property _) hF hdet⟩

/-- The regular tube around `v = 0` has a positive chart at its centre. -/
theorem chart_regularMap :
    ∃ (e : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (SphereTube.centre (regularMap 0 (1 / 2)))))
      (G : (Fin 3 → ℝ) → Fin 3 → ℝ),
      (e.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
          (Manifold.sphereOrientation 3).toFun (SphereTube.centre (regularMap 0 (1 / 2))) ∧
        (∀ y h, G y = e.equivFun (extChartAt (𝓡 3) (SphereTube.centre (regularMap 0 (1 / 2)))
          (regularMap 0 (1 / 2) (⟨(y 0 : ℂ) + (y 1 : ℂ) * Complex.I, h⟩, Circle.exp (y 2))))) ∧
        IsOrientationPreservingAt G 0 := by
  have h : ∀ y : Fin 3 → ℝ, 0 < Complex.normSq (Complex.exp (y 2 * Complex.I)) +
      Complex.normSq ((0 + ((1 / 2 : ℝ) : ℂ) * conj (planePoint y)) *
        Complex.exp (y 2 * Complex.I) ^ 2) := fun y => by
    rw [← Circle.coe_exp, Circle.normSq_coe]
    positivity [Complex.normSq_nonneg ((0 + ((1 / 2 : ℝ) : ℂ) * conj (planePoint y)) *
      (Circle.exp (y 2) : ℂ) ^ 2)]
  obtain ⟨hd, hf⟩ := frameAt_point (A := ![0, 0, Complex.I]) (B := ![1 / 2, -Complex.I / 2, 0]) h
    (fun y => by
      rw [← Circle.coe_exp, Circle.normSq_coe, map_mul, map_pow, Circle.normSq_coe,
        Complex.normSq_apply]
      simp [planePoint]; ring)
    contDiff_exp ((contDiff_const.add (contDiff_const.mul contDiff_conj_planePoint)).mul
      (contDiff_exp.pow 2))
    (fun i => by
      fin_cases i
      · simpa using hasDerivAt_const (0 : ℝ) (1 : ℂ)
      · simpa using hasDerivAt_const (0 : ℝ) (1 : ℂ)
      · simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp)
    (fun i => by
      fin_cases i
      · simpa [planePoint, div_eq_inv_mul, mul_comm] using
          ((hasDerivAt_id (0 : ℝ)).ofReal_comp.div_const (2 : ℂ))
      · simpa [planePoint, div_eq_inv_mul, mul_comm, mul_assoc, mul_left_comm] using
          (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (-Complex.I)).div_const (2 : ℂ))
      · simpa [planePoint] using hasDerivAt_const (0 : ℝ) (0 : ℂ))
  refine SphereTube.exists_chart_sphereOrientation _ hd
    (fun y => Subtype.property _) (fun y h' => rfl) ?_
  rw [hf, det_pack]
  simp [planePoint, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  norm_num

/-! ### The curves of the section on the boundary tori -/

/-- The point `a` of the boundary circle of the disc. -/
def circlePoint (a : Circle) : D2 := ⟨(a : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe a).le⟩

/-- The boundary point `a` of the disc as a complex number. -/
@[simp]
theorem coe_circlePoint (a : Circle) : (circlePoint a : ℂ) = a := rfl

/-- The modulus of `v` on the boundary of the regular tube around `v = 0`. -/
theorem norm_v_regularMap_boundary (a b : Circle) :
    ‖v (regularMap 0 (1 / 2) (circlePoint a, b))‖ =
      factor (b : ℂ) ((0 + ((1 / 2 : ℝ) : ℂ) * conj (a : ℂ)) * (b : ℂ) ^ 2) / 2 := by
  rw [regularMap, v_point, norm_mul, norm_mul, norm_pow, zero_add, norm_mul, Complex.norm_real,
    Complex.norm_real, coe_circlePoint, Complex.norm_conj, Circle.norm_coe, Circle.norm_coe,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [Real.norm_of_nonneg]
  · ring_nf
  · simpa using (factor_pos (regular_pos 0 (1 / 2) (circlePoint a, b))).le

/-- The slice meets the boundary of the singular tube in the curve `t ↦ (t, t⁻¹)`. -/
theorem slice_boundary_singular :
    range (fun t : Circle => singularMap (circlePoint t, t⁻¹)) =
      slice ∩ range fun x : Circle × Circle => singularMap (circlePoint x.1, x.2) := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨?_, ⟨(t, t⁻¹), rfl⟩⟩
    show singularMap (circlePoint t, t⁻¹) ∈ slice
    have hc := factor_pos (singular_pos (circlePoint t, t⁻¹))
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [norm_u_singularMap, norm_v_singularMap, coe_circlePoint, Circle.norm_coe]; linarith
    · rw [norm_u_singularMap, norm_v_singularMap, coe_circlePoint, Circle.norm_coe]
      simp only [coe_circlePoint] at hc
      nlinarith
    · rw [norm_u_singularMap, norm_v_singularMap, coe_circlePoint, Circle.norm_coe]
      simp only [singularMap, u_point, v_point, coe_circlePoint, Circle.coe_inv_eq_conj]
      push_cast
      ring
  · rintro ⟨⟨-, hx⟩, ⟨a, b⟩, rfl⟩
    have hc := factor_pos (singular_pos (circlePoint a, b))
    change v (singularMap (circlePoint a, b)) * (‖u (singularMap (circlePoint a, b))‖ : ℂ) =
      u (singularMap (circlePoint a, b)) *
        (‖v (singularMap (circlePoint a, b))‖ : ℂ) at hx
    rw [norm_u_singularMap, norm_v_singularMap, coe_circlePoint, Circle.norm_coe] at hx
    simp only [singularMap, u_point, v_point, coe_circlePoint] at hx hc
    push_cast at hx
    have hab : b = a⁻¹ := Circle.ext (mul_left_cancel₀
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hc.ne')) (by
        rw [Circle.coe_inv_eq_conj]; linear_combination 2 * hx))
    exact ⟨a, by rw [hab]⟩

/-- The slice meets the boundary of the regular tube in the curve `t ↦ (t, t)`. -/
theorem slice_boundary_regular :
    range (fun t : Circle => regularMap 0 (1 / 2) (circlePoint t, t)) =
      slice ∩ range fun x : Circle × Circle => regularMap 0 (1 / 2) (circlePoint x.1, x.2) := by
  have hconj : ∀ t : Circle, conj (t : ℂ) * t = 1 := fun t => by
    rw [Complex.conj_mul', Circle.norm_coe]; simp
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨?_, ⟨(t, t), rfl⟩⟩
    show regularMap 0 (1 / 2) (circlePoint t, t) ∈ slice
    have hc := factor_pos (regular_pos 0 (1 / 2) (circlePoint t, t))
    refine ⟨?_, ?_⟩
    · rw [norm_u_regularMap, norm_v_regularMap_boundary]
      simp only [coe_circlePoint] at hc ⊢
      constructor <;> linarith
    · rw [norm_u_regularMap, norm_v_regularMap_boundary]
      simp only [regularMap, u_point, v_point, coe_circlePoint]
      generalize factor _ _ = k
      push_cast
      linear_combination (k : ℂ) ^ 2 * (t : ℂ) / 2 * hconj t
  · rintro ⟨⟨-, hx⟩, ⟨a, b⟩, rfl⟩
    have hc := factor_pos (regular_pos 0 (1 / 2) (circlePoint a, b))
    change v (regularMap 0 (1 / 2) (circlePoint a, b)) *
        (‖u (regularMap 0 (1 / 2) (circlePoint a, b))‖ : ℂ) =
      u (regularMap 0 (1 / 2) (circlePoint a, b)) *
        (‖v (regularMap 0 (1 / 2) (circlePoint a, b))‖ : ℂ) at hx
    rw [norm_u_regularMap, norm_v_regularMap_boundary] at hx
    simp only [regularMap, u_point, v_point, coe_circlePoint] at hx hc
    have hab : a⁻¹ * b = 1 := Circle.ext (mul_left_cancel₀ (mul_ne_zero
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hc.ne')) (Circle.coe_ne_zero b)) (by
        rw [Circle.coe_mul, Circle.coe_inv_eq_conj]
        push_cast at hx ⊢; linear_combination 2 * hx))
    exact ⟨a, by rw [inv_mul_eq_one.1 hab]⟩

/-! ### The space of fibres -/

/-- The invariant of the fibres with values in the unit sphere of `ℝ³`:
`(2 u² conj v / |u|, |v|² - |u|²)`. -/
def basePoint (x : S3) : EuclideanSpace ℝ (Fin 3) :=
  let A := 2 * (u x ^ 2 / (‖u x‖ : ℂ)) * (starRingEnd ℂ) (v x)
  !₂[A.re, A.im, ‖v x‖ ^ 2 - ‖u x‖ ^ 2]

/-- The map to the base sphere is continuous. -/
theorem continuous_basePoint : Continuous basePoint := by
  have h1 : Continuous fun z : ℂ => z ^ 2 / (‖z‖ : ℂ) := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    rcases eq_or_ne z 0 with rfl | hz
    · rw [ContinuousAt]
      simp only [norm_zero, Complex.ofReal_zero, div_zero]
      refine squeeze_zero_norm (a := fun w : ℂ => ‖w‖) (fun w => ?_)
        (by simpa using continuous_norm.tendsto (0 : ℂ))
      rw [norm_div, norm_pow, Complex.norm_real, norm_norm]
      rcases eq_or_ne ‖w‖ 0 with h | h
      · simp [h]
      · exact le_of_eq (by field_simp)
    · exact (continuous_pow 2).continuousAt.div
        (Complex.continuous_ofReal.comp continuous_norm).continuousAt
        (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))
  have hA : Continuous fun x : S3 => 2 * (u x ^ 2 / (‖u x‖ : ℂ)) * (starRingEnd ℂ) (v x) :=
    (continuous_const.mul (h1.comp continuous_u)).mul (Complex.continuous_conj.comp continuous_v)
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i
    · exact Complex.continuous_re.comp hA
    · exact Complex.continuous_im.comp hA
    · exact (continuous_v.norm.pow 2).sub (continuous_u.norm.pow 2))

/-- The map to the base sphere separates exactly the fibres. -/
theorem basePoint_eq_iff {x y : S3} : basePoint x = basePoint y ↔ fibration.fibres x y := by
  rw [fibres_iff]
  constructor
  · intro h
    have hre := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h
    have him := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h
    have hz := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) h
    have hA : 2 * (u x ^ 2 / (‖u x‖ : ℂ)) * (starRingEnd ℂ) (v x) =
        2 * (u y ^ 2 / (‖u y‖ : ℂ)) * (starRingEnd ℂ) (v y) :=
      Complex.ext (by simpa [basePoint] using hre) (by simpa [basePoint] using him)
    have hz' : ‖v x‖ ^ 2 - ‖u x‖ ^ 2 = ‖v y‖ ^ 2 - ‖u y‖ ^ 2 := by
      simpa [basePoint] using hz
    have hu : ‖u x‖ = ‖u y‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by
      nlinarith [norm_sq_add x, norm_sq_add y])
    rcases eq_or_ne (u x) 0 with h0 | h0
    · have hy0 : u y = 0 := norm_eq_zero.1 (by rw [← hu, h0, norm_zero])
      have hvx := norm_v_ne_zero h0
      obtain ⟨θ, hθ⟩ := exists_zpow_eq two_ne_zero (⟨v y / v x, by
        simp [Submonoid.unitSphere, hvx, norm_v_ne_zero hy0]⟩ : Circle)
      refine ⟨θ, by simp [h0, hy0], ?_⟩
      have h2 := congrArg (fun c : Circle => (c : ℂ)) hθ
      simp [zpow_ofNat] at h2
      rw [h2, div_mul_cancel₀]
      exact norm_ne_zero_iff.1 (by rw [hvx]; norm_num)
    · have hy0 : u y ≠ 0 := fun hc => h0 (norm_eq_zero.1 (by rw [hu, hc, norm_zero]))
      let θ : Circle := ⟨u y / u x, by simp [Submonoid.unitSphere, ← hu, h0]⟩
      refine ⟨θ, (div_mul_cancel₀ _ h0).symm, ?_⟩
      rw [← hu] at hA
      have hn : (‖u x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
      have hc : u x ^ 2 * (starRingEnd ℂ) (v x) = u y ^ 2 * (starRingEnd ℂ) (v y) := by
        field_simp at hA
        linear_combination hA
      have hd := congrArg (starRingEnd ℂ) hc
      simp only [map_mul, map_pow, Complex.conj_conj] at hd
      have hnx : (starRingEnd ℂ) (u x) * u x = (‖u x‖ : ℂ) ^ 2 := Complex.conj_mul' _
      have hny : (starRingEnd ℂ) (u y) * u y = (‖u x‖ : ℂ) ^ 2 := by
        rw [Complex.conj_mul', hu]
      have key : (‖u x‖ : ℂ) ^ 4 * (v x * u y ^ 2) = (‖u x‖ : ℂ) ^ 4 * (v y * u x ^ 2) := by
        linear_combination (u x * u y) ^ 2 * hd -
          v x * u y ^ 2 * ((starRingEnd ℂ) (u x) * u x + (‖u x‖ : ℂ) ^ 2) * hnx +
          v y * u x ^ 2 * ((starRingEnd ℂ) (u y) * u y + (‖u x‖ : ℂ) ^ 2) * hny
      have key' := mul_left_cancel₀ (pow_ne_zero 4 hn) key
      show v y = (u y / u x) ^ 2 * v x
      field_simp
      linear_combination -key'
  · rintro ⟨θ, hu, hv⟩
    have hθ : (starRingEnd ℂ) (θ : ℂ) * (θ : ℂ) = 1 := by
      rw [Complex.conj_mul', Circle.norm_coe]; simp
    have hA : 2 * (u y ^ 2 / (‖u y‖ : ℂ)) * (starRingEnd ℂ) (v y) =
        2 * (u x ^ 2 / (‖u x‖ : ℂ)) * (starRingEnd ℂ) (v x) := by
      rw [hu, hv]
      simp only [norm_mul, Circle.norm_coe, one_mul, map_mul, map_pow]
      linear_combination 2 * (u x ^ 2 / (‖u x‖ : ℂ)) * (starRingEnd ℂ) (v x) *
        ((starRingEnd ℂ) (θ : ℂ) * (θ : ℂ) + 1) * hθ
    simp only [basePoint, hA]
    simp [hu, hv, Circle.norm_coe]

/-- The map to the base takes values in the standard sphere. -/
theorem basePoint_mem (x : S3) : basePoint x ∈ Surface.standard 0 := by
  set A := 2 * (u x ^ 2 / (‖u x‖ : ℂ)) * (starRingEnd ℂ) (v x) with hA
  have hn : ‖A‖ = 2 * ‖u x‖ * ‖v x‖ := by
    simp only [hA, norm_mul, norm_div, norm_pow, Complex.norm_real, norm_norm, Complex.norm_conj,
      Complex.norm_two]
    rcases eq_or_ne ‖u x‖ 0 with h | h
    · simp [h]
    · field_simp
  have h2 : A.re ^ 2 + A.im ^ 2 = 4 * ‖u x‖ ^ 2 * ‖v x‖ ^ 2 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn]; ring
  simp only [Surface.standard, mem_ofPred_eq, basePoint, ← hA, Finset.univ_eq_empty,
    Finset.prod_empty, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination h2 + (‖u x‖ ^ 2 + ‖v x‖ ^ 2 + 1) * norm_sq_add x

/-- The map to the base sphere is onto. -/
theorem exists_basePoint_eq (q : Surface.standard 0) :
    ∃ x, basePoint x = (q : EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨q, hq⟩ := q
  simp only [Surface.standard, mem_ofPred_eq, Finset.univ_eq_empty, Finset.prod_empty,
    mul_one] at hq
  have hz : q 2 ≤ 1 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
  rcases eq_or_lt_of_le hz with h1 | h1
  · refine ⟨point 0 1 (by simp), PiLp.ext fun i => ?_⟩
    have h0 : q 0 = 0 := by nlinarith [sq_nonneg (q 1)]
    have h0' : q 1 = 0 := by nlinarith [sq_nonneg (q 0)]
    fin_cases i <;> simp [basePoint, factor, h0, h0', h1]
  · have hr2 : 0 < (1 - q 2) / 2 := by linarith
    set r : ℝ := √((1 - q 2) / 2) with hr
    have hrpos : 0 < r := Real.sqrt_pos.2 hr2
    have hrr : r ^ 2 = (1 - q 2) / 2 := Real.sq_sqrt hr2.le
    set b : ℂ := (⟨q 0, -(q 1)⟩ : ℂ) / ((2 * r : ℝ) : ℂ) with hb
    have hbn : Complex.normSq b = (1 + q 2) / 2 := by
      rw [hb, map_div₀, Complex.normSq_ofReal, Complex.normSq_apply, div_eq_iff (by positivity)]
      linear_combination hq - 2 * (1 + q 2) * hrr
    have hpos : 0 < Complex.normSq (r : ℂ) + Complex.normSq b := by
      rw [hbn, Complex.normSq_ofReal, ← sq, hrr]; linarith
    have hf : factor (r : ℂ) b = 1 := by
      rw [factor, hbn, Complex.normSq_ofReal, ← sq, hrr,
        show (1 - q 2) / 2 + (1 + q 2) / 2 = (1 : ℝ) by ring]
      simp
    refine ⟨point (r : ℂ) b hpos, ?_⟩
    have hA : 2 * (u (point (r : ℂ) b hpos) ^ 2 / (‖u (point (r : ℂ) b hpos)‖ : ℂ)) *
        (starRingEnd ℂ) (v (point (r : ℂ) b hpos)) = ⟨q 0, q 1⟩ := by
      simp only [u_point, v_point, hf, Complex.ofReal_one, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hrpos.le]
      simp only [hb, map_div₀, Complex.conj_ofReal]
      rw [show (starRingEnd ℂ) (⟨q 0, -(q 1)⟩ : ℂ) = ⟨q 0, q 1⟩ from
        Complex.ext rfl (neg_neg _)]
      push_cast
      field_simp
      rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hrpos.ne')]
    refine PiLp.ext fun i => ?_
    simp only [basePoint, hA]
    fin_cases i
    · simp
    · simp
    · simp only [u_point, v_point, hf, Complex.ofReal_one, one_mul, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, Complex.sq_norm, hbn, hrr]
      simp
      ring

/-- The base of the fibration is a 2-sphere. -/
theorem isOfType_base : Surface.IsOfType (Quotient fibration.fibres) 0 0 0 := by
  let f : Quotient fibration.fibres → Surface.standard 0 :=
    Quotient.lift (fun x => ⟨basePoint x, basePoint_mem x⟩)
      fun _ _ h => Subtype.ext (basePoint_eq_iff.2 h)
  have hf : Continuous f :=
    (Continuous.subtype_mk continuous_basePoint basePoint_mem).quotient_lift _
  have hbij : Function.Bijective f := by
    refine ⟨fun a b => ?_, fun q => ?_⟩
    · induction a using Quotient.ind
      induction b using Quotient.ind
      exact fun h => Quotient.sound (basePoint_eq_iff.1 (congrArg Subtype.val h))
    · obtain ⟨x, hx⟩ := exists_basePoint_eq q
      exact ⟨Quotient.mk _ x, Subtype.ext hx⟩
  refine ⟨Fin.elim0, ∅, fun j => j.elim0, fun i => i.elim0, fun j => j.elim0, rfl, ⟨?_⟩⟩
  refine (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hf).trans
    ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr ?_))
  ext q
  simp

end Manifold3.SphereOneTwo
