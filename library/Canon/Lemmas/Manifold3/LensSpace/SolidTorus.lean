import Canon.Lemmas.Manifold3.LensSpace.Covering
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The two solid tori of a cyclic quotient of the unit sphere of `ℂ²`

The torus `‖z‖ = ‖w‖` cuts the unit sphere of `ℂ²` into the two pieces `‖z‖ ≤ ‖w‖` and
`‖w‖ ≤ ‖z‖`, which are invariant under the rotations `(z, w) ↦ (a z, b w)`. Let `f` be a quotient
map of the sphere whose fibres are the orbits of `(z, w) ↦ (ζ z, ζ ^ m w)`, for `ζ` a primitive
`n`-th root of unity and `m` invertible modulo `n` (for instance the projection onto the lens
space `L(n, m)`). Then the images of the two pieces are
solid tori, homeomorphic to `closedBall (0 : ℂ) 1 × Circle`; they cover the quotient and meet in
the image of the torus, which is the boundary torus of each.

For `r m ≡ 1 (mod n)` the homeomorphism of the first piece sends the class of `(z, w)` to
`(√2 z u ^ (-r), u ^ n)` with `u = w / ‖w‖`.

## Main statements

* `Manifold3.ComplexSphere.exists_homeomorph_solidTorus_apply`: the image of `‖z‖ ≤ ‖w‖` is a
  solid torus, by the explicit map above.
* `Manifold3.ComplexSphere.exists_homeomorph_solidTorus`: the image of `‖z‖ ≤ ‖w‖` is a solid
  torus, the disc coordinate of the class of `(z, w)` having norm `√2 ‖z‖`.
* `Manifold3.ComplexSphere.exists_homeomorph_solidTorus_swap`: the same for `‖w‖ ≤ ‖z‖`.
* `Manifold3.ComplexSphere.exists_homeomorph_solidTorus_frontier` and its companion: the points
  of one solid torus that lie in the other are those of its boundary torus.
-/

open Metric Topology Set

namespace Manifold3.ComplexSphere

/-- The second coordinate of a point `(z, w)` of the unit sphere of `ℂ²` with `‖z‖ ≤ ‖w‖` is not
zero. -/
theorem coord_one_ne_zero_of_le {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (h : ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖) :
    (x : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0 := by
  intro h1
  rw [h1, norm_zero] at h
  have h0 : ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ = 0 := le_antisymm h (norm_nonneg _)
  have h2 := norm_sq_add x
  rw [h1, h0] at h2
  simp at h2

/-- The first coordinate of a point of the unit sphere of `ℂ²` is a continuous function. -/
theorem continuous_coord (i : Fin 2) :
    Continuous fun x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
      (x : EuclideanSpace ℂ (Fin 2)) i :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) i).comp continuous_subtype_val

/-- The piece `‖z‖ ≤ ‖w‖` of the unit sphere of `ℂ²` is closed. -/
theorem isClosed_setOf_norm_le :
    IsClosed {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
      ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖} :=
  isClosed_le (continuous_coord 0).norm (continuous_coord 1).norm

/-- On the piece `‖z‖ ≤ ‖w‖` of the unit sphere of `ℂ²`, the first coordinate has norm at most
`1 / √2`. -/
theorem sqrt_two_mul_norm_le {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (h : ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖) :
    √2 * ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ 1 := by
  have h1 := norm_sq_add x
  have h2 : ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2 ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h 2
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

/-- On the unit sphere of `ℂ²`, the equality `√2 ‖z‖ = 1` holds exactly on the torus
`‖z‖ = ‖w‖`. -/
theorem sqrt_two_mul_norm_eq_one_iff (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    √2 * ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ = 1 ↔
      ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ = ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ := by
  have h1 := norm_sq_add x
  have h2 : (√2 * ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖) ^ 2 =
      2 * ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h3 : (0 : ℝ) ≤ √2 * ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ :=
    mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg _)
  rw [← sq_eq_sq₀ h3 zero_le_one, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), h2]
  constructor <;> intro h <;> linarith

/-- The direction `w / ‖w‖` of the second coordinate of a point `(z, w)` of the piece
`‖z‖ ≤ ‖w‖` of the unit sphere of `ℂ²`, a point of the unit circle. -/
noncomputable def direction
    (x : {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 //
      ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖}) : Circle :=
  ⟨(x.1 : EuclideanSpace ℂ (Fin 2)) 1 / (‖(x.1 : EuclideanSpace ℂ (Fin 2)) 1‖ : ℂ),
    mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.2 (coord_one_ne_zero_of_le x.2))])⟩

/-- The second coordinate of a point of the piece `‖z‖ ≤ ‖w‖` is its norm times its direction. -/
theorem norm_mul_direction
    (x : {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 //
      ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖}) :
    (‖(x.1 : EuclideanSpace ℂ (Fin 2)) 1‖ : ℂ) * (direction x : ℂ) =
      (x.1 : EuclideanSpace ℂ (Fin 2)) 1 := by
  have h : (‖(x.1 : EuclideanSpace ℂ (Fin 2)) 1‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (coord_one_ne_zero_of_le x.2))
  change (‖(x.1 : EuclideanSpace ℂ (Fin 2)) 1‖ : ℂ) *
    ((x.1 : EuclideanSpace ℂ (Fin 2)) 1 / (‖(x.1 : EuclideanSpace ℂ (Fin 2)) 1‖ : ℂ)) = _
  field_simp

/-- The direction of the second coordinate is a continuous function on the piece `‖z‖ ≤ ‖w‖`. -/
theorem continuous_direction : Continuous direction := by
  refine Continuous.subtype_mk ?_ _
  refine Continuous.div ((continuous_coord 1).comp continuous_subtype_val)
    (Complex.continuous_ofReal.comp ((continuous_coord 1).comp continuous_subtype_val).norm) ?_
  intro x
  exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (coord_one_ne_zero_of_le x.2))

/-- The map `(z, w) ↦ (√2 z u ^ (-r), u ^ n)`, where `u = w / ‖w‖`, of the piece `‖z‖ ≤ ‖w‖` of
the unit sphere of `ℂ²` to the solid torus `closedBall (0 : ℂ) 1 × Circle`. -/
noncomputable def toSolidTorus (n : ℕ) (r : ℤ)
    (x : {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 //
      ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖}) :
    closedBall (0 : ℂ) 1 × Circle :=
  (⟨(√2 : ℝ) * (x.1 : EuclideanSpace ℂ (Fin 2)) 0 * ((direction x ^ (-r) : Circle) : ℂ), by
      rw [mem_closedBall_zero_iff, norm_mul, norm_mul, Circle.norm_coe, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
      exact sqrt_two_mul_norm_le x.2⟩, direction x ^ n)

/-- The disc coordinate of the image of `(z, w)` in the solid torus is `√2 z u ^ (-r)`, where
`u = w / ‖w‖`. -/
theorem coe_toSolidTorus_fst (n : ℕ) (r : ℤ)
    (x : {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 //
      ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖}) :
    ((toSolidTorus n r x).1 : ℂ) =
      (√2 : ℝ) * (x.1 : EuclideanSpace ℂ (Fin 2)) 0 * ((direction x ^ (-r) : Circle) : ℂ) :=
  rfl

/-- The circle coordinate of the image of `(z, w)` in the solid torus is `u ^ n`, where
`u = w / ‖w‖`. -/
theorem toSolidTorus_snd (n : ℕ) (r : ℤ)
    (x : {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 //
      ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖}) :
    (toSolidTorus n r x).2 = direction x ^ n :=
  rfl

/-- The disc coordinate of the image of `(z, w)` in the solid torus has norm `√2 ‖z‖`. -/
theorem norm_toSolidTorus_fst (n : ℕ) (r : ℤ)
    (x : {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 //
      ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖}) :
    ‖((toSolidTorus n r x).1 : ℂ)‖ = √2 * ‖(x.1 : EuclideanSpace ℂ (Fin 2)) 0‖ := by
  rw [coe_toSolidTorus_fst, norm_mul, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2)]

/-- The map of the piece `‖z‖ ≤ ‖w‖` to the solid torus is continuous. -/
theorem continuous_toSolidTorus (n : ℕ) (r : ℤ) : Continuous (toSolidTorus n r) := by
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (continuous_direction.pow n)
  exact (continuous_const.mul ((continuous_coord 0).comp continuous_subtype_val)).mul
    (continuous_subtype_val.comp (continuous_direction.zpow (-r)))

/-- Every `n`-th root of unity on the circle is a power of a primitive one. -/
theorem exists_zpow_eq_of_pow_eq_one {ζ : Circle} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : n ≠ 0)
    {ξ : Circle} (hξ : ξ ^ n = 1) : ∃ j : ℤ, ζ ^ j = ξ := by
  have : NeZero n := ⟨hn⟩
  have h : IsPrimitiveRoot (ζ : ℂ) n :=
    hζ.map_of_injective (f := Circle.coeHom) Circle.coe_injective
  have hξ' : (ξ : ℂ) ^ n = 1 := by rw [← Circle.coe_pow, hξ, Circle.coe_one]
  obtain ⟨i, -, hi⟩ := h.eq_pow_of_pow_eq_one hξ'
  exact ⟨i, Circle.ext (by rw [zpow_natCast, Circle.coe_pow, hi])⟩

/-- Two points of the piece `‖z‖ ≤ ‖w‖` of the unit sphere of `ℂ²` have the same image in the
solid torus exactly when they lie in one orbit of `(z, w) ↦ (ζ z, ζ ^ m w)`, for `ζ` a primitive
`n`-th root of unity and `m r ≡ 1 (mod n)`. -/
theorem toSolidTorus_eq_iff {ζ : Circle} {n : ℕ} {m r : ℤ} (hζ : IsPrimitiveRoot ζ n)
    (hn : n ≠ 0) (hr : m * r ≡ 1 [ZMOD n])
    (x y : {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 //
      ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖}) :
    toSolidTorus n r x = toSolidTorus n r y ↔ ∃ k : ℤ,
      (y.1 : EuclideanSpace ℂ (Fin 2)) 0 =
          (ζ ^ k : Circle) * (x.1 : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y.1 : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x.1 : EuclideanSpace ℂ (Fin 2)) 1 := by
  have h2ne : ((√2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 two_pos).ne'
  constructor
  · intro h
    have h2 : direction x ^ n = direction y ^ n := congrArg Prod.snd h
    have h1 : ((toSolidTorus n r x).1 : ℂ) = ((toSolidTorus n r y).1 : ℂ) := by rw [h]
    have hn0 : ‖(x.1 : EuclideanSpace ℂ (Fin 2)) 0‖ = ‖(y.1 : EuclideanSpace ℂ (Fin 2)) 0‖ := by
      have h3 := congrArg norm h1
      rw [norm_toSolidTorus_fst, norm_toSolidTorus_fst] at h3
      exact mul_left_cancel₀ (Real.sqrt_pos.2 two_pos).ne' h3
    have hn1 : ‖(x.1 : EuclideanSpace ℂ (Fin 2)) 1‖ = ‖(y.1 : EuclideanSpace ℂ (Fin 2)) 1‖ := by
      have hx := norm_sq_add x.1
      have hy := norm_sq_add y.1
      rw [hn0] at hx
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
    obtain ⟨j, hj⟩ := exists_zpow_eq_of_pow_eq_one hζ hn (ξ := direction y / direction x)
      (by rw [div_pow, h2, div_self'])
    have hdy : direction y = ζ ^ j * direction x := by rw [hj, div_mul_cancel]
    have hcirc : ζ ^ (r * j) * direction y ^ (-r) = direction x ^ (-r) := by
      have h0 : r * j + j * -r = 0 := by ring
      rw [hdy, mul_zpow, ← mul_assoc, ← zpow_mul, ← zpow_add, h0, zpow_zero, one_mul]
    refine ⟨r * j, ?_, ?_⟩
    · rw [coe_toSolidTorus_fst, coe_toSolidTorus_fst, ← hcirc, Circle.coe_mul] at h1
      apply mul_right_cancel₀ (Circle.coe_ne_zero (direction y ^ (-r)))
      apply mul_left_cancel₀ h2ne
      linear_combination -h1
    · have hpow : ζ ^ (m * (r * j)) = ζ ^ j :=
        zpow_eq_zpow_of_modEq hζ.pow_eq_one (by simpa [mul_assoc] using hr.mul_right j)
      rw [hpow, ← norm_mul_direction y, ← norm_mul_direction x, hdy, hn1, Circle.coe_mul]
      ring
  · rintro ⟨k, h₀, h₁⟩
    have hn1 : ‖(y.1 : EuclideanSpace ℂ (Fin 2)) 1‖ = ‖(x.1 : EuclideanSpace ℂ (Fin 2)) 1‖ := by
      rw [h₁, norm_mul, Circle.norm_coe, one_mul]
    have hdy : direction y = ζ ^ (m * k) * direction x := by
      apply Circle.ext
      change (y.1 : EuclideanSpace ℂ (Fin 2)) 1 / (‖(y.1 : EuclideanSpace ℂ (Fin 2)) 1‖ : ℂ) =
        ((ζ ^ (m * k) : Circle) : ℂ) *
          ((x.1 : EuclideanSpace ℂ (Fin 2)) 1 / (‖(x.1 : EuclideanSpace ℂ (Fin 2)) 1‖ : ℂ))
      rw [hn1, h₁, mul_div_assoc]
    have hz : ζ ^ k * (ζ ^ (m * k)) ^ (-r) = 1 := by
      have h0 : k + m * k * -r ≡ 0 [ZMOD n] := by
        rw [Int.modEq_iff_dvd]
        have h3 := (Int.modEq_iff_dvd.mp hr).mul_left (-k)
        have h4 : 0 - (k + m * k * -r) = -k * (1 - m * r) := by ring
        rw [h4]
        exact h3
      rw [← zpow_mul, ← zpow_add, zpow_eq_zpow_of_modEq hζ.pow_eq_one h0, zpow_zero]
    have hz' : ((ζ ^ k : Circle) : ℂ) * (((ζ ^ (m * k)) ^ (-r) : Circle) : ℂ) = 1 := by
      rw [← Circle.coe_mul, hz, Circle.coe_one]
    apply Prod.ext
    · apply Subtype.ext
      rw [coe_toSolidTorus_fst, coe_toSolidTorus_fst, h₀, hdy, mul_zpow, Circle.coe_mul]
      linear_combination (-((√2 : ℝ) * (x.1 : EuclideanSpace ℂ (Fin 2)) 0 *
        ((direction x ^ (-r) : Circle) : ℂ))) * hz'
    · rw [toSolidTorus_snd, toSolidTorus_snd, hdy, mul_pow, ← zpow_natCast (ζ ^ (m * k)),
        ← zpow_mul, mul_comm (m * k), zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow, one_mul]

/-- The map of the piece `‖z‖ ≤ ‖w‖` of the unit sphere of `ℂ²` to the solid torus is onto. -/
theorem surjective_toSolidTorus {n : ℕ} (hn : n ≠ 0) (r : ℤ) :
    Function.Surjective (toSolidTorus n r) := by
  rintro ⟨⟨d, hd⟩, c⟩
  obtain ⟨u, hu⟩ : ∃ u : Circle, u ^ n = c := ⟨Circle.exp (Complex.arg c / n), by
    rw [← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn),
      Circle.exp_arg]⟩
  have hd' : ‖d‖ ≤ 1 := mem_closedBall_zero_iff.1 hd
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have h22 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < 1 - ‖d‖ ^ 2 / 2 := by nlinarith [norm_nonneg d]
  have hs0 : 0 < √(1 - ‖d‖ ^ 2 / 2) := Real.sqrt_pos.2 hpos
  have hs2 : √(1 - ‖d‖ ^ 2 / 2) ^ 2 = 1 - ‖d‖ ^ 2 / 2 := Real.sq_sqrt hpos.le
  have hz : ‖d / ((√2 : ℝ) : ℂ) * ((u ^ r : Circle) : ℂ)‖ = ‖d‖ / √2 := by
    rw [norm_mul, Circle.norm_coe, mul_one, norm_div, Complex.norm_real,
      Real.norm_of_nonneg h2.le]
  have hw : ‖((√(1 - ‖d‖ ^ 2 / 2) : ℝ) : ℂ) * (u : ℂ)‖ = √(1 - ‖d‖ ^ 2 / 2) := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hs0.le]
  have hzw : ‖d / ((√2 : ℝ) : ℂ) * ((u ^ r : Circle) : ℂ)‖ ^ 2 +
      ‖((√(1 - ‖d‖ ^ 2 / 2) : ℝ) : ℂ) * (u : ℂ)‖ ^ 2 = 1 := by
    rw [hz, hw, div_pow, h22, hs2]
    ring
  have hle : ‖d / ((√2 : ℝ) : ℂ) * ((u ^ r : Circle) : ℂ)‖ ≤
      ‖((√(1 - ‖d‖ ^ 2 / 2) : ℝ) : ℂ) * (u : ℂ)‖ := by
    rw [hz, hw]
    refine le_of_sq_le_sq ?_ hs0.le
    rw [div_pow, h22, hs2]
    nlinarith [norm_nonneg d]
  refine ⟨⟨mk _ _ hzw, hle⟩, ?_⟩
  have hdir : direction ⟨mk _ _ hzw, hle⟩ = u := by
    apply Circle.ext
    change ((√(1 - ‖d‖ ^ 2 / 2) : ℝ) : ℂ) * (u : ℂ) /
      ((‖((√(1 - ‖d‖ ^ 2 / 2) : ℝ) : ℂ) * (u : ℂ)‖ : ℝ) : ℂ) = u
    rw [hw, mul_div_assoc, mul_comm, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hs0.ne')]
  apply Prod.ext
  · apply Subtype.ext
    rw [coe_toSolidTorus_fst, hdir]
    change ((√2 : ℝ) : ℂ) * (d / ((√2 : ℝ) : ℂ) * ((u ^ r : Circle) : ℂ)) *
      ((u ^ (-r) : Circle) : ℂ) = d
    have hu' : ((u ^ r : Circle) : ℂ) * ((u ^ (-r) : Circle) : ℂ) = 1 := by
      rw [← Circle.coe_mul, ← zpow_add, add_neg_cancel, zpow_zero, Circle.coe_one]
    have h2' : ((√2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2.ne'
    calc ((√2 : ℝ) : ℂ) * (d / ((√2 : ℝ) : ℂ) * ((u ^ r : Circle) : ℂ)) *
          ((u ^ (-r) : Circle) : ℂ)
        = ((√2 : ℝ) : ℂ) * (d / ((√2 : ℝ) : ℂ)) *
          (((u ^ r : Circle) : ℂ) * ((u ^ (-r) : Circle) : ℂ)) := by ring
      _ = d := by rw [hu', mul_one, mul_div_cancel₀ _ h2']
  · rw [toSolidTorus_snd, hdir, hu]

variable {X : Type*} {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → X} {ζ : Circle} {n : ℕ}
  {m : ℤ}

/-- Two points of the unit sphere of `ℂ²` in one orbit of `(z, w) ↦ (ζ z, ζ ^ m w)` have
coordinates of the same norms. -/
theorem norm_eq_of_cyclic
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1)
    {x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1} (h : f x = f y) :
    ‖(y : EuclideanSpace ℂ (Fin 2)) 0‖ = ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ∧
      ‖(y : EuclideanSpace ℂ (Fin 2)) 1‖ = ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ := by
  obtain ⟨k, h₀, h₁⟩ := (hfib x y).mp h
  rw [h₀, h₁, norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul, one_mul]
  exact ⟨rfl, rfl⟩

/-- The images of the two pieces `‖z‖ ≤ ‖w‖` and `‖w‖ ≤ ‖z‖` of the unit sphere of `ℂ²` under a
surjective map cover its target. -/
theorem image_union_image_eq_univ (hf : Function.Surjective f) :
    f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖} ∪
      f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖} =
        univ := by
  rw [← image_union, ← image_univ_of_surjective hf]
  congr 1
  exact eq_univ_of_forall fun x =>
    le_total ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖

/-- A point `f x` lies in the image of the piece `‖w‖ ≤ ‖z‖` exactly when `x` lies in that piece,
if the fibres of `f` are the orbits of `(z, w) ↦ (ζ z, ζ ^ m w)`. -/
theorem mem_image_setOf_norm_le_iff
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1)
    (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    f x ∈ f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖} ↔
      ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨h0, h1⟩ := norm_eq_of_cyclic hfib hyx
    rw [h0, h1]
    exact hy
  · exact fun h => ⟨x, h, rfl⟩

/-- The fibres of the composition of `f` with the exchange of coordinates are the orbits of
`(z, w) ↦ (ξ z, ξ ^ r w)` with `ξ = ζ ^ m`, if those of `f` are the orbits of
`(z, w) ↦ (ζ z, ζ ^ m w)` and `m r ≡ 1 (mod n)`, where `ζ ^ n = 1`. -/
theorem comp_swap_eq_iff {r : ℤ} (hζ : ζ ^ n = 1) (hr : m * r ≡ 1 [ZMOD n])
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1)
    (x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (f ∘ swap) x = (f ∘ swap) y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 =
          ((ζ ^ m) ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          ((ζ ^ m) ^ (r * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1 := by
  have hpow : ∀ k : ℤ, (ζ ^ m) ^ (r * k) = ζ ^ k := fun k => by
    rw [← zpow_mul]
    exact zpow_eq_zpow_of_modEq hζ (by simpa [mul_assoc] using hr.mul_right k)
  rw [Function.comp_apply, Function.comp_apply, hfib]
  simp only [swap_zero, swap_one]
  refine exists_congr fun k => ?_
  rw [hpow, ← zpow_mul]
  exact and_comm

section

variable [TopologicalSpace X]

/-- The image of the piece `‖z‖ ≤ ‖w‖` of the unit sphere of `ℂ²` in a cyclic quotient is a solid
torus, by an explicit map. Here `f` is a quotient map whose fibres are the orbits of
`(z, w) ↦ (ζ z, ζ ^ m w)`, with `ζ` a primitive `n`-th root of unity, `n ≥ 1`, and
`m r ≡ 1 (mod n)`. There is a homeomorphism onto `closedBall (0 : ℂ) 1 × Circle` that sends the
image of `(z, w)` to `(√2 z u ^ (-r), u ^ n)`, where `u = w / ‖w‖`. -/
theorem exists_homeomorph_solidTorus_apply (hf : IsQuotientMap f) (hζ : IsPrimitiveRoot ζ n)
    (hn : n ≠ 0) {r : ℤ} (hr : m * r ≡ 1 [ZMOD n])
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1) :
    ∃ e : f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖} ≃ₜ
        closedBall (0 : ℂ) 1 × Circle,
      ∀ (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
        (hx : ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖),
        e ⟨f x, mem_image_of_mem f hx⟩ = toSolidTorus n r ⟨x, hx⟩ := by
  have hT2 : T2Space X :=
    t2Space_of_cyclic hf hζ.pow_eq_one (Nat.pos_of_ne_zero hn) hfib
  have : CompactSpace {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 //
      ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖} :=
    isCompact_iff_compactSpace.mp isClosed_setOf_norm_le.isCompact
  let g : {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 //
      ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖} →
      f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖} :=
    fun a => ⟨f a.1, mem_image_of_mem f a.2⟩
  have hg : IsQuotientMap g := by
    refine IsQuotientMap.of_compact_t2
      (Continuous.subtype_mk (hf.continuous.comp continuous_subtype_val) _) ?_
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hΦ : IsQuotientMap (toSolidTorus n r) :=
    IsQuotientMap.of_compact_t2 (continuous_toSolidTorus n r) (surjective_toSolidTorus hn r)
  have key : ∀ a b, g a = g b ↔ toSolidTorus n r a = toSolidTorus n r b := by
    intro a b
    rw [toSolidTorus_eq_iff hζ hn hr, ← hfib]
    exact Subtype.ext_iff
  exact ⟨hg.homeomorphOfKerEq hΦ key, fun x hx => hg.homeomorphOfKerEq_apply hΦ key ⟨x, hx⟩⟩

/-- The image of the piece `‖z‖ ≤ ‖w‖` of the unit sphere of `ℂ²` in a cyclic quotient is a solid
torus. Here `f` is a quotient map whose fibres are the orbits of `(z, w) ↦ (ζ z, ζ ^ m w)`, with
`ζ` a primitive `n`-th root of unity, `n ≥ 1`, and `m` coprime to `n`.
The homeomorphism onto `closedBall (0 : ℂ) 1 × Circle` can be chosen so that the disc coordinate
of the image of `(z, w)` has norm `√2 ‖z‖`. -/
theorem exists_homeomorph_solidTorus (hf : IsQuotientMap f) (hζ : IsPrimitiveRoot ζ n)
    (hn : n ≠ 0) (hm : IsCoprime (n : ℤ) m)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1) :
    ∃ e : f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖} ≃ₜ
        closedBall (0 : ℂ) 1 × Circle,
      ∀ (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
        (hx : ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖),
        ‖((e ⟨f x, mem_image_of_mem f hx⟩).1 : ℂ)‖ =
          √2 * ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ := by
  obtain ⟨a, r, har⟩ := hm
  have hr : m * r ≡ 1 [ZMOD n] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨a, by linarith⟩
  obtain ⟨e, he⟩ := exists_homeomorph_solidTorus_apply hf hζ hn hr hfib
  exact ⟨e, fun x hx => by rw [he x hx, norm_toSolidTorus_fst]⟩

/-- The image of the piece `‖w‖ ≤ ‖z‖` of the unit sphere of `ℂ²` in a cyclic quotient is a solid
torus, by an explicit map, under the hypotheses of `exists_homeomorph_solidTorus_apply`. There is
a homeomorphism onto `closedBall (0 : ℂ) 1 × Circle` that sends the image of `(z, w)` to
`(√2 w v ^ (-m), v ^ n)`, where `v = z / ‖z‖`. -/
theorem exists_homeomorph_solidTorus_swap_apply (hf : IsQuotientMap f)
    (hζ : IsPrimitiveRoot ζ n) (hn : n ≠ 0) {r : ℤ} (hr : m * r ≡ 1 [ZMOD n])
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1) :
    ∃ e : f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖} ≃ₜ
        closedBall (0 : ℂ) 1 × Circle,
      ∀ (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
        (hx : ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖),
        e ⟨f x, mem_image_of_mem f hx⟩ = toSolidTorus n m ⟨swap x, hx⟩ := by
  obtain ⟨a, ha⟩ := Int.modEq_iff_dvd.mp hr
  have hm : IsCoprime (n : ℤ) m := ⟨a, r, by linarith⟩
  have hζm : IsPrimitiveRoot (ζ ^ m) n :=
    hζ.zpow_of_gcd_eq_one m (Int.isCoprime_iff_gcd_eq_one.mp hm.symm)
  have hr' : r * m ≡ 1 [ZMOD n] := by rwa [mul_comm]
  obtain ⟨e, he⟩ := exists_homeomorph_solidTorus_apply (hf.comp swap.isQuotientMap) hζm hn hr'
    (comp_swap_eq_iff hζ.pow_eq_one hr hfib)
  have hset : f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖} =
      (f ∘ swap) '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤
        ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖} := by
    ext P
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨swap x, hx, by rw [Function.comp_apply, swap_swap]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨swap x, hx, rfl⟩
  refine ⟨(Homeomorph.setCongr hset).trans e, fun x hx => ?_⟩
  rw [← he (swap x) hx, Homeomorph.trans_apply]
  congr 1
  apply Subtype.ext
  change f x = f (swap (swap x))
  rw [swap_swap]

/-- The image of the piece `‖w‖ ≤ ‖z‖` of the unit sphere of `ℂ²` in a cyclic quotient is a solid
torus, under the hypotheses of `exists_homeomorph_solidTorus`. The homeomorphism onto
`closedBall (0 : ℂ) 1 × Circle` can be chosen so that the disc coordinate of the image of
`(z, w)` has norm `√2 ‖w‖`. -/
theorem exists_homeomorph_solidTorus_swap (hf : IsQuotientMap f) (hζ : IsPrimitiveRoot ζ n)
    (hn : n ≠ 0) (hm : IsCoprime (n : ℤ) m)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1) :
    ∃ e : f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖} ≃ₜ
        closedBall (0 : ℂ) 1 × Circle,
      ∀ (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
        (hx : ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖),
        ‖((e ⟨f x, mem_image_of_mem f hx⟩).1 : ℂ)‖ =
          √2 * ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ := by
  obtain ⟨a, r, har⟩ := hm
  have hr : m * r ≡ 1 [ZMOD n] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨a, by linarith⟩
  obtain ⟨e, he⟩ := exists_homeomorph_solidTorus_swap_apply hf hζ hn hr hfib
  exact ⟨e, fun x hx => by rw [he x hx, norm_toSolidTorus_fst, swap_zero]⟩

/-- In a cyclic quotient of the unit sphere of `ℂ²`, the image of the piece `‖z‖ ≤ ‖w‖` is a
solid torus whose boundary torus consists of its points lying in the image of the other piece
`‖w‖ ≤ ‖z‖`. Hypotheses as in `exists_homeomorph_solidTorus`. -/
theorem exists_homeomorph_solidTorus_frontier (hf : IsQuotientMap f)
    (hζ : IsPrimitiveRoot ζ n) (hn : n ≠ 0) (hm : IsCoprime (n : ℤ) m)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1) :
    ∃ e : f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖} ≃ₜ
        closedBall (0 : ℂ) 1 × Circle,
      ∀ P : f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖},
        (P : X) ∈ f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤
          ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖} ↔ ‖((e P).1 : ℂ)‖ = 1 := by
  obtain ⟨e, he⟩ := exists_homeomorph_solidTorus hf hζ hn hm hfib
  refine ⟨e, ?_⟩
  rintro ⟨_, x, hx, rfl⟩
  rw [he x hx, sqrt_two_mul_norm_eq_one_iff, mem_image_setOf_norm_le_iff hfib]
  exact ⟨fun h => le_antisymm hx h, fun h => h.ge⟩

/-- In a cyclic quotient of the unit sphere of `ℂ²`, the image of the piece `‖w‖ ≤ ‖z‖` is a
solid torus whose boundary torus consists of its points lying in the image of the other piece
`‖z‖ ≤ ‖w‖`. Hypotheses as in `exists_homeomorph_solidTorus`. -/
theorem exists_homeomorph_solidTorus_swap_frontier (hf : IsQuotientMap f)
    (hζ : IsPrimitiveRoot ζ n) (hn : n ≠ 0) (hm : IsCoprime (n : ℤ) m)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1) :
    ∃ e : f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖} ≃ₜ
        closedBall (0 : ℂ) 1 × Circle,
      ∀ P : f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖},
        (P : X) ∈ f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤
          ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖} ↔ ‖((e P).1 : ℂ)‖ = 1 := by
  obtain ⟨e, he⟩ := exists_homeomorph_solidTorus_swap hf hζ hn hm hfib
  refine ⟨e, ?_⟩
  rintro ⟨_, x, hx, rfl⟩
  have h1 : √2 * ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ = 1 ↔
      ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ = ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ := by
    have h := sqrt_two_mul_norm_eq_one_iff (swap x)
    rwa [swap_zero, swap_one] at h
  have h2 : f x ∈ f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤
      ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖} ↔
      ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ := by
    constructor
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨h0, h1⟩ := norm_eq_of_cyclic hfib hyx
      rw [h0, h1]
      exact hy
    · exact fun h => ⟨x, h, rfl⟩
  rw [he x hx, h1, h2]
  exact ⟨fun h => le_antisymm hx h, fun h => h.ge⟩

/-- In a cyclic quotient of the unit sphere of `ℂ²`, the image of the circle `z = 0` is a core
circle of the solid torus formed by the image of the piece `‖z‖ ≤ ‖w‖`: some homeomorphism of
this image onto `closedBall (0 : ℂ) 1 × Circle` carries it onto the circle `{0} × Circle`.
Hypotheses as in `exists_homeomorph_solidTorus`. -/
theorem exists_homeomorph_solidTorus_core (hf : IsQuotientMap f)
    (hζ : IsPrimitiveRoot ζ n) (hn : n ≠ 0) (hm : IsCoprime (n : ℤ) m)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1) :
    ∃ e : f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖} ≃ₜ
        closedBall (0 : ℂ) 1 × Circle,
      f '' {x | (x : EuclideanSpace ℂ (Fin 2)) 0 = 0} =
        Subtype.val '' (e ⁻¹' {p | (p.1 : ℂ) = 0}) := by
  obtain ⟨e, he⟩ := exists_homeomorph_solidTorus hf hζ hn hm hfib
  have h2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  refine ⟨e, ?_⟩
  ext P
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx0 : (x : EuclideanSpace ℂ (Fin 2)) 0 = 0 := hx
    have hle : ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ := by
      rw [hx0, norm_zero]
      exact norm_nonneg _
    refine ⟨⟨f x, mem_image_of_mem f hle⟩, ?_, rfl⟩
    have h := he x hle
    rw [hx0, norm_zero, mul_zero, norm_eq_zero] at h
    exact h
  · rintro ⟨⟨_, x, hx, rfl⟩, hP, rfl⟩
    have h := he x hx
    have hP' : ((e ⟨f x, mem_image_of_mem f hx⟩).1 : ℂ) = 0 := hP
    rw [hP', norm_zero] at h
    refine ⟨x, ?_, rfl⟩
    have h3 : ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ = 0 := by
      rcases mul_eq_zero.mp h.symm with h4 | h4
      · exact absurd h4 h2
      · exact h4
    exact norm_eq_zero.mp h3

end

end Manifold3.ComplexSphere
