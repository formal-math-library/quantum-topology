/-
The two rulings of the affine quadric in coordinates, and their inverse.
-/
import Canon.Lemmas.Manifold3.Quadric.CollarSet

/-!
# The two rulings of the quadric in coordinates

A point `(a, b)` of the quadric `a ⬝ b = 0`, `|a|² - |b|² = 1` of `ℝ³ × ℝ³` determines the two
unit vectors `(± a - a × b) / |a|²`, the directions of the two lines of the complex quadric
`z ⬝ z = 1` through `a + i b`. This file writes the two maps and their common inverse
`(x, y) ↦ ((x - y) / (1 - x ⬝ y), (x × y) / (1 - x ⬝ y))` in coordinates and proves the
algebraic identities between them.

## Main results

* `Manifold3.Quadric.rulingFst`, `Manifold3.Quadric.rulingSnd`: the two unit vectors of a pair.
* `Manifold3.Quadric.rulingInv`: the inverse pair of two vectors.
* `Manifold3.Quadric.rulingInv_rulingFst_rulingSnd`: `rulingInv` is a left inverse on the region.
* `Manifold3.Quadric.rulingInv_mem_region`, `Manifold3.Quadric.rulingFst_rulingInv`,
  `Manifold3.Quadric.rulingSnd_rulingInv`: it is a right inverse near the antidiagonal.
-/

open Metric

noncomputable section

namespace Manifold3

namespace Quadric

/-! ### The two unit vectors of a point of the quadric -/

/-- The first ruling in coordinates: the vector `(a - a × b) / |a|²` of a pair `(a, b)`. -/
def rulingFst (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[(p.1 0 - (p.1 1 * p.2 2 - p.1 2 * p.2 1)) / (p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2),
    (p.1 1 - (p.1 2 * p.2 0 - p.1 0 * p.2 2)) / (p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2),
    (p.1 2 - (p.1 0 * p.2 1 - p.1 1 * p.2 0)) / (p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2)]

/-- The second ruling in coordinates: the vector `(-a - a × b) / |a|²` of a pair `(a, b)`. -/
def rulingSnd (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[(-p.1 0 - (p.1 1 * p.2 2 - p.1 2 * p.2 1)) / (p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2),
    (-p.1 1 - (p.1 2 * p.2 0 - p.1 0 * p.2 2)) / (p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2),
    (-p.1 2 - (p.1 0 * p.2 1 - p.1 1 * p.2 0)) / (p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2)]

/-- A vector of `ℝ³` whose coordinates have square sum one lies on the unit sphere. -/
theorem mem_sphere_of_sq_add {v : EuclideanSpace ℝ (Fin 3)}
    (h : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) : v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have h1 : ‖v‖ ^ 2 = 1 := by rw [norm_sq_eq_sum, h]
  nlinarith [norm_nonneg v]

/-- The coordinates of a point of the unit sphere have square sum one. -/
theorem sq_add_of_mem_sphere (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (v : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (v : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
      (v : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
  rw [← norm_sq_eq_sum, norm_eq_of_mem_sphere v, one_pow]

/-- The square norm of the first vector of a point of the region is not zero. -/
theorem sq_add_ne_zero {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ region) : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 ≠ 0 := by
  obtain ⟨-, h2, -⟩ := hp
  nlinarith [sq_nonneg (p.2 0), sq_nonneg (p.2 1), sq_nonneg (p.2 2)]

/-- The first ruling takes the region to the unit sphere. -/
theorem rulingFst_mem_sphere {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ region) : rulingFst p ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have hn := sq_add_ne_zero hp
  obtain ⟨h1, h2, -⟩ := hp
  apply mem_sphere_of_sq_add
  change ((p.1 0 - (p.1 1 * p.2 2 - p.1 2 * p.2 1)) / (p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2)) ^ 2 +
    ((p.1 1 - (p.1 2 * p.2 0 - p.1 0 * p.2 2)) / (p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2)) ^ 2 +
    ((p.1 2 - (p.1 0 * p.2 1 - p.1 1 * p.2 0)) / (p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2)) ^ 2 = 1
  rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hn)]
  linear_combination (-(p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2)) * h2 -
    (p.1 0 * p.2 0 + p.1 1 * p.2 1 + p.1 2 * p.2 2) * h1

/-- The second ruling takes the region to the unit sphere. -/
theorem rulingSnd_mem_sphere {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ region) : rulingSnd p ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have hn := sq_add_ne_zero hp
  obtain ⟨h1, h2, -⟩ := hp
  apply mem_sphere_of_sq_add
  change ((-p.1 0 - (p.1 1 * p.2 2 - p.1 2 * p.2 1)) / (p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2)) ^ 2 +
    ((-p.1 1 - (p.1 2 * p.2 0 - p.1 0 * p.2 2)) / (p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2)) ^ 2 +
    ((-p.1 2 - (p.1 0 * p.2 1 - p.1 1 * p.2 0)) / (p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2)) ^ 2 = 1
  rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hn)]
  linear_combination (-(p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2)) * h2 -
    (p.1 0 * p.2 0 + p.1 1 * p.2 1 + p.1 2 * p.2 2) * h1

/-- The coordinates of the first ruling. -/
theorem rulingFst_apply (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rulingFst p 0 =
        (p.1 0 - (p.1 1 * p.2 2 - p.1 2 * p.2 1)) / (p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2) ∧
      rulingFst p 1 =
        (p.1 1 - (p.1 2 * p.2 0 - p.1 0 * p.2 2)) / (p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2) ∧
      rulingFst p 2 =
        (p.1 2 - (p.1 0 * p.2 1 - p.1 1 * p.2 0)) / (p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2) :=
  ⟨rfl, rfl, rfl⟩

/-- The coordinates of the second ruling. -/
theorem rulingSnd_apply (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rulingSnd p 0 =
        (-p.1 0 - (p.1 1 * p.2 2 - p.1 2 * p.2 1)) / (p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2) ∧
      rulingSnd p 1 =
        (-p.1 1 - (p.1 2 * p.2 0 - p.1 0 * p.2 2)) / (p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2) ∧
      rulingSnd p 2 =
        (-p.1 2 - (p.1 0 * p.2 1 - p.1 1 * p.2 0)) / (p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2) :=
  ⟨rfl, rfl, rfl⟩

/-! ### The inverse of the rulings -/

/-- The pair `((x - y) / (1 - x ⬝ y), (x × y) / (1 - x ⬝ y))` of two vectors of `ℝ³`: for unit
vectors with `x ≠ y` the point of the quadric whose two rulings are `x` and `y`. -/
def rulingInv (x y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (!₂[(x 0 - y 0) / (1 - (x 0 * y 0 + x 1 * y 1 + x 2 * y 2)),
      (x 1 - y 1) / (1 - (x 0 * y 0 + x 1 * y 1 + x 2 * y 2)),
      (x 2 - y 2) / (1 - (x 0 * y 0 + x 1 * y 1 + x 2 * y 2))],
    !₂[(x 1 * y 2 - x 2 * y 1) / (1 - (x 0 * y 0 + x 1 * y 1 + x 2 * y 2)),
      (x 2 * y 0 - x 0 * y 2) / (1 - (x 0 * y 0 + x 1 * y 1 + x 2 * y 2)),
      (x 0 * y 1 - x 1 * y 0) / (1 - (x 0 * y 0 + x 1 * y 1 + x 2 * y 2))])

/-- The coordinates of the first vector of `rulingInv x y`. -/
theorem rulingInv_fst_apply (x y : EuclideanSpace ℝ (Fin 3)) :
    (rulingInv x y).1 0 = (x 0 - y 0) / (1 - (x 0 * y 0 + x 1 * y 1 + x 2 * y 2)) ∧
      (rulingInv x y).1 1 = (x 1 - y 1) / (1 - (x 0 * y 0 + x 1 * y 1 + x 2 * y 2)) ∧
      (rulingInv x y).1 2 = (x 2 - y 2) / (1 - (x 0 * y 0 + x 1 * y 1 + x 2 * y 2)) :=
  ⟨rfl, rfl, rfl⟩

/-- The coordinates of the second vector of `rulingInv x y`. -/
theorem rulingInv_snd_apply (x y : EuclideanSpace ℝ (Fin 3)) :
    (rulingInv x y).2 0 =
        (x 1 * y 2 - x 2 * y 1) / (1 - (x 0 * y 0 + x 1 * y 1 + x 2 * y 2)) ∧
      (rulingInv x y).2 1 =
        (x 2 * y 0 - x 0 * y 2) / (1 - (x 0 * y 0 + x 1 * y 1 + x 2 * y 2)) ∧
      (rulingInv x y).2 2 =
        (x 0 * y 1 - x 1 * y 0) / (1 - (x 0 * y 0 + x 1 * y 1 + x 2 * y 2)) :=
  ⟨rfl, rfl, rfl⟩

/-- For a point of the region, one minus the scalar product of its two rulings is `2 / |a|²`. -/
theorem one_sub_rulingFst_mul_rulingSnd {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ region) :
    1 - (rulingFst p 0 * rulingSnd p 0 + rulingFst p 1 * rulingSnd p 1 +
        rulingFst p 2 * rulingSnd p 2) = 2 / (p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2) := by
  have hn := sq_add_ne_zero hp
  obtain ⟨h1, h2, -⟩ := hp
  rw [(rulingFst_apply p).1, (rulingFst_apply p).2.1, (rulingFst_apply p).2.2,
    (rulingSnd_apply p).1, (rulingSnd_apply p).2.1, (rulingSnd_apply p).2.2,
    div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, ← add_div, ← add_div,
    one_sub_div (mul_ne_zero hn hn), div_eq_div_iff (mul_ne_zero hn hn) hn]
  linear_combination ((p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2) ^ 2) * h2 +
    (p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2) * (p.1 0 * p.2 0 + p.1 1 * p.2 1 + p.1 2 * p.2 2) * h1

/-- A coordinate of the difference of the two rulings, divided by `2 / |a|²`. -/
theorem ruling_sub_div {a c n : ℝ} (hn : n ≠ 0) : ((a - c) / n - (-a - c) / n) / (2 / n) = a := by
  field_simp
  ring

/-- A coordinate of the vector product of the two rulings, divided by `2 / |a|²`: for vectors
`a ⟂ b` with `n = |a|²`, this is a coordinate of `b`. -/
theorem ruling_cross_div {a0 a1 a2 b0 b1 b2 n : ℝ} (hN : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = n)
    (h1 : a0 * b0 + a1 * b1 + a2 * b2 = 0) (hn : n ≠ 0) :
    ((a1 - (a2 * b0 - a0 * b2)) / n * ((-a2 - (a0 * b1 - a1 * b0)) / n) -
        (a2 - (a0 * b1 - a1 * b0)) / n * ((-a1 - (a2 * b0 - a0 * b2)) / n)) / (2 / n) = b0 := by
  rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, div_div_div_eq,
    div_eq_iff (mul_ne_zero (mul_ne_zero hn hn) two_ne_zero)]
  linear_combination (-2 * a0 * n) * h1 + (2 * n * b0) * hN

/-- The rulings determine the point of the region: `rulingInv` is a left inverse. -/
theorem rulingInv_rulingFst_rulingSnd {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ region) : rulingInv (rulingFst p) (rulingSnd p) = p := by
  have hn := sq_add_ne_zero hp
  have hs := one_sub_rulingFst_mul_rulingSnd hp
  obtain ⟨h1, h2, -⟩ := hp
  refine Prod.ext (ext_three ?_ ?_ ?_) (ext_three ?_ ?_ ?_)
  · rw [(rulingInv_fst_apply _ _).1, hs, (rulingFst_apply p).1, (rulingSnd_apply p).1]
    exact ruling_sub_div hn
  · rw [(rulingInv_fst_apply _ _).2.1, hs, (rulingFst_apply p).2.1, (rulingSnd_apply p).2.1]
    exact ruling_sub_div hn
  · rw [(rulingInv_fst_apply _ _).2.2, hs, (rulingFst_apply p).2.2, (rulingSnd_apply p).2.2]
    exact ruling_sub_div hn
  · rw [(rulingInv_snd_apply _ _).1, hs, (rulingFst_apply p).2.1, (rulingFst_apply p).2.2,
      (rulingSnd_apply p).2.1, (rulingSnd_apply p).2.2]
    exact ruling_cross_div rfl h1 hn
  · rw [(rulingInv_snd_apply _ _).2.1, hs, (rulingFst_apply p).1, (rulingFst_apply p).2.2,
      (rulingSnd_apply p).1, (rulingSnd_apply p).2.2]
    exact ruling_cross_div (a0 := p.1 1) (a1 := p.1 2) (a2 := p.1 0) (by ring) (by linarith) hn
  · rw [(rulingInv_snd_apply _ _).2.2, hs, (rulingFst_apply p).1, (rulingFst_apply p).2.1,
      (rulingSnd_apply p).1, (rulingSnd_apply p).2.1]
    exact ruling_cross_div (a0 := p.1 2) (a1 := p.1 0) (a2 := p.1 1) (by ring) (by linarith) hn

/-- The scalar product of `(x - y) / s` and `(x × y) / s` vanishes. -/
theorem inv_dot_eq_zero (x0 x1 x2 y0 y1 y2 s : ℝ) :
    (x0 - y0) / s * ((x1 * y2 - x2 * y1) / s) + (x1 - y1) / s * ((x2 * y0 - x0 * y2) / s) +
      (x2 - y2) / s * ((x0 * y1 - x1 * y0) / s) = 0 := by
  have h : (x0 - y0) * (x1 * y2 - x2 * y1) + (x1 - y1) * (x2 * y0 - x0 * y2) +
      (x2 - y2) * (x0 * y1 - x1 * y0) = 0 := by ring
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, ← add_div, ← add_div, h, zero_div]

/-- The square norm of `(x - y) / (1 - t)` for unit vectors with scalar product `t`. -/
theorem inv_sq_fst {x0 x1 x2 y0 y1 y2 t : ℝ} (hx : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = 1)
    (hy : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 = 1) (ht : x0 * y0 + x1 * y1 + x2 * y2 = t) (hs : 1 - t ≠ 0) :
    ((x0 - y0) / (1 - t)) ^ 2 + ((x1 - y1) / (1 - t)) ^ 2 + ((x2 - y2) / (1 - t)) ^ 2 =
      2 / (1 - t) := by
  rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, div_eq_div_iff (pow_ne_zero 2 hs) hs]
  linear_combination (1 - t) * hx + (1 - t) * hy - 2 * (1 - t) * ht

/-- The square norm of `(x × y) / (1 - t)` for unit vectors with scalar product `t`. -/
theorem inv_sq_snd {x0 x1 x2 y0 y1 y2 t : ℝ} (hx : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = 1)
    (hy : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 = 1) (ht : x0 * y0 + x1 * y1 + x2 * y2 = t) (hs : 1 - t ≠ 0) :
    ((x1 * y2 - x2 * y1) / (1 - t)) ^ 2 + ((x2 * y0 - x0 * y2) / (1 - t)) ^ 2 +
      ((x0 * y1 - x1 * y0) / (1 - t)) ^ 2 = (1 + t) / (1 - t) := by
  rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, div_eq_div_iff (pow_ne_zero 2 hs) hs]
  linear_combination (1 - t) * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) * hx + (1 - t) * hy -
    (1 - t) * (x0 * y0 + x1 * y1 + x2 * y2 + t) * ht

/-- A coordinate of `a - a × b` for `a = (x - y) / (1 - t)`, `b = (x × y) / (1 - t)`. -/
theorem inv_num_fst {x0 x1 x2 y0 y1 y2 t : ℝ} (hx : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = 1)
    (hy : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 = 1) (ht : x0 * y0 + x1 * y1 + x2 * y2 = t) (hs : 1 - t ≠ 0) :
    (x0 - y0) / (1 - t) - ((x1 - y1) / (1 - t) * ((x0 * y1 - x1 * y0) / (1 - t)) -
      (x2 - y2) / (1 - t) * ((x2 * y0 - x0 * y2) / (1 - t))) = 2 * x0 / (1 - t) := by
  rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, div_sub_div _ _ hs (mul_ne_zero hs hs),
    div_eq_div_iff (mul_ne_zero hs (mul_ne_zero hs hs)) hs]
  linear_combination ((1 - t) ^ 2 * y0) * hx + ((1 - t) ^ 2 * x0) * hy -
    ((1 - t) ^ 2 * (x0 + y0)) * ht

/-- A coordinate of `-a - a × b` for `a = (x - y) / (1 - t)`, `b = (x × y) / (1 - t)`. -/
theorem inv_num_snd {x0 x1 x2 y0 y1 y2 t : ℝ} (hx : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = 1)
    (hy : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 = 1) (ht : x0 * y0 + x1 * y1 + x2 * y2 = t) (hs : 1 - t ≠ 0) :
    -((x0 - y0) / (1 - t)) - ((x1 - y1) / (1 - t) * ((x0 * y1 - x1 * y0) / (1 - t)) -
      (x2 - y2) / (1 - t) * ((x2 * y0 - x0 * y2) / (1 - t))) = 2 * y0 / (1 - t) := by
  rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, ← neg_div,
    div_sub_div _ _ hs (mul_ne_zero hs hs),
    div_eq_div_iff (mul_ne_zero hs (mul_ne_zero hs hs)) hs]
  linear_combination ((1 - t) ^ 2 * y0) * hx + ((1 - t) ^ 2 * x0) * hy -
    ((1 - t) ^ 2 * (x0 + y0)) * ht

/-- The pair `rulingInv x y` of two unit vectors with scalar product less than `-15/17` lies in
the region `|b| < 1/4` of the quadric. -/
theorem rulingInv_mem_region {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) (hy : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1)
    (ht : x 0 * y 0 + x 1 * y 1 + x 2 * y 2 < -(15 / 17)) : rulingInv x y ∈ region := by
  have hpos : 0 < 1 - (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [(rulingInv_fst_apply x y).1, (rulingInv_fst_apply x y).2.1, (rulingInv_fst_apply x y).2.2,
      (rulingInv_snd_apply x y).1, (rulingInv_snd_apply x y).2.1, (rulingInv_snd_apply x y).2.2]
    exact inv_dot_eq_zero _ _ _ _ _ _ _
  · rw [(rulingInv_fst_apply x y).1, (rulingInv_fst_apply x y).2.1, (rulingInv_fst_apply x y).2.2,
      (rulingInv_snd_apply x y).1, (rulingInv_snd_apply x y).2.1, (rulingInv_snd_apply x y).2.2,
      inv_sq_fst hx hy rfl hpos.ne', inv_sq_snd hx hy rfl hpos.ne']
    field_simp
    ring
  · rw [(rulingInv_snd_apply x y).1, (rulingInv_snd_apply x y).2.1, (rulingInv_snd_apply x y).2.2,
      inv_sq_snd hx hy rfl hpos.ne', div_lt_iff₀ hpos]
    linarith

/-- The first ruling of `rulingInv x y` is `x`, for unit vectors `x ≠ y`. -/
theorem rulingFst_rulingInv {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) (hy : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1)
    (hs : 1 - (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) ≠ 0) : rulingFst (rulingInv x y) = x := by
  have hd := inv_sq_fst hx hy rfl hs
  have key : ∀ u : ℝ, 2 * u / (1 - (x 0 * y 0 + x 1 * y 1 + x 2 * y 2)) /
      (2 / (1 - (x 0 * y 0 + x 1 * y 1 + x 2 * y 2))) = u := fun u => by
    field_simp
  refine ext_three ?_ ?_ ?_
  · rw [(rulingFst_apply _).1, (rulingInv_fst_apply x y).1, (rulingInv_fst_apply x y).2.1,
      (rulingInv_fst_apply x y).2.2, (rulingInv_snd_apply x y).2.1,
      (rulingInv_snd_apply x y).2.2, hd, inv_num_fst hx hy rfl hs]
    exact key _
  · rw [(rulingFst_apply _).2.1, (rulingInv_fst_apply x y).1, (rulingInv_fst_apply x y).2.1,
      (rulingInv_fst_apply x y).2.2, (rulingInv_snd_apply x y).1,
      (rulingInv_snd_apply x y).2.2, hd,
      inv_num_fst (x0 := x 1) (x1 := x 2) (x2 := x 0) (y0 := y 1) (y1 := y 2) (y2 := y 0)
        (by linarith) (by linarith) (by ring) hs]
    exact key _
  · rw [(rulingFst_apply _).2.2, (rulingInv_fst_apply x y).1, (rulingInv_fst_apply x y).2.1,
      (rulingInv_fst_apply x y).2.2, (rulingInv_snd_apply x y).1,
      (rulingInv_snd_apply x y).2.1, hd,
      inv_num_fst (x0 := x 2) (x1 := x 0) (x2 := x 1) (y0 := y 2) (y1 := y 0) (y2 := y 1)
        (by linarith) (by linarith) (by ring) hs]
    exact key _

/-- The second ruling of `rulingInv x y` is `y`, for unit vectors `x ≠ y`. -/
theorem rulingSnd_rulingInv {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) (hy : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1)
    (hs : 1 - (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) ≠ 0) : rulingSnd (rulingInv x y) = y := by
  have hd := inv_sq_fst hx hy rfl hs
  have key : ∀ u : ℝ, 2 * u / (1 - (x 0 * y 0 + x 1 * y 1 + x 2 * y 2)) /
      (2 / (1 - (x 0 * y 0 + x 1 * y 1 + x 2 * y 2))) = u := fun u => by
    field_simp
  refine ext_three ?_ ?_ ?_
  · rw [(rulingSnd_apply _).1, (rulingInv_fst_apply x y).1, (rulingInv_fst_apply x y).2.1,
      (rulingInv_fst_apply x y).2.2, (rulingInv_snd_apply x y).2.1,
      (rulingInv_snd_apply x y).2.2, hd, inv_num_snd hx hy rfl hs]
    exact key _
  · rw [(rulingSnd_apply _).2.1, (rulingInv_fst_apply x y).1, (rulingInv_fst_apply x y).2.1,
      (rulingInv_fst_apply x y).2.2, (rulingInv_snd_apply x y).1,
      (rulingInv_snd_apply x y).2.2, hd,
      inv_num_snd (x0 := x 1) (x1 := x 2) (x2 := x 0) (y0 := y 1) (y1 := y 2) (y2 := y 0)
        (by linarith) (by linarith) (by ring) hs]
    exact key _
  · rw [(rulingSnd_apply _).2.2, (rulingInv_fst_apply x y).1, (rulingInv_fst_apply x y).2.1,
      (rulingInv_fst_apply x y).2.2, (rulingInv_snd_apply x y).1,
      (rulingInv_snd_apply x y).2.1, hd,
      inv_num_snd (x0 := x 2) (x1 := x 0) (x2 := x 1) (y0 := y 2) (y1 := y 0) (y2 := y 1)
        (by linarith) (by linarith) (by ring) hs]
    exact key _

end Quadric

end Manifold3
