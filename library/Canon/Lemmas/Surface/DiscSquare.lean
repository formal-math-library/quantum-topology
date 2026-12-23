/-
The closed square and the closed disc: an explicit homeomorphism, smooth with positive Jacobian.
-/
import Canon.Lemmas.Surface.DiscTriangle
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# The real analysis behind the triangulated disc with four marked points

The square with vertices `(0, -1)`, `(1, 0)`, `(0, 1)`, `(-1, 0)`, inscribed in the unit circle,
is the set of points `(a, b)` with `(a + b) ^ 2 ≤ 1` and `(a - b) ^ 2 ≤ 1`.  The map
`(a, b) ↦ (a, b) / √(den a b)`, where `den a b = 1 - (a ^ 2 + b ^ 2) + (a ^ 2 - b ^ 2) ^ 2`,
pushes it onto the closed unit disc: it fixes the four vertices, sends the four sides to the
four arcs of the circle between them, and is a bijection with inverse
`(x, y) ↦ scale x y • (x, y)`.  It is given by one formula, smooth wherever the denominator is
positive, and its Jacobian determinant is `(1 - (a ^ 2 - b ^ 2) ^ 2) / den a b ^ 2`, positive
away from the vertices.

## Main definitions and statements

* `Surface.DiscSquare.den`, `discX`, `discY`: the denominator and the two coordinates of the map.
* `Surface.DiscSquare.sq_add_sq_le`, `sq_add_sq_eq_one_iff`: the square goes into the closed
  disc, and exactly its boundary goes to the circle.
* `Surface.DiscSquare.discX_neg_swap`, `discY_neg_swap`: the map commutes with the quarter turn
  `(a, b) ↦ (-b, a)`.
* `Surface.DiscSquare.scale`, `scale_mul_discX`, `scale_mul_discY`, `discX_scale`,
  `discY_scale`, `scale_add_sq_le`, `scale_sub_sq_le`: the inverse map.
* `Surface.DiscSquare.planeMap`, `contDiffAt_planeMap`, `det_fderiv_planeMap_pos`: the map
  composed with an affine chart of the plane is smooth, and orientation preserving when the
  chart is.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Surface.DiscSquare

/-! ### The map from the square to the disc -/

/-- The denominator of the map from the square to the disc. -/
def den (a b : ℝ) : ℝ := 1 - (a ^ 2 + b ^ 2) + (a ^ 2 - b ^ 2) ^ 2

/-- The denominator in terms of the two diagonal coordinates `a + b` and `a - b`. -/
theorem den_eq (a b : ℝ) :
    den a b = (1 - (a + b) ^ 2) * (1 - (a - b) ^ 2) / 2 + ((a + b) * (a - b)) ^ 2 / 2 + 1 / 2 := by
  unfold den
  ring

/-- The denominator is at least one half on the square. -/
theorem half_le_den {a b : ℝ} (h1 : (a + b) ^ 2 ≤ 1) (h2 : (a - b) ^ 2 ≤ 1) : 1 / 2 ≤ den a b := by
  rw [den_eq]
  have h3 : 0 ≤ (1 - (a + b) ^ 2) * (1 - (a - b) ^ 2) :=
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)
  have h4 : 0 ≤ ((a + b) * (a - b)) ^ 2 := sq_nonneg _
  linarith

/-- The denominator is positive on the square. -/
theorem den_pos {a b : ℝ} (h1 : (a + b) ^ 2 ≤ 1) (h2 : (a - b) ^ 2 ≤ 1) : 0 < den a b :=
  lt_of_lt_of_le (by norm_num) (half_le_den h1 h2)

/-- The denominator exceeds the square of the norm by the product of the distances to the four
sides of the square. -/
theorem den_sub (a b : ℝ) :
    den a b - (a ^ 2 + b ^ 2) = (1 - (a + b) ^ 2) * (1 - (a - b) ^ 2) := by
  unfold den
  ring

/-- The first coordinate of the image in the disc of the point `(a, b)` of the square. -/
def discX (a b : ℝ) : ℝ := a / √(den a b)

/-- The second coordinate of the image in the disc of the point `(a, b)` of the square. -/
def discY (a b : ℝ) : ℝ := b / √(den a b)

/-- The denominator does not change under the quarter turn `(a, b) ↦ (-b, a)` of the square. -/
theorem den_neg_swap (a b : ℝ) : den (-b) a = den a b := by
  unfold den
  ring

/-- The map to the disc commutes with the quarter turn: first coordinate. -/
theorem discX_neg_swap (a b : ℝ) : discX (-b) a = -discY a b := by
  rw [discX, discY, den_neg_swap, neg_div]

/-- The map to the disc commutes with the quarter turn: second coordinate. -/
theorem discY_neg_swap (a b : ℝ) : discY (-b) a = discX a b := by
  rw [discX, discY, den_neg_swap]

/-- The square of the norm of the image of a point. -/
theorem sq_add_sq {a b : ℝ} (h : 0 < den a b) :
    discX a b ^ 2 + discY a b ^ 2 = (a ^ 2 + b ^ 2) / den a b := by
  rw [discX, discY, div_pow, div_pow, Real.sq_sqrt h.le]
  ring

/-- The square goes into the closed unit disc. -/
theorem sq_add_sq_le {a b : ℝ} (h1 : (a + b) ^ 2 ≤ 1) (h2 : (a - b) ^ 2 ≤ 1) :
    discX a b ^ 2 + discY a b ^ 2 ≤ 1 := by
  have h := den_pos h1 h2
  rw [sq_add_sq h, div_le_one h]
  have h3 := den_sub a b
  have h4 : 0 ≤ (1 - (a + b) ^ 2) * (1 - (a - b) ^ 2) :=
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)
  linarith

/-- Exactly the four sides of the square go to the unit circle. -/
theorem sq_add_sq_eq_one_iff {a b : ℝ} (h1 : (a + b) ^ 2 ≤ 1) (h2 : (a - b) ^ 2 ≤ 1) :
    discX a b ^ 2 + discY a b ^ 2 = 1 ↔ (a + b) ^ 2 = 1 ∨ (a - b) ^ 2 = 1 := by
  have h := den_pos h1 h2
  rw [sq_add_sq h, div_eq_one_iff_eq h.ne']
  have h3 := den_sub a b
  constructor
  · intro h4
    have h5 : (1 - (a + b) ^ 2) * (1 - (a - b) ^ 2) = 0 := by linarith
    rcases mul_eq_zero.1 h5 with h6 | h6
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (h4 | h4)
    · rw [h4] at h3
      linarith
    · rw [h4] at h3
      linarith

/-! ### The inverse map -/

/-- The factor by which the inverse map multiplies the point `(x, y)` of the disc. -/
def scale (x y : ℝ) : ℝ :=
  √(2 / (1 + (x ^ 2 + y ^ 2) + √((1 + (x ^ 2 + y ^ 2)) ^ 2 - 4 * (x ^ 2 - y ^ 2) ^ 2)))

/-- The quantity under the inner square root is not negative on the disc. -/
theorem radicand_nonneg {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ 1) :
    0 ≤ (1 + (x ^ 2 + y ^ 2)) ^ 2 - 4 * (x ^ 2 - y ^ 2) ^ 2 := by
  have h1 : 0 ≤ (1 - (x ^ 2 + y ^ 2)) * (1 + 3 * (x ^ 2 + y ^ 2)) :=
    mul_nonneg (sub_nonneg.2 h) (by positivity)
  nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg y)]

/-- The denominator of the factor is at least one. -/
theorem one_le_scaleDen (x y : ℝ) :
    1 ≤ 1 + (x ^ 2 + y ^ 2) + √((1 + (x ^ 2 + y ^ 2)) ^ 2 - 4 * (x ^ 2 - y ^ 2) ^ 2) := by
  have h1 := Real.sqrt_nonneg ((1 + (x ^ 2 + y ^ 2)) ^ 2 - 4 * (x ^ 2 - y ^ 2) ^ 2)
  nlinarith [sq_nonneg x, sq_nonneg y]

/-- The factor is positive. -/
theorem scale_pos (x y : ℝ) : 0 < scale x y :=
  Real.sqrt_pos.2 (div_pos two_pos (lt_of_lt_of_le one_pos (one_le_scaleDen x y)))

/-- The square of the factor. -/
theorem scale_sq (x y : ℝ) :
    scale x y ^ 2 =
      2 / (1 + (x ^ 2 + y ^ 2) + √((1 + (x ^ 2 + y ^ 2)) ^ 2 - 4 * (x ^ 2 - y ^ 2) ^ 2)) :=
  Real.sq_sqrt (div_pos two_pos (lt_of_lt_of_le one_pos (one_le_scaleDen x y))).le

/-- The inverse map sends the disc into the square: the first diagonal coordinate. -/
theorem scale_add_sq_le {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ 1) :
    (scale x y * x + scale x y * y) ^ 2 ≤ 1 := by
  have hD := one_le_scaleDen x y
  have hR := radicand_nonneg h
  have h1 : (x ^ 2 + y ^ 2) + 4 * (x * y) - 1 ≤
      √((1 + (x ^ 2 + y ^ 2)) ^ 2 - 4 * (x ^ 2 - y ^ 2) ^ 2) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sq_nonneg (x + y))]
  have h2 : (scale x y * x + scale x y * y) ^ 2 = scale x y ^ 2 * (x + y) ^ 2 := by ring
  rw [h2, scale_sq, div_mul_eq_mul_div, div_le_one (lt_of_lt_of_le one_pos hD)]
  nlinarith

/-- The inverse map sends the disc into the square: the second diagonal coordinate. -/
theorem scale_sub_sq_le {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ 1) :
    (scale x y * x - scale x y * y) ^ 2 ≤ 1 := by
  have hD := one_le_scaleDen x y
  have hR := radicand_nonneg h
  have h1 : (x ^ 2 + y ^ 2) - 4 * (x * y) - 1 ≤
      √((1 + (x ^ 2 + y ^ 2)) ^ 2 - 4 * (x ^ 2 - y ^ 2) ^ 2) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sq_nonneg (x - y))]
  have h2 : (scale x y * x - scale x y * y) ^ 2 = scale x y ^ 2 * (x - y) ^ 2 := by ring
  rw [h2, scale_sq, div_mul_eq_mul_div, div_le_one (lt_of_lt_of_le one_pos hD)]
  nlinarith

/-- The denominator at the image of a point of the disc under the inverse map is the square of
the factor. -/
theorem den_scale {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ 1) :
    den (scale x y * x) (scale x y * y) = scale x y ^ 2 := by
  have hD := one_le_scaleDen x y
  have hR := radicand_nonneg h
  have hs := Real.sq_sqrt hR
  set D := 1 + (x ^ 2 + y ^ 2) + √((1 + (x ^ 2 + y ^ 2)) ^ 2 - 4 * (x ^ 2 - y ^ 2) ^ 2) with hDdef
  have hD0 : D ≠ 0 := (lt_of_lt_of_le one_pos hD).ne'
  have hq : D ^ 2 - 2 * (1 + (x ^ 2 + y ^ 2)) * D + 4 * (x ^ 2 - y ^ 2) ^ 2 = 0 := by
    rw [hDdef]
    nlinarith
  have h1 : den (scale x y * x) (scale x y * y) =
      1 - scale x y ^ 2 * (x ^ 2 + y ^ 2) + (scale x y ^ 2) ^ 2 * (x ^ 2 - y ^ 2) ^ 2 := by
    unfold den
    ring
  rw [h1, scale_sq]
  field_simp
  nlinarith

/-- The map from the square to the disc undoes the inverse map: first coordinate. -/
theorem discX_scale {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ 1) :
    discX (scale x y * x) (scale x y * y) = x := by
  rw [discX, den_scale h, Real.sqrt_sq (scale_pos x y).le]
  exact mul_div_cancel_left₀ x (scale_pos x y).ne'

/-- The map from the square to the disc undoes the inverse map: second coordinate. -/
theorem discY_scale {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ 1) :
    discY (scale x y * x) (scale x y * y) = y := by
  rw [discY, den_scale h, Real.sqrt_sq (scale_pos x y).le]
  exact mul_div_cancel_left₀ y (scale_pos x y).ne'

/-- The factor of the inverse map at the image of a point of the square is the square root of
the denominator. -/
theorem scale_disc {a b : ℝ} (h1 : (a + b) ^ 2 ≤ 1) (h2 : (a - b) ^ 2 ≤ 1) :
    scale (discX a b) (discY a b) = √(den a b) := by
  have hN := den_pos h1 h2
  have hδ : ((a + b) * (a - b)) ^ 2 ≤ 1 := by
    rw [mul_pow]
    exact mul_le_one₀ h1 (sq_nonneg _) h2
  have hx : discX a b ^ 2 - discY a b ^ 2 = (a ^ 2 - b ^ 2) / den a b := by
    rw [discX, discY, div_pow, div_pow, Real.sq_sqrt hN.le]
    ring
  have hrad : (1 + (discX a b ^ 2 + discY a b ^ 2)) ^ 2 - 4 * (discX a b ^ 2 - discY a b ^ 2) ^ 2 =
      ((1 - ((a + b) * (a - b)) ^ 2) / den a b) ^ 2 := by
    rw [sq_add_sq hN, hx]
    field_simp
    unfold den
    ring
  have hsq : √((1 + (discX a b ^ 2 + discY a b ^ 2)) ^ 2 -
      4 * (discX a b ^ 2 - discY a b ^ 2) ^ 2) = (1 - ((a + b) * (a - b)) ^ 2) / den a b := by
    rw [hrad]
    exact Real.sqrt_sq (div_nonneg (sub_nonneg.2 hδ) hN.le)
  have hD : 1 + (discX a b ^ 2 + discY a b ^ 2) + (1 - ((a + b) * (a - b)) ^ 2) / den a b =
      2 / den a b := by
    rw [sq_add_sq hN]
    field_simp
    unfold den
    ring
  rw [scale, hsq, hD, div_div_eq_mul_div, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]

/-- The inverse map undoes the map from the square to the disc: first coordinate. -/
theorem scale_mul_discX {a b : ℝ} (h1 : (a + b) ^ 2 ≤ 1) (h2 : (a - b) ^ 2 ≤ 1) :
    scale (discX a b) (discY a b) * discX a b = a := by
  rw [scale_disc h1 h2, discX]
  exact mul_div_cancel₀ a (Real.sqrt_pos.2 (den_pos h1 h2)).ne'

/-- The inverse map undoes the map from the square to the disc: second coordinate. -/
theorem scale_mul_discY {a b : ℝ} (h1 : (a + b) ^ 2 ≤ 1) (h2 : (a - b) ^ 2 ≤ 1) :
    scale (discX a b) (discY a b) * discY a b = b := by
  rw [scale_disc h1 h2, discY]
  exact mul_div_cancel₀ b (Real.sqrt_pos.2 (den_pos h1 h2)).ne'

/-! ### The map in an affine chart of the plane -/

/-- The affine function `p ↦ c.1 + c.2.1 * p 0 + c.2.2 * p 1` of the plane. -/
def aff (c : ℝ × ℝ × ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  c.1 + c.2.1 * p 0 + c.2.2 * p 1

/-- The map from the square to the disc, read in the affine chart `p ↦ (aff cA p, aff cB p)` of
the plane. -/
def planeMap (cA cB : ℝ × ℝ × ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[discX (aff cA p) (aff cB p), discY (aff cA p) (aff cB p)]

/-- The first coordinate of the map read in a chart. -/
theorem planeMap_apply_zero (cA cB : ℝ × ℝ × ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planeMap cA cB p 0 = discX (aff cA p) (aff cB p) := by
  simp [planeMap]

/-- The second coordinate of the map read in a chart. -/
theorem planeMap_apply_one (cA cB : ℝ × ℝ × ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planeMap cA cB p 1 = discY (aff cA p) (aff cB p) := by
  simp [planeMap]

/-- The map read in a chart is smooth at every point where the denominator is positive. -/
theorem contDiffAt_planeMap {cA cB : ℝ × ℝ × ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (h : 0 < den (aff cA p) (aff cB p)) : ContDiffAt ℝ ∞ (planeMap cA cB) p := by
  have hd : ContDiffAt ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin 2) => den (aff cA q) (aff cB q)) p := by
    unfold den aff
    fun_prop
  have hs : ContDiffAt ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin 2) => √(den (aff cA q) (aff cB q))) p := hd.sqrt h.ne'
  have hs0 : √(den (aff cA p) (aff cB p)) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, planeMap_apply_zero, discX]
    exact ContDiffAt.div (by unfold aff; fun_prop) hs hs0
  · simp only [Fin.mk_one, planeMap_apply_one, discY]
    exact ContDiffAt.div (by unfold aff; fun_prop) hs hs0

open Surface.DiscTriangle (hasFDerivAt_coord hasFDerivAt_div_sqrt)

/-- An affine function of the plane is differentiable, with constant partial derivatives. -/
theorem exists_hasFDerivAt_aff (c : ℝ × ℝ × ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ∃ Z' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ, HasFDerivAt (aff c) Z' p ∧
      Z' (EuclideanSpace.single 0 1) = c.2.1 ∧ Z' (EuclideanSpace.single 1 1) = c.2.2 := by
  have h := (((hasFDerivAt_coord p 0).const_mul c.2.1).add
    ((hasFDerivAt_coord p 1).const_mul c.2.2)).const_add c.1
  refine ⟨_, h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_), ?_, ?_⟩
  · simp only [aff, Pi.add_apply]
    ring
  · simp
  · simp

/-- The partial derivative of the denominator along its first variable. -/
def denA (a b : ℝ) : ℝ := -2 * a + 4 * a * (a ^ 2 - b ^ 2)

/-- The partial derivative of the denominator along its second variable. -/
def denB (a b : ℝ) : ℝ := -2 * b - 4 * b * (a ^ 2 - b ^ 2)

/-- The denominator is differentiable in a chart; its partial derivatives. -/
theorem exists_hasFDerivAt_den (cA cB : ℝ × ℝ × ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ∃ Q' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasFDerivAt (fun q => den (aff cA q) (aff cB q)) Q' p ∧
      Q' (EuclideanSpace.single 0 1) =
        denA (aff cA p) (aff cB p) * cA.2.1 + denB (aff cA p) (aff cB p) * cB.2.1 ∧
      Q' (EuclideanSpace.single 1 1) =
        denA (aff cA p) (aff cB p) * cA.2.2 + denB (aff cA p) (aff cB p) * cB.2.2 := by
  obtain ⟨A', hA, hA0, hA1⟩ := exists_hasFDerivAt_aff cA p
  obtain ⟨B', hB, hB0, hB1⟩ := exists_hasFDerivAt_aff cB p
  have hQ := (((hA.pow 2).add (hB.pow 2)).const_sub 1).add (((hA.pow 2).sub (hB.pow 2)).pow 2)
  refine ⟨_, hQ.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => rfl), ?_, ?_⟩
  · simp [hA0, hB0, denA, denB]
    ring
  · simp [hA1, hB1, denA, denB]
    ring

/-- The first coordinate of the map is differentiable in a chart; its partial derivatives. -/
theorem exists_hasFDerivAt_planeMap_zero {cA cB : ℝ × ℝ × ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (h : 0 < den (aff cA p) (aff cB p)) :
    ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasFDerivAt (fun q => planeMap cA cB q 0) D p ∧
      D (EuclideanSpace.single 0 1) = (√(den (aff cA p) (aff cB p)))⁻¹ * cA.2.1 -
        aff cA p / (2 * den (aff cA p) (aff cB p) * √(den (aff cA p) (aff cB p))) *
          (denA (aff cA p) (aff cB p) * cA.2.1 + denB (aff cA p) (aff cB p) * cB.2.1) ∧
      D (EuclideanSpace.single 1 1) = (√(den (aff cA p) (aff cB p)))⁻¹ * cA.2.2 -
        aff cA p / (2 * den (aff cA p) (aff cB p) * √(den (aff cA p) (aff cB p))) *
          (denA (aff cA p) (aff cB p) * cA.2.2 + denB (aff cA p) (aff cB p) * cB.2.2) := by
  obtain ⟨Z', hZ, hZ0, hZ1⟩ := exists_hasFDerivAt_aff cA p
  obtain ⟨Q', hQ, hQ0, hQ1⟩ := exists_hasFDerivAt_den cA cB p
  refine ⟨_, (hasFDerivAt_div_sqrt hZ hQ h).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q => planeMap_apply_zero cA cB q), ?_, ?_⟩
  · simp only [sub_apply, smul_apply, smul_eq_mul, hZ0, hQ0]
  · simp only [sub_apply, smul_apply, smul_eq_mul, hZ1, hQ1]

/-- The second coordinate of the map is differentiable in a chart; its partial derivatives. -/
theorem exists_hasFDerivAt_planeMap_one {cA cB : ℝ × ℝ × ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (h : 0 < den (aff cA p) (aff cB p)) :
    ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasFDerivAt (fun q => planeMap cA cB q 1) D p ∧
      D (EuclideanSpace.single 0 1) = (√(den (aff cA p) (aff cB p)))⁻¹ * cB.2.1 -
        aff cB p / (2 * den (aff cA p) (aff cB p) * √(den (aff cA p) (aff cB p))) *
          (denA (aff cA p) (aff cB p) * cA.2.1 + denB (aff cA p) (aff cB p) * cB.2.1) ∧
      D (EuclideanSpace.single 1 1) = (√(den (aff cA p) (aff cB p)))⁻¹ * cB.2.2 -
        aff cB p / (2 * den (aff cA p) (aff cB p) * √(den (aff cA p) (aff cB p))) *
          (denA (aff cA p) (aff cB p) * cA.2.2 + denB (aff cA p) (aff cB p) * cB.2.2) := by
  obtain ⟨Z', hZ, hZ0, hZ1⟩ := exists_hasFDerivAt_aff cB p
  obtain ⟨Q', hQ, hQ0, hQ1⟩ := exists_hasFDerivAt_den cA cB p
  refine ⟨_, (hasFDerivAt_div_sqrt hZ hQ h).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q => planeMap_apply_one cA cB q), ?_, ?_⟩
  · simp only [sub_apply, smul_apply, smul_eq_mul, hZ0, hQ0]
  · simp only [sub_apply, smul_apply, smul_eq_mul, hZ1, hQ1]

/-- The coordinates of the derivative of the map are the derivatives of its coordinates. -/
theorem fderiv_planeMap_apply {cA cB : ℝ × ℝ × ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (h : 0 < den (aff cA p) (aff cB p)) (i : Fin 2) {D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (hD : HasFDerivAt (fun q => planeMap cA cB q i) D p) (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (planeMap cA cB) p v i = D v := by
  have hΦ : DifferentiableAt ℝ (planeMap cA cB) p :=
    (contDiffAt_planeMap h).differentiableAt (by simp)
  have h1 : HasFDerivAt (fun q => planeMap cA cB q i)
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
        (fderiv ℝ (planeMap cA cB) p)) p :=
    (hasFDerivAt_coord (planeMap cA cB p) i).comp p hΦ.hasFDerivAt
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L v) (h1.unique hD)

/-- The Jacobian determinant of the map in a chart, in terms of the values `a`, `b` of the two
affine functions, their partial derivatives and the denominator `Q = r ^ 2`. -/
theorem det_formula {r Q a b a₀ a₁ b₀ b₁ : ℝ} (hr : 0 < r) (hr2 : r ^ 2 = Q)
    (hQ : Q = den a b) :
    (r⁻¹ * a₀ - a / (2 * Q * r) * (denA a b * a₀ + denB a b * b₀)) *
        (r⁻¹ * b₁ - b / (2 * Q * r) * (denA a b * a₁ + denB a b * b₁)) -
        (r⁻¹ * a₁ - a / (2 * Q * r) * (denA a b * a₁ + denB a b * b₁)) *
          (r⁻¹ * b₀ - b / (2 * Q * r) * (denA a b * a₀ + denB a b * b₀)) =
      (a₀ * b₁ - a₁ * b₀) * (1 - ((a + b) * (a - b)) ^ 2) / Q ^ 2 := by
  have hQ0 : Q ≠ 0 := by
    rw [← hr2]
    positivity
  have key : 2 * Q - a * denA a b - b * denB a b = 2 * (1 - ((a + b) * (a - b)) ^ 2) := by
    rw [hQ]
    unfold den denA denB
    ring
  have hr0 : r ≠ 0 := hr.ne'
  field_simp
  rw [← hr2] at key ⊢
  linear_combination 2 * (a₀ * b₁ - a₁ * b₀) * r ^ 2 * key

/-- The Jacobian determinant of the map from the square to the disc, read in an orientation
preserving affine chart, is positive at every point of the square other than its four vertices:
there the map is an orientation preserving immersion, the sides of the square included. -/
theorem det_fderiv_planeMap_pos {cA cB : ℝ × ℝ × ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hΔ : 0 < cA.2.1 * cB.2.2 - cA.2.2 * cB.2.1)
    (h1 : (aff cA p + aff cB p) ^ 2 ≤ 1) (h2 : (aff cA p - aff cB p) ^ 2 ≤ 1)
    (hne : ¬ ((aff cA p + aff cB p) ^ 2 = 1 ∧ (aff cA p - aff cB p) ^ 2 = 1)) :
    0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det fun i =>
      fderiv ℝ (planeMap cA cB) p (EuclideanSpace.single i 1) := by
  have hQ : 0 < den (aff cA p) (aff cB p) := den_pos h1 h2
  obtain ⟨DX, hDX, hX0, hX1⟩ := exists_hasFDerivAt_planeMap_zero (cA := cA) (cB := cB) hQ
  obtain ⟨DY, hDY, hY0, hY1⟩ := exists_hasFDerivAt_planeMap_one (cA := cA) (cB := cB) hQ
  have hδ : ((aff cA p + aff cB p) * (aff cA p - aff cB p)) ^ 2 < 1 := by
    rw [mul_pow]
    rcases h1.lt_or_eq with h3 | h3
    · have h4 := sq_nonneg (aff cA p - aff cB p)
      have h5 := sq_nonneg (aff cA p + aff cB p)
      nlinarith
    · rcases h2.lt_or_eq with h4 | h4
      · rw [h3, one_mul]
        exact h4
      · exact absurd ⟨h3, h4⟩ hne
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]
  rw [fderiv_planeMap_apply hQ 0 hDX, fderiv_planeMap_apply hQ 0 hDX,
    fderiv_planeMap_apply hQ 1 hDY, fderiv_planeMap_apply hQ 1 hDY, hX0, hX1, hY0, hY1,
    det_formula (Real.sqrt_pos.2 hQ) (Real.sq_sqrt hQ.le) rfl]
  have h6 : 0 < 1 - ((aff cA p + aff cB p) * (aff cA p - aff cB p)) ^ 2 := by linarith
  positivity

end Surface.DiscSquare
