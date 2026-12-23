/-
A Gauss sum of squares of products of sines of type `B`, by the Cauchy-Binet formula.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.ShiftedGaussSum
import Canon.Lemmas.GarsideBaxter.Anosov.CauchyBinet
import Canon.Lemmas.Metaplectic.SineProducts
import Mathlib.LinearAlgebra.Vandermonde

/-!
# The Gauss sum of the products of sines of type `B`

For an integral vector `L` with `n` entries let `S(L)` be the product of sines of type `B` with
denominator `2κ` (`Metaplectic.typeBSineProduct κ L`).  Up to a power of `4` it is the determinant
of the sines `sin (π (2a + 1) L_b / 2κ)`.  So the sum of the numbers `exp (πi |L|² / 4κ) S(L)²`,
over the decreasing vectors whose entries lie between `0` and `κ` and have the parity of `κ`, is
the determinant of a matrix of quadratic Gauss sums in one variable.

## Main results

* `TensorCat.OrthogonalLevel.det_halfSin_odd`: the product of sines as a determinant.
* `TensorCat.OrthogonalLevel.sum_half_shiftedTerm_mul_halfSin`: the Gauss sums in one variable.
* `TensorCat.OrthogonalLevel.exists_pos_sum_orderEmbedding_eq`: the phase of the sum.
-/

open Complex Finset
open FarTopology.ConformalBlocks.Skein
open Metaplectic (halfSin typeBSineProduct)

namespace TensorCat.OrthogonalLevel

variable {n κ : ℕ}

/-! ### The product of sines as a determinant -/

/-- The weighted sum of the squares of the maximal minors of a matrix, over the increasing choices
of columns, is the determinant of the weighted product with the transpose. -/
theorem sum_prod_mul_det_submatrix_sq {R : Type*} [CommRing R] {m : ℕ} (w : Fin m → R)
    (A : Matrix (Fin n) (Fin m) R) :
    ∑ t : Fin n ↪o Fin m, (∏ i, w (t i)) * (A.submatrix id t).det ^ 2 =
      (A * Matrix.diagonal w * A.transpose).det := by
  have h := GarsideBaxter.det_submatrix_mul_eq_sum_orderEmbedding (A * Matrix.diagonal w)
    A.transpose id id
  rw [Matrix.submatrix_id_id] at h
  rw [h]
  refine sum_congr rfl fun t _ => ?_
  have e : (A * Matrix.diagonal w).submatrix id t =
      Matrix.of fun i j => w (t j) * A.submatrix id t i j := by
    ext i j
    simp [mul_comm]
  rw [e, Matrix.det_mul_row, ← Matrix.transpose_submatrix, Matrix.det_transpose]
  ring

/-- The quotient of `sin ((2a + 1) x)` by `sin x` is a monic polynomial in `2 cos (2x)`. -/
theorem exists_monic_eval_two_mul_cos (a : ℕ) : ∃ p : Polynomial ℝ, p.natDegree = a ∧ p.Monic ∧
    ∀ x, p.eval (2 * Real.cos (2 * x)) * Real.sin x = Real.sin ((2 * a + 1) * x) := by
  suffices h : ∀ a : ℕ, ∃ p q : Polynomial ℝ, (p.natDegree = a ∧ p.Monic ∧
      ∀ x, p.eval (2 * Real.cos (2 * x)) * Real.sin x = Real.sin ((2 * a + 1) * x)) ∧
      q.natDegree = a + 1 ∧ q.Monic ∧
      ∀ x, q.eval (2 * Real.cos (2 * x)) * Real.sin x =
        Real.sin ((2 * (a + 1 : ℕ) + 1) * x) by
    obtain ⟨p, -, hp, -⟩ := h a
    exact ⟨p, hp⟩
  intro a
  induction a with
  | zero =>
    refine ⟨1, Polynomial.X + 1, ⟨by simp, Polynomial.monic_one, fun x => by simp⟩,
      Polynomial.natDegree_X_add_C 1, Polynomial.monic_X_add_C 1, fun x => ?_⟩
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      show (2 * ((0 + 1 : ℕ) : ℝ) + 1) * x = 3 * x by push_cast; ring, Real.sin_three_mul,
      Real.cos_two_mul, Real.cos_sq']
    ring
  | succ a ih =>
    obtain ⟨p, q, ⟨hp, hpm, hpe⟩, hq, hqm, hqe⟩ := ih
    have h1 : (Polynomial.X * q).natDegree = a + 1 + 1 := by
      rw [Polynomial.natDegree_X_mul hqm.ne_zero, hq]
    have hlt : p.natDegree < (Polynomial.X * q).natDegree := by omega
    refine ⟨q, Polynomial.X * q - p, ⟨hq, hqm, hqe⟩, ?_, ?_, fun x => ?_⟩
    · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, h1]
    · exact (Polynomial.monic_X.mul hqm).sub_of_left (Polynomial.degree_lt_degree hlt)
    · rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, sub_mul, mul_assoc, hqe, hpe,
        show (2 * ((a + 1 + 1 : ℕ) : ℝ) + 1) * x = (2 * ((a + 1 : ℕ) : ℝ) + 1) * x + 2 * x by
          push_cast; ring,
        show (2 * (a : ℝ) + 1) * x = (2 * ((a + 1 : ℕ) : ℝ) + 1) * x - 2 * x by push_cast; ring,
        Real.sin_add, Real.sin_sub]
      ring

/-- The determinant of the sines of the odd multiples of angles is a product. -/
theorem det_sin_odd_eq_prod (x : Fin n → ℝ) :
    (Matrix.of fun a b : Fin n => Real.sin ((2 * (a : ℕ) + 1) * x b)).det =
      (∏ b, Real.sin (x b)) *
        ∏ i, ∏ j ∈ Ioi i, 4 * (Real.sin (x i - x j) * Real.sin (x i + x j)) := by
  choose p hp hpm hpe using exists_monic_eval_two_mul_cos
  have key := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
    (fun i => 2 * Real.cos (2 * x i)) (fun a : Fin n => p a) (fun a => hp a) fun a => hpm a
  rw [Matrix.det_vandermonde] at key
  have hprod : ∏ i, ∏ j ∈ Ioi i, 4 * (Real.sin (x i - x j) * Real.sin (x i + x j)) =
      ∏ i, ∏ j ∈ Ioi i, (2 * Real.cos (2 * x j) - 2 * Real.cos (2 * x i)) :=
    prod_congr rfl fun i _ => prod_congr rfl fun j _ => by
      rw [Real.sin_sub, Real.sin_add, Real.cos_two_mul, Real.cos_two_mul]
      linear_combination (4 : ℝ) * (Real.cos (x j) ^ 2 * Real.sin_sq_add_cos_sq (x i) -
        Real.cos (x i) ^ 2 * Real.sin_sq_add_cos_sq (x j))
  rw [hprod, key, ← Matrix.det_mul_column, ← Matrix.det_transpose]
  congr 1
  ext b a
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [mul_comm (Real.sin (x b)), hpe]

/-- The product of a constant over the pairs `i < j`. -/
theorem prod_Ioi_const (n : ℕ) (c : ℝ) : ∏ i : Fin n, ∏ _j ∈ Ioi i, c = c ^ n.choose 2 := by
  simp only [prod_const, Fin.card_Ioi, prod_pow_eq_pow_sum]
  rw [Fin.sum_univ_eq_sum_range fun i => n - 1 - i, sum_range_reflect (fun i => i), sum_range_id,
    Nat.choose_two_right]

/-- The determinant of the sines of the odd multiples of the entries of a vector `L` is, up to a
power of `4`, the product of sines of type `B` at `L`. -/
theorem det_halfSin_odd (κ : ℕ) (L : Fin n → ℤ) :
    (Matrix.of fun a b : Fin n => halfSin κ ((2 * ((a : ℕ) : ℤ) + 1) * L b)).det =
      4 ^ n.choose 2 * typeBSineProduct κ L := by
  have e : (Matrix.of fun a b : Fin n => halfSin κ ((2 * ((a : ℕ) : ℤ) + 1) * L b)) =
      Matrix.of fun a b : Fin n =>
        Real.sin ((2 * (a : ℕ) + 1) * (Real.pi * L b / (2 * κ))) := by
    ext a b
    rw [Matrix.of_apply, Matrix.of_apply, halfSin]
    congr 1
    push_cast
    ring
  have hp : ∏ i : Fin n, ∏ j ∈ Ioi i, 4 * (halfSin κ (L i - L j) * halfSin κ (L i + L j)) =
      4 ^ n.choose 2 * ∏ i : Fin n, ∏ j ∈ Ioi i, halfSin κ (L i - L j) * halfSin κ (L i + L j) := by
    rw [← prod_Ioi_const, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => prod_mul_distrib
  rw [e, det_sin_odd_eq_prod, typeBSineProduct, ← mul_assoc, ← hp, mul_comm]
  congr 1
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  simp only [halfSin]
  congr 3 <;> push_cast <;> ring

/-! ### Gauss sums in one variable -/

/-- The number `sin (π x / 2κ)` is odd in `x`. -/
theorem halfSin_neg (κ : ℕ) (x : ℤ) : halfSin κ (-x) = -halfSin κ x := by
  rw [halfSin, halfSin, ← Real.sin_neg]
  congr 1
  push_cast
  ring

/-- The number `sin (π x / 2κ)` changes its sign under a translation by an odd multiple of `2κ`. -/
theorem halfSin_add_odd_mul (hκ : 0 < κ) (x : ℤ) (a : ℕ) :
    halfSin κ (x + 2 * κ * (2 * a + 1)) = -halfSin κ x := by
  have hκ' : (κ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hκ.ne'
  have h := Real.sin_add_nat_mul_two_pi (Real.pi * x / (2 * κ) + Real.pi) a
  rw [Real.sin_add_pi] at h
  rw [halfSin, halfSin, ← h]
  congr 1
  push_cast
  field_simp
  ring

/-- A symmetric function of period `κ` that vanishes at `κ / 2` is summed over half a period. -/
theorem sum_range_eq_two_mul_of_even {g : ℤ → ℂ} (hper : ∀ t, g (t + κ) = g t)
    (heven : ∀ t, g (-t) = g t) (hhalf : ∀ t : ℕ, 2 * t = κ → g t = 0) :
    ∑ t ∈ range κ, g t = 2 * ∑ t ∈ range ((κ + 1) / 2), (if t = 0 then 1 / 2 else 1) * g t := by
  have hrefl : ∀ t : ℕ, t ≤ κ → g ((κ - t : ℕ) : ℤ) = g t := fun t ht => by
    rw [Nat.cast_sub ht, sub_eq_add_neg, add_comm, hper, heven]
  have h1 : ∑ t ∈ range κ, g t = ∑ t ∈ (range κ).filter (2 * · < κ), g t +
      ∑ t ∈ (range κ).filter (fun t => 0 < t ∧ 2 * t < κ), g t := by
    rw [← sum_filter_add_sum_filter_not (range κ) (2 * · < κ)]
    congr 1
    rw [← sum_filter_add_sum_filter_not ((range κ).filter (fun t => ¬ 2 * t < κ)) (2 * · = κ),
      sum_eq_zero fun t ht => hhalf t (mem_filter.1 ht).2, zero_add]
    refine sum_nbij' (κ - ·) (κ - ·) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
      (fun t ht => ?_) (fun t ht => (hrefl t ?_).symm) <;>
    · simp only [mem_filter, mem_range] at ht ⊢
      omega
  have h2 : (range κ).filter (2 * · < κ) = range ((κ + 1) / 2) := by
    ext t
    simp only [mem_filter, mem_range]
    omega
  have h3 : (range κ).filter (fun t => 0 < t ∧ 2 * t < κ) =
      (range ((κ + 1) / 2)).filter (0 < ·) := by
    ext t
    simp only [mem_filter, mem_range]
    omega
  rw [h1, h2, h3, sum_filter, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · rw [if_pos ht, if_neg ht.ne']
    ring

/-- The product of two sines as a sum of four exponentials. -/
theorem ofReal_sin_mul_sin (x y : ℝ) : (Real.sin x : ℂ) * (Real.sin y : ℂ) =
    (cexp ((x - y) * I) + cexp ((y - x) * I) - cexp ((x + y) * I) - cexp (-(x + y) * I)) / 4 := by
  rw [ofReal_sin, ofReal_sin, Complex.sin, Complex.sin,
    show ((x : ℂ) - y) * I = x * I + -y * I by ring,
    show ((y : ℂ) - x) * I = -x * I + y * I by ring,
    show ((x : ℂ) + y) * I = x * I + y * I by ring,
    show -((x : ℂ) + y) * I = -x * I + -y * I by ring, exp_add, exp_add, exp_add, exp_add]
  linear_combination ((cexp (-x * I) - cexp (x * I)) * (cexp (-y * I) - cexp (y * I)) / 4) * I_sq

/-- The phase `exp (-πi (2a + 1)² / 4κ)`. -/
noncomputable def oddPhase (κ a : ℕ) : ℂ :=
  cexp (-(Real.pi * I * (2 * (a : ℂ) + 1) ^ 2 / (4 * κ)))

/-- The shifted Gauss sum against two sines of odd multiples. -/
theorem sum_shiftedTerm_mul_halfSin (hκ : 0 < κ) (a b : ℕ) :
    ∑ t ∈ range κ, shiftedTerm κ t * ((halfSin κ ((2 * a + 1) * (2 * t + κ)) : ℂ) *
        (halfSin κ ((2 * b + 1) * (2 * t + κ)) : ℂ)) =
      I * shiftedSum κ * (oddPhase κ a * oddPhase κ b *
        (halfSin κ ((2 * a + 1) * (2 * b + 1)) : ℂ)) := by
  have hκ' : (κ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hκ.ne'
  have hterm : ∀ t : ℕ, shiftedTerm κ t * ((halfSin κ ((2 * a + 1) * (2 * t + κ)) : ℂ) *
        (halfSin κ ((2 * b + 1) * (2 * t + κ)) : ℂ)) =
      (shiftedTerm κ t * cexp (Real.pi * I * (2 * (t : ℂ) + κ) * ((a : ℤ) - b : ℤ) / κ) +
        shiftedTerm κ t * cexp (Real.pi * I * (2 * (t : ℂ) + κ) * ((b : ℤ) - a : ℤ) / κ) -
        shiftedTerm κ t * cexp (Real.pi * I * (2 * (t : ℂ) + κ) * ((a : ℤ) + b + 1 : ℤ) / κ) -
        shiftedTerm κ t * cexp (Real.pi * I * (2 * (t : ℂ) + κ) *
          (-((a : ℤ) + b + 1) : ℤ) / κ)) / 4 := fun t => by
    rw [halfSin, halfSin, ofReal_sin_mul_sin]
    set x : ℝ := Real.pi * ((2 * a + 1) * (2 * t + κ) : ℤ) / (2 * κ) with hx
    set y : ℝ := Real.pi * ((2 * b + 1) * (2 * t + κ) : ℤ) / (2 * κ) with hy
    have hx' : (x : ℂ) = Real.pi * ((2 * a + 1) * (2 * t + κ)) / (2 * κ) := by
      rw [hx]; push_cast; rfl
    have hy' : (y : ℂ) = Real.pi * ((2 * b + 1) * (2 * t + κ)) / (2 * κ) := by
      rw [hy]; push_cast; rfl
    have e1 : ((x : ℂ) - y) * I = Real.pi * I * (2 * (t : ℂ) + κ) * ((a : ℤ) - b : ℤ) / κ := by
      rw [hx', hy']; push_cast; field_simp; ring
    have e2 : ((y : ℂ) - x) * I = Real.pi * I * (2 * (t : ℂ) + κ) * ((b : ℤ) - a : ℤ) / κ := by
      rw [hx', hy']; push_cast; field_simp; ring
    have e3 : ((x : ℂ) + y) * I = Real.pi * I * (2 * (t : ℂ) + κ) * ((a : ℤ) + b + 1 : ℤ) / κ := by
      rw [hx', hy']; push_cast; field_simp; ring
    have e4 : -((x : ℂ) + y) * I =
        Real.pi * I * (2 * (t : ℂ) + κ) * (-((a : ℤ) + b + 1) : ℤ) / κ := by
      rw [hx', hy']; push_cast; field_simp; ring
    rw [e1, e2, e3, e4]
    ring
  rw [sum_congr rfl fun t _ => hterm t, ← sum_div, sum_sub_distrib, sum_sub_distrib,
    sum_add_distrib, sum_exp_linear hκ, sum_exp_linear hκ, sum_exp_linear hκ, sum_exp_linear hκ,
    halfSin, ofReal_sin, Complex.sin]
  set z : ℝ := Real.pi * ((2 * a + 1) * (2 * b + 1) : ℤ) / (2 * κ) with hz
  have hz' : (z : ℂ) = Real.pi * ((2 * a + 1) * (2 * b + 1)) / (2 * κ) := by
    rw [hz]; push_cast; rfl
  have h1 : cexp (-(Real.pi * I * (((a : ℤ) - b : ℤ) : ℂ) ^ 2 / κ)) =
      oddPhase κ a * oddPhase κ b * cexp (z * I) := by
    rw [oddPhase, oddPhase, ← exp_add, ← exp_add, hz']
    congr 1
    push_cast
    field_simp
    ring
  have h2 : cexp (-(Real.pi * I * (((a : ℤ) + b + 1 : ℤ) : ℂ) ^ 2 / κ)) =
      oddPhase κ a * oddPhase κ b * cexp (-z * I) := by
    rw [oddPhase, oddPhase, ← exp_add, ← exp_add, hz']
    congr 1
    push_cast
    field_simp
    ring
  have h3 : (((b : ℤ) - a : ℤ) : ℂ) ^ 2 = (((a : ℤ) - b : ℤ) : ℂ) ^ 2 := by push_cast; ring
  have h4 : ((-((a : ℤ) + b + 1) : ℤ) : ℂ) ^ 2 = (((a : ℤ) + b + 1 : ℤ) : ℂ) ^ 2 := by
    push_cast; ring
  rw [h3, h4, h1, h2]
  linear_combination (-(shiftedSum κ * oddPhase κ a * oddPhase κ b *
    (cexp (-z * I) - cexp (z * I)) / 2)) * I_sq

/-- The shifted term is symmetric. -/
theorem shiftedTerm_neg (hκ : 0 < κ) (t : ℤ) : shiftedTerm κ (-t) = shiftedTerm κ t := by
  have hκ' : (κ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hκ.ne'
  refine exp_eq_exp_iff_exists_int.2 ⟨-t, ?_⟩
  push_cast
  field_simp
  ring

/-- The sum over half a period, at the points `κ - 2t` between `0` and `κ`. -/
theorem sum_half_shiftedTerm_mul_halfSin (hκ : 0 < κ) (a b : ℕ) :
    ∑ t ∈ range ((κ + 1) / 2), (if t = 0 then 1 / 2 else 1) * shiftedTerm κ (-t) *
        ((halfSin κ ((2 * a + 1) * (κ - 2 * t)) : ℂ) *
        (halfSin κ ((2 * b + 1) * (κ - 2 * t)) : ℂ)) =
      I * shiftedSum κ / 2 * (oddPhase κ a * oddPhase κ b *
        (halfSin κ ((2 * a + 1) * (2 * b + 1)) : ℂ)) := by
  have hper : ∀ (a : ℕ) (t : ℤ), halfSin κ ((2 * a + 1) * (2 * (t + κ) + κ)) =
      -halfSin κ ((2 * a + 1) * (2 * t + κ)) := fun a t => by
    rw [← halfSin_add_odd_mul hκ _ a]
    congr 1
    ring
  have heven : ∀ (a : ℕ) (t : ℤ), halfSin κ ((2 * a + 1) * (2 * -t + κ)) =
      halfSin κ ((2 * a + 1) * (2 * t + κ)) := fun a t => by
    rw [← neg_neg (halfSin κ ((2 * a + 1) * (2 * t + κ))), ← halfSin_neg,
      ← halfSin_add_odd_mul hκ _ a]
    congr 1
    ring
  have h := sum_range_eq_two_mul_of_even (κ := κ) (g := fun t => shiftedTerm κ t *
    ((halfSin κ ((2 * a + 1) * (2 * t + κ)) : ℂ) * (halfSin κ ((2 * b + 1) * (2 * t + κ)) : ℂ)))
    (fun t => by simp only [shiftedTerm_add, hper, ofReal_neg, neg_mul_neg])
    (fun t => by simp only [shiftedTerm_neg hκ, heven])
    (fun t ht => by
      have h0 : halfSin κ ((2 * a + 1) * (2 * (t : ℤ) + κ)) = 0 := by
        rw [show (2 * a + 1) * (2 * (t : ℤ) + κ) = 0 + 2 * κ * (2 * a + 1) by
          rw [← ht]; push_cast; ring, halfSin_add_odd_mul hκ]
        simp [halfSin]
      simp only [h0, ofReal_zero, zero_mul, mul_zero])
  rw [sum_shiftedTerm_mul_halfSin hκ] at h
  rw [div_mul_eq_mul_div, h, mul_div_cancel_left₀ _ two_ne_zero]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_assoc, shiftedTerm_neg hκ, ← heven a t, ← heven b t,
    show (κ : ℤ) - 2 * t = 2 * -t + κ by ring]

/-! ### The sum over the decreasing vectors -/

/-- The Gauss sum of type `B` over the decreasing vectors with entries `κ - 2t` between `0` and `κ`,
where an entry `κ` counts half. -/
theorem sum_orderEmbedding_mul_typeBSineProduct_sq (n : ℕ) (hκ : 0 < κ) :
    ∑ t : Fin n ↪o Fin ((κ + 1) / 2),
      (∏ i, (if (t i : ℕ) = 0 then 1 / 2 else 1) * shiftedTerm κ (-(t i : ℕ))) *
        (typeBSineProduct κ fun i => (κ : ℤ) - 2 * (t i : ℕ) : ℂ) ^ 2 =
      (I * shiftedSum κ / 2) ^ n * (∏ a : Fin n, oddPhase κ a) ^ 2 *
        (typeBSineProduct κ fun b : Fin n => 2 * ((b : ℕ) : ℤ) + 1 : ℂ) / 4 ^ n.choose 2 := by
  let A : Matrix (Fin n) (Fin ((κ + 1) / 2)) ℂ :=
    Matrix.of fun a j => (halfSin κ ((2 * ((a : ℕ) : ℤ) + 1) * (κ - 2 * (j : ℕ))) : ℂ)
  let w : Fin ((κ + 1) / 2) → ℂ :=
    fun j => (if (j : ℕ) = 0 then 1 / 2 else 1) * shiftedTerm κ (-(j : ℕ))
  have hdet : ∀ L : Fin n → ℤ,
      (Matrix.of fun a b : Fin n => (halfSin κ ((2 * ((a : ℕ) : ℤ) + 1) * L b) : ℂ)).det =
        4 ^ n.choose 2 * (typeBSineProduct κ L : ℂ) := fun L => by
    have h := congrArg (fun r : ℝ => (r : ℂ)) (det_halfSin_odd κ L)
    rw [show ((Matrix.of fun a b : Fin n => halfSin κ ((2 * ((a : ℕ) : ℤ) + 1) * L b)).det : ℂ) =
      _ from ofRealHom.map_det _] at h
    push_cast at h
    exact h
  have hA : A * Matrix.diagonal w * A.transpose = (I * shiftedSum κ / 2) •
      (Matrix.diagonal (fun a : Fin n => oddPhase κ a) * (Matrix.of fun a b : Fin n =>
        (halfSin κ ((2 * ((a : ℕ) : ℤ) + 1) * (2 * ((b : ℕ) : ℤ) + 1)) : ℂ)) *
        Matrix.diagonal fun b : Fin n => oddPhase κ b) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.of_apply, smul_eq_mul, mul_right_comm (oddPhase κ a),
      ← sum_half_shiftedTerm_mul_halfSin hκ, ← Fin.sum_univ_eq_sum_range fun t =>
        (if t = 0 then 1 / 2 else 1) * shiftedTerm κ (-t) *
          ((halfSin κ ((2 * (a : ℕ) + 1) * (κ - 2 * t)) : ℂ) *
          (halfSin κ ((2 * (b : ℕ) + 1) * (κ - 2 * t)) : ℂ))]
    refine sum_congr rfl fun t _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    simp only [A, w, Matrix.of_apply]
    ring
  have h := sum_prod_mul_det_submatrix_sq w A
  rw [hA, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hdet,
    Fintype.card_fin] at h
  have h4 : (4 : ℂ) ^ n.choose 2 ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [eq_div_iff h4]
  refine mul_left_cancel₀ h4 (Eq.trans ?_ (h.trans ?_))
  · rw [sum_mul, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [show (A.submatrix id t).det = _ from hdet fun i => (κ : ℤ) - 2 * (t i : ℕ)]
    ring
  · ring

/-- The product of sines at the increasing vector `(1, 3, …, 2n - 1)` has the sign of the reversal
of `n` letters. -/
theorem exists_pos_typeBSineProduct_odd (hκ : 2 * n ≤ κ + 1) : ∃ P : ℝ, 0 < P ∧
    typeBSineProduct κ (fun b : Fin n => 2 * ((b : ℕ) : ℤ) + 1) = (-1) ^ n.choose 2 * P := by
  refine ⟨(∏ i : Fin n, ∏ j ∈ Ioi i, halfSin κ (2 * ((j : ℕ) : ℤ) - 2 * (i : ℕ)) *
    halfSin κ (2 * ((i : ℕ) : ℤ) + 1 + (2 * ((j : ℕ) : ℤ) + 1))) *
      ∏ i : Fin n, halfSin κ (2 * ((i : ℕ) : ℤ) + 1), ?_, ?_⟩
  · refine mul_pos (prod_pos fun i _ => prod_pos fun j hj => ?_) (prod_pos fun i _ => ?_)
    · have hij : (i : ℕ) < j := Fin.lt_def.1 (mem_Ioi.1 hj)
      have := j.isLt
      exact mul_pos (Metaplectic.halfSin_pos (by omega) (by omega))
        (Metaplectic.halfSin_pos (by omega) (by omega))
    · have := i.isLt
      exact Metaplectic.halfSin_pos (by omega) (by omega)
  · have h : ∏ i : Fin n, ∏ j ∈ Ioi i, halfSin κ (2 * ((i : ℕ) : ℤ) + 1 - (2 * ((j : ℕ) : ℤ) + 1)) *
        halfSin κ (2 * ((i : ℕ) : ℤ) + 1 + (2 * ((j : ℕ) : ℤ) + 1)) =
        (-1) ^ n.choose 2 * ∏ i : Fin n, ∏ j ∈ Ioi i, halfSin κ (2 * ((j : ℕ) : ℤ) - 2 * (i : ℕ)) *
          halfSin κ (2 * ((i : ℕ) : ℤ) + 1 + (2 * ((j : ℕ) : ℤ) + 1)) := by
      rw [← prod_Ioi_const, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun j _ => ?_
      rw [← mul_assoc, neg_one_mul, ← halfSin_neg]
      congr 2
      ring
    rw [typeBSineProduct, h, mul_assoc]

/-- The sum of the squares of the first odd numbers. -/
theorem sum_sq_odd (n : ℕ) :
    ∑ a : Fin n, (2 * ((a : ℕ) : ℂ) + 1) ^ 2 = n * (4 * (n : ℂ) ^ 2 - 1) / 3 := by
  rw [Fin.sum_univ_eq_sum_range fun a => (2 * (a : ℂ) + 1) ^ 2]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

/-- **The phase of the Gauss sum of type `B`** over the decreasing vectors with entries `κ - 2t`
between `0` and `κ`. -/
theorem exists_pos_sum_orderEmbedding_eq (hκ : 0 < κ) (hn : 2 * n ≤ κ + 1) : ∃ R : ℝ, 0 < R ∧
    ∑ t : Fin n ↪o Fin ((κ + 1) / 2),
      (∏ i, (if (t i : ℕ) = 0 then 1 / 2 else 1) * shiftedTerm κ (-(t i : ℕ))) *
        (typeBSineProduct κ fun i => (κ : ℤ) - 2 * (t i : ℕ) : ℂ) ^ 2 =
      R * cexp (Real.pi * I *
        (n * (2 * (n : ℂ) + 1) / 4 - n * (4 * (n : ℂ) ^ 2 - 1) / (6 * κ))) := by
  obtain ⟨P, hP, hPe⟩ := exists_pos_typeBSineProduct_odd hn
  have hκ' : (κ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hκ.ne'
  refine ⟨(√(κ : ℝ) / 2) ^ n * P / 4 ^ n.choose 2, by positivity, ?_⟩
  have h1 : I * shiftedSum κ / 2 = ((√(κ : ℝ) / 2 : ℝ) : ℂ) * cexp (3 * Real.pi * I / 4) := by
    rw [shiftedSum_eq hκ, show 3 * (Real.pi : ℂ) * I / 4 = Real.pi / 2 * I + Real.pi * I / 4 by
      ring, exp_add, exp_pi_div_two_mul_I]
    push_cast
    ring
  have h2 : (∏ a : Fin n, oddPhase κ a) ^ 2 =
      cexp (-(Real.pi * I * (n * (4 * (n : ℂ) ^ 2 - 1) / (6 * κ)))) := by
    simp only [oddPhase]
    rw [← exp_sum, ← exp_nat_mul, sum_neg_distrib, ← sum_div, ← mul_sum, sum_sq_odd]
    congr 1
    push_cast
    field_simp
    ring
  have h3 : (-1 : ℂ) ^ n.choose 2 = cexp (Real.pi * I * (n * ((n : ℂ) - 1) / 2)) := by
    rw [← exp_pi_mul_I, ← exp_nat_mul, Nat.cast_choose_two]
    congr 1
    ring
  rw [sum_orderEmbedding_mul_typeBSineProduct_sq n hκ, hPe, h1, h2, mul_pow, ← exp_nat_mul]
  push_cast
  rw [h3, show Real.pi * I * (n * (2 * (n : ℂ) + 1) / 4 - n * (4 * (n : ℂ) ^ 2 - 1) / (6 * κ)) =
    n * (3 * Real.pi * I / 4) + -(Real.pi * I * (n * (4 * (n : ℂ) ^ 2 - 1) / (6 * κ))) +
      Real.pi * I * (n * ((n : ℂ) - 1) / 2) by ring, exp_add, exp_add]
  ring

end TensorCat.OrthogonalLevel
