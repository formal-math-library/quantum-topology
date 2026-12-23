import Canon.Lemmas.SUnitEquation.AbsoluteValue
import Canon.Lemmas.SUnitEquation.Gauge

/-!
# The determinant bound for independent `S`-integral points

Let `L v` be integer matrices with non-zero determinants, one for each place `v` that is
infinite or lies in `S`, and let `y_1, …, y_M` be linearly independent `S`-integral points of
`K ^ M` with `|L_{v,i}(y_k)|_v ≤ t_k * A v i`. The determinant `D` of the points is a non-zero
`S`-integer, so the product of its absolute values is at least `1` by the product formula, while
`|det (L v)|_v * |D|_v = |det (L_{v,i}(y_k))|_v ≤ M! ^ m_v * ∏ t_k * ∏ A v i` at every place.
Multiplying over the places gives `c₁ ≤ (∏ t_k) ^ s * ∏ A v i` with
`c₁ = (∏_v |det (L v)|_v) / M! ^ [K : ℚ]`.

* `SUnitEquation.prod_abv_det_le`: the bound with the explicit constant.
* `SUnitEquation.exists_pos_le_of_linearIndependent`: the bound with a positive constant that
  depends only on the forms.
-/

open NumberField

namespace SUnitEquation

variable {K : Type*} [Field K] [NumberField K] {S : Finset (FinitePlace K)}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The factor of a box that contains a point is not negative, when a bound of the box is
positive. -/
theorem InBox.nonneg {L : Place K S → Matrix ι ι ℤ} {A : Place K S → ι → ℝ} {t : ℝ} {x : ι → K}
    (h : InBox L A t x) (v : Place K S) {i : ι} (hA : 0 < A v i) : 0 ≤ t :=
  nonneg_of_mul_nonneg_left ((abv_nonneg v _).trans (h.2 v i)) hA

/-- **Determinant bound**, with the constant: for linearly independent `S`-integral points
`y k` in the boxes enlarged by `t k`, the product over the places of the absolute values of the
determinants of the forms is at most `M! ^ [K : ℚ] * ((∏ t k) ^ s * ∏ A v i)`, where `M` is the
number of coordinates and `s` the number of places. -/
theorem prod_abv_det_le (L : Place K S → Matrix ι ι ℤ) {A : Place K S → ι → ℝ}
    (hA : ∀ v i, 0 < A v i) {y : Fin (Fintype.card ι) → ι → K} {t : Fin (Fintype.card ι) → ℝ}
    (hy : LinearIndependent K y) (h : ∀ k, InBox L A (t k) (y k)) :
    ∏ v : Place K S, abv v (((L v).det : ℤ) : K) ≤
      ((Fintype.card ι).factorial : ℝ) ^ Module.finrank ℚ K *
        ((∏ k, t k) ^ Fintype.card (Place K S) * ∏ v, ∏ i, A v i) := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  -- the matrix of the points and its determinant
  let W : Matrix ι ι K := Matrix.of fun j l => y (e j) l
  have hW : W.det ≠ 0 := by
    have hrow : LinearIndependent K W.row := hy.comp e e.injective
    exact (Matrix.isUnit_iff_isUnit_det W).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hrow)
      |>.ne_zero
  have hWint : IsSInteger K S W.det := IsSInteger.det fun j l => (h (e j)).1 l
  have hprod : 1 ≤ ∏ v : Place K S, abv v W.det := one_le_prod_abv hW hWint
  -- the bound at one place
  have hv : ∀ v : Place K S, abv v (((L v).det : ℤ) : K) * abv v W.det ≤
      ((Fintype.card ι).factorial : ℝ) ^ v.mult * ((∏ i, A v i) * ∏ k, t k) := by
    intro v
    have hdet : ((L v).map (Int.cast : ℤ → K) * W.transpose).det =
        (((L v).det : ℤ) : K) * W.det := by
      rw [Matrix.det_mul, Matrix.det_transpose]
      congr 1
      exact ((Int.castRingHom K).map_det (L v)).symm
    rw [← abv_mul, ← hdet, ← Equiv.prod_comp e t]
    refine abv_det_le v _ (fun i => (hA v i).le) (fun j => (h (e j)).nonneg v (hA v j)) ?_
    intro i j
    rw [mul_comm]
    exact (h (e j)).2 v i
  -- the product over the places
  have hmul : ∏ v : Place K S, abv v (((L v).det : ℤ) : K) * abv v W.det ≤
      ∏ v : Place K S, ((Fintype.card ι).factorial : ℝ) ^ v.mult * ((∏ i, A v i) * ∏ k, t k) :=
    Finset.prod_le_prod (fun v _ => mul_nonneg (abv_nonneg v _) (abv_nonneg v _)) fun v _ => hv v
  have hL : 0 ≤ ∏ v : Place K S, abv v (((L v).det : ℤ) : K) :=
    Finset.prod_nonneg fun v _ => abv_nonneg v _
  calc ∏ v : Place K S, abv v (((L v).det : ℤ) : K)
      ≤ (∏ v : Place K S, abv v (((L v).det : ℤ) : K)) * ∏ v : Place K S, abv v W.det :=
        le_mul_of_one_le_right hL hprod
    _ = ∏ v : Place K S, abv v (((L v).det : ℤ) : K) * abv v W.det :=
        Finset.prod_mul_distrib.symm
    _ ≤ ∏ v : Place K S,
          ((Fintype.card ι).factorial : ℝ) ^ v.mult * ((∏ i, A v i) * ∏ k, t k) := hmul
    _ = ((Fintype.card ι).factorial : ℝ) ^ Module.finrank ℚ K *
          ((∏ k, t k) ^ Fintype.card (Place K S) * ∏ v, ∏ i, A v i) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_mult,
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_comm (∏ v, ∏ i, A v i)]

/-- **Determinant bound.** For independent `S`-integral points `y k` in the boxes enlarged by
`t k`: `c₁ ≤ (∏ t k) ^ s * ∏ A v i`, where `s` is the number of places and `c₁ > 0` depends on
the forms only. -/
theorem exists_pos_le_of_linearIndependent (L : Place K S → Matrix ι ι ℤ)
    (hL : ∀ v, (L v).det ≠ 0) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (A : Place K S → ι → ℝ), (∀ v i, 0 < A v i) →
      ∀ (y : Fin (Fintype.card ι) → ι → K) (t : Fin (Fintype.card ι) → ℝ),
        LinearIndependent K y → (∀ k, InBox L A (t k) (y k)) →
        c₁ ≤ (∏ k, t k) ^ Fintype.card (Place K S) * ∏ v, ∏ i, A v i := by
  have hfac : (0 : ℝ) < ((Fintype.card ι).factorial : ℝ) ^ Module.finrank ℚ K :=
    pow_pos (Nat.cast_pos.2 (Nat.factorial_pos _)) _
  refine ⟨(∏ v : Place K S, abv v (((L v).det : ℤ) : K)) /
    ((Fintype.card ι).factorial : ℝ) ^ Module.finrank ℚ K,
    div_pos (Finset.prod_pos fun v _ => abv_pos (Int.cast_ne_zero.2 (hL v))) hfac, ?_⟩
  intro A hA y t hy h
  rw [div_le_iff₀' hfac]
  exact prod_abv_det_le L hA hy h

end SUnitEquation
