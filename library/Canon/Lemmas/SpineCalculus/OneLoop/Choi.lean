/-
Non-degeneracy of the one-loop determinant at positively oriented shapes.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Choi's non-degeneracy argument

Let `A`, `B` be integral square matrices with `A Bᵀ` symmetric and with `(A | B)` of full rank,
as the Neumann–Zagier matrices of an ideal triangulation are.  If all shapes lie in the upper half
plane, the Jacobian `B Δ_z⁻¹ + A Δ_z''` of the gluing equations is non-degenerate: for a vector in
its kernel the Hermitian form given by `A Bᵀ` is real and also a combination of the numbers
`1 / (1 - z)` with non-negative coefficients.

## See more

* Y. Choi, *Positively oriented ideal triangulations on hyperbolic three-manifolds*, Topology 43
  (2004).
-/

open Matrix

namespace SpineCalculus.OneLoop

/-- An integral matrix whose rows are independent over the integers has rows independent over the
complex numbers. -/
theorem eq_zero_of_vecMul_map_intCast_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : Matrix ι κ ℤ) (hC : ∀ v, v ᵥ* C = 0 → v = 0) {v : ι → ℂ}
    (hv : v ᵥ* C.map (Int.cast : ℤ → ℂ) = 0) : v = 0 := by
  classical
  by_contra hne
  have hdet : ((C * Cᵀ).map (Int.cast : ℤ → ℂ)).det = 0 := by
    refine exists_vecMul_eq_zero_iff.1 ⟨v, hne, ?_⟩
    rw [show (C * Cᵀ).map (Int.cast : ℤ → ℂ) = C.map (Int.cast : ℤ → ℂ) * Cᵀ.map Int.cast from
      Matrix.map_mul (f := Int.castRingHom ℂ), ← vecMul_vecMul, hv, zero_vecMul]
  obtain ⟨w, hw, hw'⟩ := exists_vecMul_eq_zero_iff.2
    (Int.cast_eq_zero.1 ((Int.cast_det (R := ℂ) (C * Cᵀ)).trans hdet))
  refine hw (hC w ?_)
  have h : (w ᵥ* C) ⬝ᵥ (w ᵥ* C) = 0 := by
    have h0 := congrArg (fun x => x ⬝ᵥ w) hw'
    simp only [← vecMul_vecMul, vecMul_transpose, zero_dotProduct] at h0
    rwa [dotProduct_comm, dotProduct_mulVec] at h0
  exact dotProduct_self_eq_zero.1 h

/-- **Choi's lemma**: for `A Bᵀ` symmetric, `(A | B)` of full rank and shapes of positive imaginary
part, the matrix `B Δ_z⁻¹ + A Δ_z''` with `z'' = 1 - 1/z` is non-degenerate. -/
theorem det_ne_zero_of_im_pos {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℤ)
    (hsymm : A * Bᵀ = B * Aᵀ) (hrank : ∀ v, v ᵥ* A = 0 → v ᵥ* B = 0 → v = 0)
    (z : ι → ℂ) (hz : ∀ t, 0 < (z t).im) :
    (B.map (Int.cast : ℤ → ℂ) * diagonal (fun t => (z t)⁻¹) +
      A.map (Int.cast : ℤ → ℂ) * diagonal (fun t => 1 - 1 / z t)).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hv⟩ := exists_vecMul_eq_zero_iff.2 hdet
  set a := v ᵥ* A.map (Int.cast : ℤ → ℂ) with ha
  set b := v ᵥ* B.map (Int.cast : ℤ → ℂ) with hb
  -- every entry of the kernel equation determines `a` by `b`
  have hab : ∀ t, a t * (z t - 1) = -b t := fun t => by
    have h := congrFun hv t
    rw [vecMul_add, Pi.add_apply, ← vecMul_vecMul, ← vecMul_vecMul, vecMul_diagonal,
      vecMul_diagonal, Pi.zero_apply, ← ha, ← hb] at h
    have hne : z t ≠ 0 := fun e => by simpa [e] using hz t
    field_simp at h
    linear_combination h
  -- the Hermitian form is real
  have hreal : ∑ t, a t * star (b t) = ∑ t, b t * star (a t) := by
    have key : ∀ X Y : Matrix ι ι ℤ,
        ∑ t, (v ᵥ* X.map (Int.cast : ℤ → ℂ)) t * star ((v ᵥ* Y.map (Int.cast : ℤ → ℂ)) t) =
          ∑ i, ∑ k, v i * star (v k) * ((X * Yᵀ) i k : ℂ) := fun X Y => by
      simp only [vecMul, dotProduct, map_apply, Matrix.mul_apply, transpose_apply, star_sum,
        star_mul', Int.cast_sum, Int.cast_mul, Complex.star_def, map_intCast, Finset.sum_mul,
        Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => by ring
    rw [ha, hb, key A B, key B A, hsymm]
  -- so every entry of `a` vanishes
  have hsum : ∑ t, Complex.normSq (a t) * (z t).im = 0 := by
    have h1 : ∀ t, ((2 * (Complex.normSq (a t) * (z t).im) : ℝ) : ℂ) * Complex.I =
        a t * star (b t) - b t * star (a t) := fun t => by
      rw [show b t = -(a t * (z t - 1)) by rw [hab t, neg_neg]]
      apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring
    have h2 : ((2 * ∑ t, Complex.normSq (a t) * (z t).im : ℝ) : ℂ) * Complex.I = 0 := by
      rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
      simp only [h1, Finset.sum_sub_distrib, hreal, sub_self]
    have h3 := Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right Complex.I_ne_zero)
    linarith
  have ha0 : a = 0 := funext fun t => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
      mul_nonneg (Complex.normSq_nonneg (a t)) (hz t).le).1 hsum t (Finset.mem_univ t)
    exact Complex.normSq_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (hz t).ne')
  have hb0 : b = 0 := funext fun t => by
    have h := hab t
    rw [ha0] at h
    simpa using h.symm
  refine hv0 (eq_zero_of_vecMul_map_intCast_eq_zero (fromCols A B) (fun w hw => ?_) ?_)
  · rw [vecMul_fromCols] at hw
    exact hrank w (funext fun t => congrFun hw (Sum.inl t))
      (funext fun t => congrFun hw (Sum.inr t))
  · rw [fromCols_map, vecMul_fromCols, ← ha, ← hb, ha0, hb0]
    exact funext fun s => by cases s <;> rfl

end SpineCalculus.OneLoop
